import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BObNatural
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BObEdges
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellularApproximation

noncomputable section
namespace JointTopology.Bundles.Loop.Obstruction.Naturality
open P202.Cellular P202Specs.SingularChains Top03Specs.LocalSingular Difference
open Incidence P202.Topology P202.Homology.CellLocalization
open P202Specs.SpheresDisks (diskPair)
open unitInterval CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u
variable {X Y E : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
  {D : X → Type} [∀ x, TopologicalSpace (D x)] {inc : ∀ x, D x → E}
  [CWStructure X] [CWStructure Y]

lemma signs {n : ℕ} (A : Family (diskPair 2) 2 n) :
    ∃ s, (∀ i, s i = (1:ℤ) ∨ s i = -1) ∧ Oriented.{0} A s (LinearEquiv.refl ℤ _) := by
  obtain ⟨s,hu,⟨o,hj,ha,e⟩,_⟩ := sourceSigns.{0,0} 2 (by decide) _ (.inr rfl) n A
  obtain ⟨a⟩ := Family.rank_disk 2
  obtain ⟨r,hr,he⟩ := Family.sign_change ((Raise.equiv.{0} (diskPair 2) 2).symm.trans a)
    o (LinearEquiv.refl ℤ _)
  refine ⟨fun i => s i * r,fun i => ?_,hj,ha,?_⟩
  · rcases hu i with h|h <;> rcases hr with k|k <;> simp [h,k]
  intro z
  rw [e z,he z]
  simp only [map_zsmul,mul_smul]

lemma pieces (f : C(Y,X)) (hf : Cellular f) (c : Cell Y 2) :
    Nonempty (Pieces (f.comp (characteristic Y 2 c))) := by
  let := skeletalCWStructure (X := X) 3
  let L := skeletalSubcomplex (skeletonLT X 3) 2
  have dim : ∀ k, ∀ a : Cell (skeletonLT X 3) k, a ∉ L.cells k → k = 2 := by
    intro k a h
    change ¬ k < 2 at h
    have hk : k < 3 := a.property
    omega
  let d : C(Disk 2,skeletonLT X 3) :=
    ⟨fun z => ⟨f (characteristic Y 2 c z),hf 2 (diskToSkeleton Y CWStructure.boundary_lands 2 c z).property⟩,
      (f.continuous.comp (characteristic Y 2 c).continuous).subtype_mk _⟩
  have mem (x : skeletonLT X 3) : x ∈ L.carrier ↔ x.val ∈ skeletonLT X 2 := by
    unfold L
    rw [skeletalSubcomplex_carrier,skeletal_skeletonLT 3 2]
    rfl
  have bd : Set.MapsTo d (diskPair 2).subspace L.carrier := by
    intro x hx
    let z : Sphere 2 := ⟨x.val,mem_sphere_zero_iff_norm.mpr hx⟩
    exact (mem (d x)).mpr (hf 1 (attachingMap 2 c z).property)
  obtain ⟨G,n,A,b,h0,hb,hr,he⟩ := normalization 2 (by decide) _ L dim (diskPair 2)
    (.inr rfl) d bd
  obtain ⟨s,hu,ho⟩ := signs A
  refine ⟨⟨⟨fun p => (G p).val, continuous_subtype_val.comp G.continuous⟩,
    fun z => congrArg Subtype.val (h0 z),
    fun z t => congrArg Subtype.val (hb (boundaryInclusion 2 z) (mem_sphere_zero_iff_norm.mp z.property) t),
    fun z => (G z).property,n,A,fun i => (b i).val,s,hu,ho,
    fun z hz => (mem _).mp (hr z hz),fun i z => congrArg Subtype.val ((he i).2 z)⟩⟩

open P202Specs.RelativeSingularChains Boundary P202Specs.CellularChains
open P202.Homology.CellularDegrees.ConnectingBridge

abbrev Rest {n : ℕ} (A : Family (diskPair 2) 2 n) :=
  upPair.{0} ⟨(diskPair 2).space,A.rest⟩

def outer {n : ℕ} (A : Family (diskPair 2) 2 n) : C(Sphere 2,(Rest A).sub) :=
  ⟨fun z => ⟨ULift.up (boundaryInclusion 2 z),A.sub (mem_sphere_zero_iff_norm.mp z.property)⟩,
    (continuous_uliftUp.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩

def inner {n : ℕ} (A : Family (diskPair 2) 2 n) (i : Fin n) : C(Sphere 2,(Rest A).sub) :=
  ⟨fun z => ⟨ULift.up (A.param i (boundaryInclusion 2 z)),
    A.bd i _ (mem_sphere_zero_iff_norm.mp z.property)⟩,
    (continuous_uliftUp.comp ((A.param i).continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _⟩

lemma boundary_sum {n : ℕ} (A : Family (diskPair 2) 2 n) (s : Fin n → ℤ)
    (h : Oriented.{0} A s (LinearEquiv.refl ℤ _)) :
    turn (Y := (Rest A).sub) (outer A) =
      ∑ i, s i • turn (Y := (Rest A).sub) (inner A i) := by
  obtain ⟨hj,ha,e⟩ := h
  let R := Rest A
  let j : B ⟶ R := fromSmall (P := diskPair 2) (Q := R) ⟨ULift.up,continuous_uliftUp⟩ hj
  let a : Fin n → (B ⟶ R) := fun i => fromDisk (m := 2) (Q := R)
    ⟨fun z => ULift.up (A.param i z),continuous_uliftUp.comp (A.param i).continuous⟩ (ha i)
  let := reference_pairConnecting_isIso.{0,0,0} ℤ ℤ 1 (by decide)
  obtain ⟨w,hw⟩ := (ModuleCat.epi_iff_surjective (pairConnecting ℤ ℤ B 1)).mp inferInstance
    (turn (Y := B.sub) point)
  have eq : (H 2).map j w = ∑ i, s i • (H 2).map (a i) w := e w
  have p := congrArg (fun y => pairConnecting ℤ ℤ R 1 y) eq
  dsimp only at p
  simp only [natural,map_sum,map_zsmul,hw,turn_map] at p
  exact p

omit [CWStructure X] in
lemma read_sum (M : Coefficients inc) {x : X} [PathConnectedSpace (D x)]
    {n : ℕ} (A : Family (diskPair 2) 2 n) (s : Fin n → ℤ)
    (h : Oriented.{0} A s (LinearEquiv.refl ℤ _)) (g : C((Rest A).sub,D x)) :
    readLoop M (g.comp (outer A)) = ∑ i, s i • readLoop M (g.comp (inner A i)) := by
  let t : (Rest A).sub ⟶ TopCat.of (D x) := TopCat.ofHom g
  let b : D x := Classical.choice (inferInstance : Nonempty (D x))
  let l := fun y => PathConnectedSpace.somePath b y
  have e := congrArg (fun v => readH M x b l (H1.map t v)) (boundary_sum A s h)
  dsimp only at e
  simp only [map_sum,map_zsmul,turn_map,readH_turn] at e
  exact e

variable {Z : Type} [TopologicalSpace Z]

/-- Coordinates in one fixed fiber for a family parametrized by Z. -/
structure Coordinates (inc : ∀ x, D x → E) (F : C(Z,X)) (x : X) where
  e : ∀ z, D (F z) ≃ₜ D x
  forward : ∀ {K : Type} [TopologicalSpace K] (a : C(K,Z)) (v : ∀ t, D (F (a t))),
    Continuous (fun t => inc _ (v t)) → Continuous (fun t => e (a t) (v t))
  backward : ∀ {K : Type} [TopologicalSpace K] (a : C(K,Z)) (v : C(K,D x)),
    Continuous (fun t => inc _ ((e (a t)).symm (v t)))

variable {F : C(Z,X)} {x : X}

def Coordinates.onDisk (T : Coordinates inc F x) (a : C(Disk 2,Z)) :
    Chart inc (F.comp a) where
  e z := (T.e (a z)).trans (T.e (a (center 2))).symm
  normalized v := Homeomorph.symm_apply_apply _ v
  forward z v h := (T.e _).symm.continuous.comp (T.forward (a.comp z) v h)
  backward z v := T.backward (a.comp z)
    ⟨fun t => T.e (a (center 2)) (v t),(T.e _).continuous.comp v.continuous⟩

def asMap {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) : C(A,B) := ⟨e,e.continuous⟩
omit [CWStructure X] in

lemma coordinates (charts : Charts inc) {n : ℕ} (e : Disk n ≃ₜ Z) (F : C(Z,X)) :
    ∃ x, Nonempty (Coordinates inc F x) := by
  let d := F.comp (asMap e)
  obtain ⟨T⟩ := charts n d
  have h : F = d.comp (asMap e.symm) :=
    ContinuousMap.ext fun z => congrArg F (e.apply_symm_apply z).symm
  suffices ∀ G : C(Z,X), G = d.comp (asMap e.symm) →
      Nonempty (Coordinates inc G (d (center n))) from ⟨_,this F h⟩
  rintro _ rfl
  exact ⟨⟨fun z => T.e (e.symm z),fun a v => T.forward ((asMap e.symm).comp a) v,
    fun a v => T.backward ((asMap e.symm).comp a) v⟩⟩

def Coordinates.back (T : Coordinates inc F x) (b : Z) (y : X) (hy : y = F b) :
    C(D x,D y) := by
  subst y
  exact (asMap (T.e b).symm)

omit [CWStructure X] in
lemma coordinates_move (M : Coefficients inc) (T : Coordinates inc F x)
    (g : C(Sphere 2,D x)) {b c : Z} (p : Path b c) :
    lifted M.L ⟦p.map F.continuous⟧ (readLoop M ((asMap (T.e c).symm).comp g)) =
      readLoop M ((asMap (T.e b).symm).comp g) := by
  obtain ⟨q,rfl,rfl⟩ := p
  apply (LinearEquiv.symm_apply_eq _).mpr
  exact (M.move (F.comp q)
    (fun t => (T.e (q t)).symm (g (positive 0)))
    (fun t => around ((asMap (T.e (q t)).symm).comp g))
    (T.backward (q.comp ⟨Prod.fst,continuous_fst⟩)
      (g.comp ⟨fun z => positive z.2,positive_continuous.comp continuous_snd⟩))).symm

def Coordinates.trace (T : Coordinates inc F x) (s : Section inc 1)
    {K : Type} [TopologicalSpace K] (a : C(K,Z)) (h : ∀ z, F (a z) ∈ skeletonLT X 2) :
    C(K,D x) :=
  ⟨fun z => T.e (a z) (s.val ⟨_,h z⟩),T.forward a _
    (s.cont.comp ((F.continuous.comp a.continuous).subtype_mk h))⟩

lemma slice (M : Coefficients inc) (T : Coordinates inc F x) (s : Section inc 1)
    (a : C(Disk 2,Z)) {b : Z} (p : Path b (a (center 2))) (y : X) (hy : y = F b)
    (g : C(Sphere 2,D x)) (h : ∀ z, F (a (boundaryInclusion 2 z)) ∈ skeletonLT X 2)
    (hg : ∀ z, g z = T.e (a (boundaryInclusion 2 z)) (s.val ⟨_,h z⟩))
    (d : C(Disk 2,X)) (e : d = F.comp a)
    (hd : ∀ z, d (boundaryInclusion 2 z) ∈ skeletonLT X 2)
    (v : Coeff M.L (d (center 2))) (hv : ∀ U, v = readLoop M (traceLoop s d hd U)) :
    lifted M.L ⟦(p.map F.continuous).cast hy
      (congrArg (fun k : C(Disk 2,X) => k (center 2)) e)⟧ v =
      readLoop M ((T.back b y hy).comp g) := by
  subst d y
  rw [hv (T.onDisk a)]
  have eq : traceLoop s (F.comp a) hd (T.onDisk a) =
      (asMap (T.e (a (center 2))).symm).comp g := by
    exact ContinuousMap.ext fun z => congrArg (T.e (a (center 2))).symm (hg z).symm
  rw [eq]
  exact coordinates_move M T g p

omit [CWStructure X] [CWStructure Y] in
lemma pullCharts (f : C(Y,X)) (charts : Charts inc) : Charts (pullInc inc f) := by
  intro n d
  obtain ⟨T⟩ := charts n (f.comp d)
  exact ⟨⟨T.e,T.normalized,fun a v h => T.forward a v (continuous_snd.comp h),
    fun a v => (d.continuous.comp a.continuous).prodMk (T.backward a v)⟩⟩

omit [CWStructure X] [CWStructure Y] in
lemma pullCont (hc : ∀ x, Continuous (inc x)) (f : C(Y,X)) (y : Y) :
    Continuous (pullInc inc f y) := continuous_const.prodMk (hc _)

/-- Use the prism chart also on the complement of the incidence disks. Its outer
trace is freely homotopic to the original one, and each inner trace computes
the cell value transported back along the indicated diagonal path. -/
lemma signed (hi : ∀ x, Continuous (inc x)) (hs : Simple D) (charts : Charts inc)
    (M : Coefficients inc) (s : Section inc 1) (w : Cells M.L 2) (hw : Values M s w)
    (f : C(Y,X)) (hf : Cellular f) : SignedPull M s w f hf := by
  intro c
  obtain ⟨P⟩ := pieces f hf c
  refine ⟨P,fun U => ?_⟩
  let d := f.comp (characteristic Y 2 c)
  let b : Disk 2 × I := (center 2,0)
  let y := d (center 2)
  have hy : y = P.G b := (P.start _).symm
  let e : Disk 3 ≃ₜ Disk 2 × I :=
    (CellularApproximation.Cylinder.prismHomeomorph 2).trans (Homeomorph.prodComm _ _)
  obtain ⟨x,⟨T⟩⟩ := coordinates charts e P.G
  let r := T.back b y hy
  let a : C(Disk 2,Disk 2 × I) := ⟨fun z => (z,0),continuous_id.prodMk continuous_const⟩
  let bd : C(I × Sphere 2,Disk 2 × I) :=
    ⟨fun z => (boundaryInclusion 2 z.2,z.1),
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _).prodMk continuous_fst⟩
  have hbd (z) : P.G (bd z) ∈ skeletonLT X 2 := by
    rw [show P.G (bd z) = d (boundaryInclusion 2 z.2) from P.fixed _ _]
    exact hf 1 (attachingMap 2 c z.2).property
  let H := T.trace s bd hbd
  let g := H.comp (⟨fun z => (0,z),continuous_const.prodMk continuous_id⟩ : C(Sphere 2,I × Sphere 2))
  let j : C((Rest P.disks).sub,Disk 2 × I) :=
    ⟨fun z => (z.val.down,1),(continuous_uliftDown.comp continuous_subtype_val).prodMk continuous_const⟩
  let k := T.trace s j (fun z => P.rest _ z.property)
  let t := sectionMap s f hf
  have val (V : Chart inc d) :
      value (pull M f) t c U = readLoop M
        (traceLoop s d (fun z => hf 1 (attachingMap 2 c z).property) V) := by
    let W : Chart (pullInc inc f) (characteristic Y 2 c) :=
      ⟨V.e,V.normalized,fun l v h => V.forward l v (continuous_snd.comp h),
        fun l v => ((characteristic Y 2 c).continuous.comp l.continuous).prodMk (V.backward l v)⟩
    exact chart_independent (pull M f) (pullCont hi f) t c U W
  have start := slice M T s a (Path.refl b) y hy g (fun z => hbd (0,z)) (fun _ => rfl)
    d (ContinuousMap.ext fun z => (P.start z).symm) (fun z => hf 1 (attachingMap 2 c z).property)
    (value (pull M f) t c U) val
  have first : value (pull M f) t c U = readLoop M (r.comp g) := by
    have hp : ∀ (p : Path y y), (∀ i, p i = P.G b) →
        lifted M.L ⟦p⟧ (value (pull M f) t c U) = value (pull M f) t c U := by
      intro p h
      rw [show p = Path.refl y from Path.ext (funext fun i => (h i).trans hy.symm)]
      exact back_id _
    exact (hp _ (fun _ => rfl)).symm.trans start
  have hom : readLoop M (r.comp g) = readLoop M ((r.comp k).comp (outer P.disks)) :=
    congrArg Multiplicative.toAdd (free_invariance M y (hi _) _ _ (r.comp H)
      (fun _ => rfl) (fun _ => rfl))
  let := (hs y).1
  refine first.trans (hom.trans ((read_sum M P.disks P.sign P.oriented (r.comp k)).trans ?_))
  apply Finset.sum_congr rfl
  intro i _
  let l : C(Disk 2,Disk 2 × I) :=
    ⟨fun z => (P.disks.param i z,1),(P.disks.param i).continuous.prodMk continuous_const⟩
  let p : Path b (l (center 2)) :=
    ⟨⟨fun t => (radius (P.disks.param i (center 2)) t,t),
      (radius _).continuous.prodMk continuous_id⟩,by simp [b],by simp [l]⟩
  have h := slice M T s l p y hy (k.comp (inner P.disks i))
    (fun z => P.rest _ (P.disks.bd i _ (mem_sphere_zero_iff_norm.mp z.property)))
    (fun _ => rfl) (characteristic X 2 (P.cell i))
    (ContinuousMap.ext fun z => (P.onDisk i z).symm)
    (fun z => (attachingMap 2 (P.cell i) z).property) (w (P.cell i)) (hw _)
  exact congrArg (fun v => P.sign i • v) h.symm

section Pullback
variable {L : LocalSystems.integral.{0,u} X} {n : ℕ}

abbrev pulled (L : LocalSystems.integral.{0,u} X) (f : C(Y,X)) :=
  LocalSystems.pullback (TopCat.ofHom f) L

def pre (f : C(Y,X)) (z : Co L n) : Co (pulled L f) n :=
  fun a => z (postcompose (TopCat.ofHom f) a)

omit [CWStructure X] [CWStructure Y] in
lemma pre_d (f : C(Y,X)) (z : Co L n) : pre f (δ L n z) = δ (pulled L f) n (pre f z) :=
  (((Compare.maps (K := L) (L := pulled L f) (TopCat.ofHom f) n).2 (𝟙 _)).1.2 z).symm

def preZ (f : C(Y,X)) (z : AddMonoidHom.ker (δ L 2)) :
    AddMonoidHom.ker (δ (pulled L f) 2) :=
  ⟨pre f z.val,by
    change δ (pulled L f) 2 (pre f z.val) = 0
    rw [← pre_d,show δ L 2 z.val = 0 from z.property]
    rfl⟩

omit [CWStructure X] [CWStructure Y] in
lemma pre_eq (f : C(Y,X)) {z w : AddMonoidHom.ker (δ L 2)}
    (h : (QuotientAddGroup.mk z : H2 L) = QuotientAddGroup.mk w) :
    (QuotientAddGroup.mk (preZ f z) : H2 (pulled L f)) = QuotientAddGroup.mk (preZ f w) := by
  rw [← sub_eq_zero] at h ⊢
  change (QuotientAddGroup.mk (z-w) : H2 L) = 0 at h
  change (QuotientAddGroup.mk (preZ f z - preZ f w) : H2 (pulled L f)) = 0
  obtain ⟨t,ht⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
  refine (QuotientAddGroup.eq_zero_iff _).mpr ⟨pre f t,?_⟩
  change δ L 1 t = z.val - w.val at ht
  change δ (pulled L f) 1 (pre f t) = pre f (z.val - w.val)
  rw [← pre_d,ht]

end Pullback

def Witness (M : Coefficients inc) (h : H2 M.L) : Prop :=
  ∃ (s : Section inc 1) (w : Cells M.L 2), Values M s w ∧ Represents w h

lemma class_of_witness (hi : ∀ x, Function.Injective (inc x)) (hc : ∀ x, Continuous (inc x))
    (hs : Simple D) (charts : Charts inc) (M : Coefficients inc) (h : H2 M.L)
    (p : Witness M h) : ClassOf M h := by
  obtain ⟨s,w,hw,ph⟩ := p
  refine ⟨⟨s⟩,fun t => ?_⟩
  let T := fun c => (charts 2 (characteristic X 2 c)).some
  let v : Cells M.L 2 := fun c => value M t c (T c)
  have hv : Values M t v := fun c U => chart_independent M hc t c _ U
  refine ⟨v,hv,fun k => ?_⟩
  apply (independent M charts (Difference.general hi hc hs charts) t s v w hv hw k).trans
  refine ⟨fun q => ?_,fun e => e.symm ▸ ph⟩
  have r := rep_sub q ph
  rw [sub_self] at r
  exact sub_eq_zero.mp ((Components.all_cases DiskGenerator.geometry M.L).2 _ r)

lemma exists_class (hi : ∀ x, Function.Injective (inc x)) (hc : ∀ x, Continuous (inc x))
    (hs : Simple D) (charts : Charts inc) (M : Coefficients inc) : ∃ h, ClassOf M h := by
  obtain ⟨s⟩ := section_one hi hs charts
  let T := fun c => (charts 2 (characteristic X 2 c)).some
  let w : Cells M.L 2 := fun c => value M s c (T c)
  have hw : Values M s w := fun c U => chart_independent M hc s c _ U
  obtain ⟨k,hk⟩ := (Components.all_cases DiskGenerator.geometry M.L).1 w
    (cocycle hs charts M s w hw)
  exact ⟨k,class_of_witness hi hc hs charts M k ⟨s,w,hw,hk⟩⟩

/-- A single singular cocycle suffices, with one comparison to a section
on each base. The comparison can use different relative representatives. -/
def Universal (M : Coefficients inc) : Prop :=
  ∃ z : AddMonoidHom.ker (δ M.L 2), Witness M (QuotientAddGroup.mk z) ∧
    ∀ {Y : Type u} [TopologicalSpace Y] [CWStructure Y] (f : C(Y,X)),
      Witness (pull M f) (QuotientAddGroup.mk (preZ f z))

theorem of_universal (hi : ∀ x, Function.Injective (inc x)) (hc : ∀ x, Continuous (inc x))
    (hs : Simple D) (base : Result inc) (all : ∀ M : Coefficients inc, Universal M) :
    Natural inc := by
  obtain ⟨charts,_,M₀,_⟩ := base
  refine ⟨⟨M₀⟩,fun M => ?_⟩
  obtain ⟨z,hz,hf⟩ := all M
  refine ⟨_,class_of_witness hi hc hs charts M _ hz,?_⟩
  intro Y _ _ f
  refine ⟨?_,fun h s w hw => signed hc hs charts M s w hw f h⟩
  intro v hv
  refine ⟨preZ f v,fun _ => rfl,?_⟩
  have e : (QuotientAddGroup.mk (preZ f v) : H2 (pull M f).L) =
      QuotientAddGroup.mk (preZ f z) := pre_eq f hv
  rw [e]
  exact class_of_witness (fun y _ _ h => hi (f y) (congrArg Prod.snd h))
    (pullCont hc f) (fun y => hs (f y)) (pullCharts f charts) (pull M f) _ (hf f)

section
omit [CWStructure X] [CWStructure Y]
open P202.HurewiczOne P202Specs.HurewiczOne

/-- Choose vertices and lifts of singular edges. No continuity across different
edges is required. -/
structure Decoration (inc : ∀ x, D x → E) where
  v : ∀ x, D x
  lift : ∀ (p : C(I,X)) t, D (p t)
  cont : ∀ p, Continuous (fun t => inc _ (lift p t))
  left : ∀ p, lift p 0 = v (p 0)
  right : ∀ p, lift p 1 = v (p 1)

lemma decorate (hs : Simple D) (charts : Charts inc) : Nonempty (Decoration inc) := by
  let v := fun x => Classical.choice (hs x).1.nonempty
  have ex (p : C(I,X)) : ∃ l : ∀ t, D (p t), Continuous (fun t => inc _ (l t)) ∧
      l 0 = v (p 0) ∧ l 1 = v (p 1) := by
    obtain ⟨x,⟨T⟩⟩ := coordinates charts coord p
    let := (hs x).1
    let q := PathConnectedSpace.somePath (T.e 0 (v (p 0))) (T.e 1 (v (p 1)))
    refine ⟨fun t => (T.e t).symm (q t),T.backward (.id _) q.toContinuousMap,?_,?_⟩
    · simp
    · simp
  choose l hc h0 h1 using ex
  exact ⟨⟨v,l,hc,h0,h1⟩⟩

def Decoration.precomp (A : Decoration inc) (f : C(Y,X)) : Decoration (pullInc inc f) where
  v y := A.v (f y)
  lift p := A.lift (f.comp p)
  cont p := p.continuous.prodMk (A.cont (f.comp p))
  left p := A.left (f.comp p)
  right p := A.right (f.comp p)

variable {i j k : Z}
def Decoration.walk (A : Decoration inc) (T : Coordinates inc F x) (p : Path i j) :
    Path (T.e i (A.v _)) (T.e j (A.v _)) where
  toFun t := T.e (p t) (A.lift (F.comp p.toContinuousMap) t)
  continuous_toFun := T.forward p.toContinuousMap _ (A.cont (F.comp p.toContinuousMap))
  source' := by rw [A.left]; change T.e (p 0) (A.v _) = _; rw [p.source]
  target' := by rw [A.right]; change T.e (p 1) (A.v _) = _; rw [p.target]

def Coordinates.precomp (T : Coordinates inc F x) {W : Type} [TopologicalSpace W]
    (a : C(W,Z)) : Coordinates inc (F.comp a) x where
  e t := T.e (a t)
  forward p v := T.forward (a.comp p) v
  backward p v := T.backward (a.comp p) v

def triangle {W : Type} [TopologicalSpace W] {a b c : W}
    (p : Path a b) (q : Path b c) (r : Path a c) : Path a a := (p.trans q).trans r.symm

def Decoration.tri (A : Decoration inc) (T : Coordinates inc F x)
    (p : Path i j) (q : Path j k) (r : Path i k) :=
  triangle (A.walk T p) (A.walk T q) (A.walk T r)

def Coordinates.localVal (M : Coefficients inc) (T : Coordinates inc F x)
    {a : D x} (i : Z) (p : Path a a) : Coeff M.L (F i) :=
  count M (p.map (T.e i).symm.continuous)

lemma change_coordinates (M : Coefficients inc) (hc : ∀ x, Continuous (inc x))
    (T : Coordinates inc F x) {y : X} (U : Coordinates inc F y)
    (i : Z) (H : C(I × Z,Z)) (h0 : ∀ z, H (0,z) = i) (h1 : ∀ z, H (1,z) = z)
    {a : D x} {b : D y} (p : Path a a) (q : Path b b) (l : Path i i)
    (eq : ∀ t, U.e (l t) ((T.e (l t)).symm (p t)) = q t) :
    T.localVal M i p = U.localVal M i q := by
  let C₀ : C(Z × D x,D y) := ⟨fun z => U.e z.1 ((T.e z.1).symm z.2),
    U.forward ⟨Prod.fst,continuous_fst⟩ _ (T.backward ⟨Prod.fst,continuous_fst⟩
      ⟨Prod.snd,continuous_snd⟩)⟩
  let B : C(I × (Z × D x),D (F i)) :=
    ⟨fun z => (U.e i).symm (C₀ (H (z.1,z.2.1),z.2.2)),
      (U.e i).symm.continuous.comp (C₀.continuous.comp (by fun_prop))⟩
  refine (count_ext M _ _ ?_).trans ((move_map M hc _ (l.prod p) B).trans (count_ext M _ _ ?_))
  · intro t
    change _ = (U.e i).symm (C₀ (H (0,l t),p t))
    rw [h0]
    exact (Homeomorph.symm_apply_apply _ _).symm
  · intro t
    change (U.e i).symm (C₀ (H (1,l t),p t)) = _
    rw [h1]
    exact congrArg (U.e i).symm (eq t)

lemma tri_eq (M : Coefficients inc) (hc : ∀ x, Continuous (inc x))
    (A : Decoration inc) (T : Coordinates inc F x) {y : X} (U : Coordinates inc F y)
    (p : Path i j) (q : Path j k) (r : Path i k)
    (H : C(I × Z,Z)) (h0 : ∀ z, H (0,z) = i) (h1 : ∀ z, H (1,z) = z) :
    T.localVal M i (A.tri T p q r) = U.localVal M i (A.tri U p q r) := by
  apply change_coordinates M hc T U i H h0 h1 _ _ (triangle p q r)
  intro t
  let R (z : Z) (v : D x) := U.e z ((T.e z).symm v)
  change R (triangle p q r t) (A.tri T p q r t) = A.tri U p q r t
  simp only [Decoration.tri,triangle,Path.trans_apply]
  split_ifs <;> simp [R,Decoration.walk,Path.symm]

def contract {n : ℕ} (o : StandardSimplex n) : C(I × StandardSimplex n,StandardSimplex n) where
  toFun z := Convexity.convexCombPair (R := ℝ) (1 - (z.1 : ℝ)) (z.1 : ℝ)
    (sub_nonneg.mpr z.1.property.2) z.1.property.1 (by ring) o z.2
  continuous_toFun := by
    rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).continuous_iff]
    apply continuous_pi
    intro i
    simp only [Function.comp_def, Convexity.StdSimplex.weights_convexCombPair,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop

def recenter (T : Coordinates inc F x) (i : Z) : Coordinates inc F (F i) where
  e z := (T.e z).trans (T.e i).symm
  forward z v h := (T.e i).symm.continuous.comp (T.forward z v h)
  backward z v := T.backward z ⟨fun t => T.e i (v t),(T.e i).continuous.comp v.continuous⟩

def atVertex (charts : Charts inc) {n : ℕ} (a : Sim X n) :
    Coordinates inc (realize a) (vertex a 0) :=
  let h := coordinates charts (diskSimplexParametrization n).choose (realize a)
  recenter h.choose_spec.some (.single 0)

def entry₂ (M : Coefficients inc) (A : Decoration inc) (a : Sim X 2)
    (T : Coordinates inc (realize a) x) : Coeff M.L (vertex a 0) :=
  T.localVal M (.single 0) (A.tri T (vertexPath (0 : Fin 3) 1) (vertexPath 1 2) (vertexPath 0 2))

def singular (M : Coefficients inc) (charts : Charts inc) (A : Decoration inc) : Co M.L 2 :=
  fun a => entry₂ M A a (atVertex charts a)

lemma singular_eq (M : Coefficients inc) (hc : ∀ x, Continuous (inc x)) (charts : Charts inc)
    (A : Decoration inc) (a : Sim X 2) (T : Coordinates inc (realize a) x) :
    singular M charts A a = entry₂ M A a T := by
  apply tri_eq M hc _ _ _ _ _ _ (contract (.single 0 : StandardSimplex 2)) <;>
    intro z <;> simp [contract]

lemma singular_pre (M : Coefficients inc) (hc : ∀ x, Continuous (inc x)) (charts : Charts inc)
    (A : Decoration inc) (f : C(Y,X)) :
    pre f (singular M charts A) =
      singular (pull M f) (pullCharts f charts) (A.precomp f) := by
  funext a
  let b := postcompose (TopCat.ofHom f) a
  let S := atVertex charts b
  let U : Coordinates (pullInc inc f) (realize a) (vertex a 0) :=
    ⟨S.e,fun p v h => S.forward p v (continuous_snd.comp h),
      fun p v => ((realize a).continuous.comp p.continuous).prodMk (S.backward p v)⟩
  exact (singular_eq (pull M f) (pullCont hc f) _ (A.precomp f) a U).symm

end

open P202.HurewiczOne P202Specs.HurewiczOne Path.Homotopic.Quotient
section
omit [CWStructure X] [CWStructure Y]
variable {i j k : Z} {b : Z}
variable (M : Coefficients inc) (hc : ∀ x, Continuous (inc x)) (charts : Charts inc)
  (A : Decoration inc)

def weight {o a b : D x} (l : ∀ y, Path o y) (p : Path a b) :=
  count M (((l a).trans p).trans (l b).symm)

lemma weight_tri {o a b c : D x} (l : ∀ y, Path o y)
    (p : Path a b) (q : Path b c) (r : Path a c) :
    count M (triangle p q r) = weight M l q - weight M l r + weight M l p := by
  rw [show weight M l q - weight M l r + weight M l p =
    weight M l p + weight M l q + -weight M l r by abel]
  unfold weight
  rw [← count_trans,← count_symm,← count_trans,← count_conj M (l a) (triangle p q r)]
  apply count_eq
  simp only [triangle,Path.trans_symm,Path.symm_symm,mk_trans,mk_symm,← trans_assoc]
  have cancel {i j k : D x} (p : Q i j) (q : Q k j) : (p.trans q.symm).trans q = p := by
    rw [trans_assoc,symm_trans,trans_refl]
  rw [cancel,cancel]

def edgeWeight (T : Coordinates inc F x) {o : D x} (l : ∀ y, Path o y) (a : Sim Z 1) :=
  weight M l (A.walk T (simplexPath (X := TopCat.of Z) a))

lemma weight_path (T : Coordinates inc F x) {o : D x} (l : ∀ y, Path o y) (p : Path i j) :
    edgeWeight M A T l (PS p) = weight M l (A.walk T p) := by
  have aux {i j : Z} (q : Path i j) : weight M l (A.walk T q) =
      weight M l (A.walk T (show Path (q 0) (q 1) from ⟨q.toContinuousMap,rfl,rfl⟩)) := by
    obtain ⟨q,rfl,rfl⟩ := q
    rfl
  obtain ⟨p,rfl,rfl⟩ := p
  unfold edgeWeight
  rw [aux]
  let q : Path (p 0) (p 1) := ⟨p,rfl,rfl⟩
  have eq : (simplexPath (X := TopCat.of Z) (PS q)).toContinuousMap = p := by
    ext t
    change p (Convexity.StdSimplex.homeomorphI (Convexity.StdSimplex.homeomorphI.symm t)) = _
    rw [Homeomorph.apply_symm_apply]
  change weight M l (A.walk T (show Path _ _ from ⟨(simplexPath (X := TopCat.of Z) (PS q)).toContinuousMap,rfl,rfl⟩)) = _
  rw [eq]

lemma local_move (T : Coordinates inc F (F b)) (ht : ∀ a, T.e b a = a)
    (p : Path b i) {a : D (F b)} (l : Path a a) :
    lifted M.L ⟦p.map F.continuous⟧ (T.localVal M i l) = count M l := by
  have h (j k : Z) (q : Path j k) :
      lifted M.L ⟦q.map F.continuous⟧ (T.localVal M k l) = T.localVal M j l := by
    obtain ⟨q,rfl,rfl⟩ := q
    apply (LinearEquiv.symm_apply_eq _).mpr
    exact (M.move (F.comp q) (fun t => (T.e (q t)).symm a)
      (fun t => l.map (T.e (q t)).symm.continuous)
      (T.backward (q.comp ⟨Prod.fst,continuous_fst⟩)
        ⟨fun z : I × I => l z.2,l.continuous.comp continuous_snd⟩)).symm
  refine (h _ _ p).trans (count_ext M _ _ ?_)
  intro t
  exact (T.e b).injective ((Homeomorph.apply_symm_apply _ _).trans (ht _).symm)

include hc in
lemma local_tri (T : Coordinates inc F (F b)) (ht : ∀ a, T.e b a = a)
    (p : ∀ i, Path b i) (a : Sim Z 2) :
    test F (fun i => mk ((p i).map F.continuous)) (singular M charts A) a =
      count M (A.tri T ((vertexPath (0:Fin 3) 1).map (realize a).continuous)
        ((vertexPath (1:Fin 3) 2).map (realize a).continuous)
        ((vertexPath (0:Fin 3) 2).map (realize a).continuous)) := by
  unfold test
  rw [singular_eq M hc charts A (image F a) (T.precomp (realize a))]
  exact local_move M T ht (p (vertex a 0)) _

include hc in
/-- In one trivialization, close each lifted edge using paths to a common
basepoint. Their alternating sum reads the lifted triangle. -/
lemma local_formula (T : Coordinates inc F (F b)) (ht : ∀ a, T.e b a = a)
    (p : ∀ i, Path b i) {o : D (F b)} (l : ∀ y, Path o y) (a : Sim Z 2) :
    test F (fun i => mk ((p i).map F.continuous)) (singular M charts A) a =
      edgeWeight M A T l (face 0 a) - edgeWeight M A T l (face 1 a) +
      edgeWeight M A T l (face 2 a) := by
  rw [local_tri M hc charts A T ht p]
  rw [← vertexPath_face (X := TopCat.of Z) a 0,← vertexPath_face (X := TopCat.of Z) a 1,
    ← vertexPath_face (X := TopCat.of Z) a 2]
  rw [weight_path,weight_path,weight_path]
  exact weight_tri M l _ _ _

lemma tetra {G : Type*} [AddCommGroup G] (d : Sim Z 1 → G) (a : Sim Z 3) :
    let w := fun s : Sim Z 2 => d (face 0 s) - d (face 1 s) + d (face 2 s)
    w (face 0 a) - w (face 1 a) + w (face 2 a) - w (face 3 a) = 0 := by
  have e (i j : Fin 3) (h : i ≤ j) : face i (face j.succ a) = face j (face i.castSucc a) :=
    SSet.δ_comp_δ_apply (S := TopCat.toSSet.obj (TopCat.of Z)) h a
  have e01 : face 0 (face 1 a) = face 0 (face 0 a) := e 0 0 (by decide)
  have e02 : face 0 (face 2 a) = face 1 (face 0 a) := e 0 1 (by decide)
  have e03 : face 0 (face 3 a) = face 2 (face 0 a) := e 0 2 (by decide)
  have e12 : face 1 (face 2 a) = face 1 (face 1 a) := e 1 1 (by decide)
  have e13 : face 1 (face 3 a) = face 2 (face 1 a) := e 1 2 (by decide)
  have e23 : face 2 (face 3 a) = face 2 (face 2 a) := e 2 2 (by decide)
  simp only [e01,e02,e03,e12,e13,e23]
  abel

lemma stokes_three {L : LocalSystems.integral.{0,u} X} {v : X} (f : C(Z,X)) (k : ∀ y, Q v (f y))
    (hk : ∀ {i j} (p : Path i j), (k i).trans (mk (p.map f.continuous)) = k j)
    (z : Co L 2) (a : Sim Z 3) :
    test f k (δ L 2 z) a =
      test f k z (face 0 a) - test f k z (face 1 a) +
      test f k z (face 2 a) - test f k z (face 3 a) := by
  have e (i : Fin 4) : lifted L (k (vertex a 0))
      ((LocalSystems.faceTransport (X := TopCat.of X) L i (image f a)).symm
        (z (face i (image f a)))) = test f k z (face i a) := by
    let p := (straightPath (initial (Opposite.op (SimplexCategory.mk 3)))
      (faceInclusion i (.single 0))).map (realize a).continuous
    erw [test,← hk p,lifted_trans]
    rfl
  unfold test
  change lifted L _ (LocalSystems.coboundary (X := TopCat.of X) L 2 z (image f a)) = _
  rw [Compare.coboundary_eval,Fin.sum_univ_four]
  unfold lifted
  simp only [map_add,map_zsmul]
  unfold test lifted at e
  erw [e 0,e 1,e 2,e 3]
  norm_num [sub_eq_add_neg]

def originPath {n : ℕ} (z : StandardSimplex n) : Path (.single 0) z :=
  straightPath (n := Opposite.op (SimplexCategory.mk n)) _ _

lemma origin_coherent {n : ℕ} (f : C(StandardSimplex n,X)) {i j : StandardSimplex n}
    (p : Path i j) : (mk ((originPath i).map f.continuous)).trans (mk (p.map f.continuous)) =
      mk ((originPath j).map f.continuous) := by
  rw [← mk_trans,← Path.map_trans]
  exact Path.Homotopic.Quotient.eq.mpr ((show Path.Homotopic _ _ from
    ⟨simplexPathHomotopy _ _⟩).map f)

include hc in
lemma closed_singular [CWStructure X] (hs : Simple D) : δ M.L 2 (singular M charts A) = 0 := by
  funext s
  let f := realize s
  let b : StandardSimplex 3 := .single 0
  let a : Sim (StandardSimplex 3) 3 := (simplexEquiv (TopCat.of (StandardSimplex 3)) 3).symm (.id _)
  let T := recenter (atVertex charts s) b
  have ht (x) : T.e b x = x := Homeomorph.symm_apply_apply ((atVertex charts s).e b) x
  let K := fun i => mk ((originPath i).map f.continuous)
  let := (hs (f b)).1
  let o : D (f b) := A.v _
  let l := fun y => PathConnectedSpace.somePath o y
  have he := stokes_three f K (origin_coherent f) (singular M charts A) a
  have h := local_formula M hc charts A T ht originPath l
  have hz : test f K (δ M.L 2 (singular M charts A)) a = 0 := by
    rw [he]
    exact (by rw [h,h,h,h]; exact tetra (edgeWeight M A T l) a)
  exact lift_zero (K (vertex a 0)) hz
end
variable {i j k : Z}
section
variable (M : Coefficients inc) (hc : ∀ x, Continuous (inc x)) (charts : Charts inc)
  (A B : Decoration inc) (l : ∀ x, Path (A.v x) (B.v x))
omit [CWStructure X] [CWStructure Y]

def link (T : Coordinates inc F x) (i : Z) := (l (F i)).map (T.e i).continuous

def squarePath (T : Coordinates inc F x) (p : Path i j) :=
  box (link A B l T i) (A.walk T p) (B.walk T p) (link A B l T j)

def lineI : Path (.single 0 : StandardSimplex 1) (.single 1) where
  toFun := Convexity.StdSimplex.homeomorphI.symm
  continuous_toFun := Convexity.StdSimplex.homeomorphI.symm.continuous
  source' := by simp
  target' := by simp

def variation (a : Sim X 1) (T : Coordinates inc (realize a) x) :=
  T.localVal M (.single 0) (squarePath A B l T lineI)

def changeEdge : Co M.L 1 := fun a => variation M A B l a (atVertex charts a)

include hc in
lemma variation_eq (a : Sim X 1) (T : Coordinates inc (realize a) x) :
    changeEdge M charts A B l a = variation M A B l a T := by
  let U := atVertex charts a
  let o : StandardSimplex 1 := .single 0
  let p := box (Path.refl o) lineI lineI (Path.refl _)
  refine change_coordinates M hc U T o (contract o) (by intro; simp [contract])
    (by intro; simp [contract]) _ _ p ?_
  intro t
  let R (z : StandardSimplex 1) (v : D (vertex a 0)) := T.e z ((U.e z).symm v)
  change R (p t) (squarePath A B l U lineI t) = squarePath A B l T lineI t
  simp only [p,squarePath,box,Path.trans_apply]
  split_ifs <;> simp [R,link,Decoration.walk,Path.symm,o]

variable {b : Z}

include hc in
lemma edge_in_chart (T : Coordinates inc F (F b)) (ht : ∀ a, T.e b a = a)
    (p : ∀ i, Path b i) (a : Sim Z 1) :
    test F (fun i => mk ((p i).map F.continuous)) (changeEdge M charts A B l) a =
      count M (squarePath A B l T (simplexPath (X := TopCat.of Z) a)) := by
  unfold test
  rw [variation_eq M hc charts A B l (image F a) (T.precomp (realize a))]
  exact local_move M T ht (p (vertex a 0)) _

include hc in
lemma edge_on_path (T : Coordinates inc F (F b)) (ht : ∀ a, T.e b a = a)
    (p : ∀ i, Path b i) (q : Path i j) :
    test F (fun i => mk ((p i).map F.continuous)) (changeEdge M charts A B l) (PS q) =
      count M (squarePath A B l T q) := by
  have aux {i j : Z} (q : Path i j) : count M (squarePath A B l T q) =
      count M (squarePath A B l T (show Path (q 0) (q 1) from ⟨q.toContinuousMap,rfl,rfl⟩)) := by
    obtain ⟨q,rfl,rfl⟩ := q
    rfl
  obtain ⟨q,rfl,rfl⟩ := q
  rw [edge_in_chart M hc charts A B l T ht p,aux]
  let r : Path (q 0) (q 1) := ⟨q,rfl,rfl⟩
  have eq : (simplexPath (X := TopCat.of Z) (PS r)).toContinuousMap = q := by
    ext t
    change q (Convexity.StdSimplex.homeomorphI (Convexity.StdSimplex.homeomorphI.symm t)) = _
    rw [Homeomorph.apply_symm_apply]
  change count M (squarePath A B l T (show Path _ _ from ⟨(simplexPath (X := TopCat.of Z) (PS r)).toContinuousMap,rfl,rfl⟩)) = _
  rw [eq]

lemma reverse_box {a b c d : D x} (u : Path a c) (v : Path b d)
    (p : Path a b) (q : Path c d) :
    count M (box v p.symm q.symm u) = -count M (box u p q v) := by
  rw [← count_symm,← count_conj M p (box v p.symm q.symm u)]
  apply count_eq
  simp only [box,Path.trans_symm,Path.symm_symm,mk_trans,mk_symm,← trans_assoc]
  rw [trans_assoc _ (mk p) (mk p).symm, trans_symm, trans_refl]

lemma change_triangle (T : Coordinates inc F x) (p : Path i j) (q : Path j k) (r : Path i k) :
    count M (squarePath A B l T q) - count M (squarePath A B l T r) +
    count M (squarePath A B l T p) =
    count M (B.tri T p q r) - count M (A.tri T p q r) := by
  rw [show ∀ a b c : Coeff M.L x, a - b + c = c + a + -b by intros; abel]
  unfold squarePath
  rw [box_add,← reverse_box,box_add,count_loop]
  rfl

end

section
variable (M : Coefficients inc) (hc : ∀ x, Continuous (inc x)) (charts : Charts inc)
  (A B : Decoration inc) (l : ∀ x, Path (A.v x) (B.v x))

include hc in
/-- The edge squares compare arbitrary choices of lifted vertices and paths. -/
lemma variation_delta :
    δ M.L 1 (changeEdge M charts A B l) = singular M charts B - singular M charts A := by
  funext s
  let f := realize s
  let b : StandardSimplex 2 := .single 0
  let a : Sim (StandardSimplex 2) 2 := (simplexEquiv (TopCat.of (StandardSimplex 2)) 2).symm (.id _)
  let T := recenter (atVertex charts s) b
  have ht (x) : T.e b x = x := Homeomorph.symm_apply_apply ((atVertex charts s).e b) x
  let K := fun i => mk ((originPath i).map f.continuous)
  have e := stokes f K (origin_coherent f) (changeEdge M charts A B l) a
  rw [← vertexPath_face (X := TopCat.of (StandardSimplex 2)) a 0,
    ← vertexPath_face (X := TopCat.of (StandardSimplex 2)) a 1,
    ← vertexPath_face (X := TopCat.of (StandardSimplex 2)) a 2] at e
  have h {i j : StandardSimplex 2} (p : Path i j) := edge_on_path M hc charts A B l T ht originPath p
  have he : test f K (δ M.L 1 (changeEdge M charts A B l)) a =
      test f K (singular M charts B) a - test f K (singular M charts A) a := by
    rw [e,local_tri M hc charts B T ht originPath,local_tri M hc charts A T ht originPath]
    erw [h,h,h]
    exact change_triangle M A B l T _ _ _
  unfold test lifted at he
  rw [← map_sub] at he
  exact (LocalSystems.transport (X := TopCat.of X) M.L (K (vertex a 0))).symm.injective he
end

def Adapted (A : Decoration inc) (s : Section inc 1) : Prop :=
  ∀ (p : C(I,X)) (h : ∀ t, p t ∈ skeletonLT X 2) t, A.lift p t = s.val ⟨_,h t⟩

lemma adapted (hs : Simple D) (charts : Charts inc) (s : Section inc 1) :
    ∃ A : Decoration inc, Adapted A s := by
  classical
  let v (x : X) : D x := if h : x ∈ skeletonLT X 2 then s.val ⟨x,h⟩ else
    Classical.choice (hs x).1.nonempty
  have ex (p : C(I,X)) : ∃ l : ∀ t, D (p t), Continuous (fun t => inc _ (l t)) ∧
      l 0 = v (p 0) ∧ l 1 = v (p 1) ∧
      ∀ h : ∀ t, p t ∈ skeletonLT X 2, ∀ t, l t = s.val ⟨_,h t⟩ := by
    by_cases h : ∀ t, p t ∈ skeletonLT X 2
    · refine ⟨fun t => s.val ⟨_,h t⟩,s.cont.comp (p.continuous.subtype_mk h),?_,?_,fun _ _ => rfl⟩
      · simp [v,h]
      · simp [v,h]
    obtain ⟨x,⟨T⟩⟩ := coordinates charts coord p
    let := (hs x).1
    let q := PathConnectedSpace.somePath (T.e 0 (v (p 0))) (T.e 1 (v (p 1)))
    refine ⟨fun t => (T.e t).symm (q t),T.backward (.id _) q.toContinuousMap,?_,?_,
      fun k => (h k).elim⟩ <;> simp
  choose l hc h0 h1 he using ex
  exact ⟨⟨v,l,hc,h0,h1⟩,he⟩

variable (M : Coefficients inc) (hc : ∀ x, Continuous (inc x)) (charts : Charts inc)
  (A : Decoration inc) (s : Section inc 1) (ha : Adapted A s)

include ha hc in
lemma graph_zero : OnGraph (singular M charts A) := by
  intro u hu
  let f := realize u
  let b : StandardSimplex 2 := .single 0
  let a : Sim (StandardSimplex 2) 2 := (simplexEquiv (TopCat.of (StandardSimplex 2)) 2).symm (.id _)
  let T := recenter (atVertex charts u) b
  have ht (x) : T.e b x = x := Homeomorph.symm_apply_apply ((atVertex charts u).e b) x
  let g := T.trace s (.id _) hu
  have walk {i j : StandardSimplex 2} (p : Path i j) (t : I) :
      A.walk T p t = g (p t) :=
    congrArg (T.e (p t)) (ha (f.comp p.toContinuousMap) (fun t => hu (p t)) t)
  let p := vertexPath (0:Fin 3) 1
  let q := vertexPath (1:Fin 3) 2
  let r := vertexPath (0:Fin 3) 2
  have h : count M (A.tri T p q r) = count M ((triangle p q r).map g.continuous) := by
    apply count_ext
    intro t
    unfold triangle
    rw [Path.map_trans,Path.map_trans,← Path.map_symm]
    simp only [Decoration.tri,triangle,Path.trans_apply]
    split_ifs <;> simp [Path.symm,walk]
  have ht0 : mk ((triangle p q r).map g.continuous) = mk (Path.refl (g b)) := by
    have hp : mk (p.trans q) = mk r := Path.Homotopic.Quotient.eq.mpr
      ⟨simplexPathHomotopy _ _⟩
    rw [mk_map,triangle,mk_trans,hp,mk_symm,trans_symm]
    rfl
  have hz : count M (A.tri T p q r) = 0 := by
    rw [h,count_eq M ht0]
    exact (M.identify _ _).map_one
  exact lift_zero (mk ((originPath b).map f.continuous))
    ((local_tri M hc charts A T ht originPath a).trans hz)

include ha hc in
lemma cell_value (hs : Simple D) (c : Cell X 2) (a : Sim (Disk 2) 2)
    (h : Filling a) (U : Chart inc (characteristic X 2 c)) :
    test (characteristic X 2 c) (radial (characteristic X 2 c)) (singular M charts A) a =
      value M s c U := by
  let f := characteristic X 2 c
  let T : Coordinates inc f (f (center 2)) := ⟨U.e,U.forward,U.backward⟩
  let := (hs (f (center 2))).1
  let o := A.v (f (center 2))
  let l := fun y => PathConnectedSpace.somePath o y
  have e := local_formula M hc charts A T U.normalized radius l a
  rw [h.2.1,h.2.2,sub_add_cancel,weight_path] at e
  refine e.trans ?_
  unfold weight
  rw [count_conj]
  apply count_ext
  intro t
  exact congrArg (U.e (Difference.rim t)) (ha (f.comp Difference.rim.toContinuousMap)
    (fun t => (attachingMap 2 c (positive t)).property) t)

include hc in
/-- Replace a decoration by one agreeing with a section on the graph.
This changes the singular cocycle by a coboundary. Equal cone sides cancel
in the disk evaluation and the remaining edge is the positive circuit. -/
lemma represents_singular (hs : Simple D) (hi : ∀ x, Function.Injective (inc x))
    (z : AddMonoidHom.ker (δ M.L 2)) (hz : z.val = singular M charts A) :
    Witness M (QuotientAddGroup.mk z) := by
  obtain ⟨t⟩ := section_one hi hs charts
  obtain ⟨B,hB⟩ := adapted hs charts t
  have links (x : X) : Nonempty (Path (A.v x) (B.v x)) := by
    let := (hs x).1
    exact ⟨PathConnectedSpace.somePath _ _⟩
  let l := fun x => (links x).some
  let z' : AddMonoidHom.ker (δ M.L 2) := ⟨_,closed_singular M hc charts B hs⟩
  have e : (QuotientAddGroup.mk z' : H2 M.L) = QuotientAddGroup.mk z := by
    rw [← sub_eq_zero]
    change (QuotientAddGroup.mk (z'-z) : H2 M.L) = 0
    refine (QuotientAddGroup.eq_zero_iff _).mpr ⟨changeEdge M charts A B l,?_⟩
    change δ M.L 1 (changeEdge M charts A B l) = singular M charts B - z.val
    rw [hz,variation_delta M hc charts A B l]
  let T := fun c => (charts 2 (characteristic X 2 c)).some
  let w : Cells M.L 2 := fun c => value M t c (T c)
  exact ⟨t,w,fun c U => chart_independent M hc t c _ U,
    z',e,graph_zero M hc charts B t hB,fun c a h => cell_value M hc charts B t hB hs c a h (T c)⟩

include hc charts in
lemma universal (hs : Simple D) (hi : ∀ x, Function.Injective (inc x)) :
    Universal M := by
  obtain ⟨P⟩ := decorate hs charts
  let z : AddMonoidHom.ker (δ M.L 2) := ⟨_,closed_singular M hc charts P hs⟩
  refine ⟨z,represents_singular M hc charts P hs hi z rfl,?_⟩
  intro Y _ _ f
  exact represents_singular (pull M f) (pullCont hc f) (pullCharts f charts) (P.precomp f)
    (fun y => hs (f y)) (fun y _ _ h => hi (f y) (congrArg Prod.snd h)) (preZ f z)
    (singular_pre M hc charts P f)

theorem naturality (hi : ∀ x, Function.Injective (inc x)) (hcont : ∀ x, Continuous (inc x))
    (hs : Simple D) (base : Result inc) : Natural inc :=
  of_universal hi hcont hs base (fun N => universal N hcont base.1 hs hi)

theorem sphere : sphereType.{u} := by
  intro X _ _ V m hs
  exact naturality (unit_injective V m) (unit_continuous V m) hs (Loop.sphere V m hs)

theorem frames : framesType.{u} := by
  intro X _ _ V m k hs
  exact naturality (frame_injective V m k) (frame_continuous V m k) hs (Loop.frames V m k hs)

end JointTopology.Bundles.Loop.Obstruction.Naturality
