import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HTrunc
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HKill
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCellApprox
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_3
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.DiskBoundaryFilling
import Batteries.Tactic.OpenPrivate

noncomputable section
open P202.Cellular P202Specs.Topology Set Topology
open scoped unitInterval
universe u
namespace JointTopology.Homotopy.HTrunc
open Spec HCG.Spec
open private classes from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLift
open private casesDisk stageMono from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelCompact
open private preserves from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HKill

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

lemma move {y : Y} [PathConnectedSpace Y] {n : ℕ} (h : Truncated y n)
    (z : Y) : Truncated z n := by
  intro r hr
  obtain ⟨E,_⟩ := (C1_3.existence.1 Y y z (PathConnectedSpace.somePath y z) r).1
  let := h r hr
  exact E.surjective.subsingleton

lemma fill {y : Y} [PathConnectedSpace Y] {n : ℕ} (h : Truncated y n)
    (r : ℕ) (hr : n < r+1) (a : C(Sphere (r+2),Y)) :
    ∃ f : C(Disk (r+2),Y), ∀ z, f (boundaryInclusion _ z) = a z := by
  obtain ⟨p,_,_,_,_,rep⟩ := C1_1.spheres.{u} r
  obtain ⟨F,_,_,eq⟩ := rep Y (a p)
  let := move h (a p) r hr
  obtain ⟨H⟩ := (eq ⟨a,rfl⟩ ⟨ContinuousMap.const _ (a p),rfl⟩).mp (Subsingleton.elim _ _)
  obtain ⟨g,hg⟩ := P202.Topology.DiskBoundaryFilling.sphere_filling_of_nullhomotopic
    p a ⟨a p,⟨H.toHomotopy⟩⟩
  exact ⟨⟨fun x => g ⟨x.val, P202.Topology.HomotopyExtension.disk_norm_le _ x⟩,
    g.continuous.comp (continuous_subtype_val.subtype_mk _)⟩,hg⟩

private lemma layer {U V : Set X} {m : ℕ} (L : CellAttachment U V m)
    (f : C(U,Y)) (d : L.Index → C(Disk m,Y))
    (bd : ∀ i z, d i (boundaryInclusion m z) = f (L.attach i z)) :
    ∃ g : C(V,Y), (∀ x, g (Set.inclusion L.le x) = f x) ∧
      ∀ i z, g (L.disk i z) = d i z := by
  let q : C(U ⊕ (Σ _ : L.Index, Disk m), V) :=
    ⟨_, L.quotient_map.continuous⟩
  let a : C(U ⊕ (Σ _ : L.Index, Disk m), Y) :=
    ⟨Sum.elim f (fun p => d p.1 p.2), continuous_sum_dom.mpr
      ⟨f.continuous,continuous_sigma_iff.mpr fun i => (d i).continuous⟩⟩
  have normal (p) : (∃ x, q p = Set.inclusion L.le x ∧ a p = f x) ∨
      ∃ i z, q p = L.disk i (interiorInclusion m z) ∧ a p = d i (interiorInclusion m z) := by
    rcases p with x|⟨i,z⟩
    · exact .inl ⟨x,rfl,rfl⟩
    rcases casesDisk z with ⟨w,rfl⟩|⟨w,rfl⟩
    · exact .inr ⟨i,w,rfl,rfl⟩
    exact .inl ⟨_,L.boundary i w,bd i w⟩
  have fac : Function.FactorsThrough a q := by
    intro p r e
    rcases normal p with ⟨x,hx,px⟩|⟨i,z,hx,px⟩ <;>
      rcases normal r with ⟨y,hy,py⟩|⟨j,w,hy,py⟩ <;> rw [hx,hy] at e <;> rw [px,py]
    · exact congrArg f (Subtype.ext (congrArg (Subtype.val : V → X) e))
    · exact (L.interior_new j w ((congrArg Subtype.val e) ▸ x.property)).elim
    · exact (L.interior_new i z ((congrArg Subtype.val e.symm) ▸ y.property)).elim
    · have ee : (i,z) = (j,w) := L.interior_distinct e
      cases ee
      rfl
  have hq : IsQuotientMap q := L.quotient_map
  exact ⟨hq.lift a fac,fun x => DFunLike.congr_fun (hq.lift_comp a fac) (.inl x),
    fun i z => DFunLike.congr_fun (hq.lift_comp a fac) (.inr ⟨i,z⟩)⟩

/-- Extend a map subject to pointwise constraints along the relative filtration.
The same induction works for values in a path space with prescribed endpoints. -/
private lemma extend {A : Set X} (R : RelativeCWAttachment X A)
    (P : X → Y → Prop) (f : C(A,Y)) (hf : ∀ x, P x.val (f x))
    (step : ∀ m (i : (R.layer m).Index) (a : C(Sphere m,Y)),
      (∀ z, P (((R.layer m).attach i z).val) (a z)) →
      ∃ d : C(Disk m,Y), (∀ z, d (boundaryInclusion m z) = a z) ∧
        ∀ z, P ((R.layer m).disk i z).val (d z)) :
    ∃ g : C(X,Y), (∀ x : A, g x.val = f x) ∧ ∀ x, P x (g x) := by
  classical
  let S (m : ℕ) := {g : C(R.stage m,Y) // ∀ x, P x.val (g x)}
  let start : S 0 := ⟨f.comp ⟨Set.inclusion R.initial.le,continuous_inclusion _⟩,
    fun x => hf (Set.inclusion R.initial.le x)⟩
  have next (m : ℕ) (s : S m) : ∃ t : S (m+1),
      ∀ x, t.val (Set.inclusion (R.layer m).le x) = s.val x := by
    choose d bd good using fun i => step m i (s.val.comp ((R.layer m).attach i))
      (fun z => s.property _)
    obtain ⟨g,hg,hd⟩ := layer (R.layer m) s.val d bd
    refine ⟨⟨g,?_⟩,hg⟩
    intro x
    obtain ⟨p,rfl⟩ := (R.layer m).quotient_map.surjective x
    rcases p with x|⟨i,z⟩
    · exact (hg x).symm ▸ s.property x
    · exact (hd i z).symm ▸ good i z
  let seq : ∀ m, S m := Nat.rec start fun m s => (next m s).choose
  have agree {m n : ℕ} (h : m ≤ n) (x : X) (hx : x ∈ R.stage m) :
      (seq n).val ⟨x,stageMono R h hx⟩ = (seq m).val ⟨x,hx⟩ := by
    induction n,h using Nat.le_induction with
    | base => rfl
    | succ n h ih => exact ((next n (seq n)).choose_spec ⟨x,stageMono R h hx⟩).trans ih
  choose l hl using fun x : X => mem_iUnion.mp (show x ∈ ⋃ n, R.stage n by
    rw [R.exhaustive]; trivial)
  let g (x : X) := (seq (l x)).val ⟨x,hl x⟩
  have restrict (m) (x : R.stage m) : g x.val = (seq m).val x :=
    (agree (le_max_left (l x.val) m) _ (hl x.val)).symm.trans
      (agree (le_max_right (l x.val) m) _ x.property)
  refine ⟨⟨g,continuous_iff_isClosed.mpr ?_⟩,fun x => restrict 0 ⟨x.val,R.initial.ge x.property⟩,
    fun x => (seq (l x)).property ⟨x,hl x⟩⟩
  intro B hB
  apply (R.final_topology _).mpr
  intro m
  exact hB.preimage (show Continuous (fun x : R.stage m => g x.val) from
    (seq m).val.continuous.congr fun x => (restrict m x).symm)

open P202.Topology.CellularApproximation.Cylinder
open P202.Topology.HomotopyExtension

/-- Use disk HEP from each end to define the boundary map. On the rim the two
extensions agree, so switching at an interior time is continuous on the boundary. -/
private lemma prism {y : Y} [PathConnectedSpace Y] {n : ℕ} (h : Truncated y n)
    (m : ℕ) (hm : n < m) (f g : C(Disk m,Y)) (a : C(Sphere m,C(I,Y)))
    (ha : ∀ z, a z 0 = f (boundaryInclusion m z) ∧ a z 1 = g (boundaryInclusion m z)) :
    ∃ d : C(Disk m,C(I,Y)), (∀ z, d (boundaryInclusion m z) = a z) ∧
      ∀ z, d z 0 = f z ∧ d z 1 = g z := by
  obtain ⟨F,F0,Fs⟩ := diskHomotopyExtension m f a.uncurry (fun z => (ha z).1)
  let rev : C(Sphere m × I,Y) :=
    ⟨fun z => a.uncurry (z.1,σ z.2), by fun_prop⟩
  obtain ⟨G,G1,Gs⟩ := diskHomotopyExtension m g rev (by
    intro z
    change a z (σ 0) = _
    rw [unitInterval.symm_zero]
    exact (ha z).2)
  let e := prismHomeomorph m
  obtain ⟨t,ht,ht'⟩ := exists_between (zero_lt_one : (0 : I) < 1)
  let b (p : I × Disk m) := if p.1 ≤ t then F (p.2,p.1) else G (p.2,σ p.1)
  have side (z : Sphere m) (s : I) : G (boundaryInclusion m z,σ s) = a z s := by
    rw [Gs]
    change a z (σ (σ s)) = _
    rw [unitInterval.symm_symm]
  let j : C(Sphere (m+1),I × Disk m) :=
    ⟨fun z => e (boundaryInclusion _ z),e.continuous.comp
      (continuous_subtype_val.subtype_mk _)⟩
  have cb : Continuous (fun z => b (j z)) := by
    apply Continuous.if_le (F.continuous.comp (j.continuous.snd.prodMk j.continuous.fst))
      (G.continuous.comp (j.continuous.snd.prodMk
        (unitInterval.continuous_symm.comp j.continuous.fst))) j.continuous.fst continuous_const
    intro z hz
    have he : ‖(j z).2.val‖ = 1 := by
      apply (disk_norm_le _ _).eq_of_not_lt
      intro hl
      have lt := (prismHomeomorph_interior m (boundaryInclusion _ z)).mpr
        ⟨ht.trans_eq hz.symm,hz.trans_lt ht',hl⟩
      exact lt.ne (by simp [boundaryInclusion])
    let w : Sphere m := ⟨(j z).2.val, by simpa only [Metric.mem_sphere,dist_zero_right] using he⟩
    exact (Fs w (j z).1).trans (side w _).symm
  have ex : ∃ k : C(Disk (m+1),Y), ∀ z : Sphere (m+1),
      k (boundaryInclusion _ z) = b (j z) := by
    cases m with
    | zero => omega
    | succ r => exact fill h r hm ⟨_,cb⟩
  obtain ⟨k,hk⟩ := ex
  have val (p : I × Disk m) (hp : ¬ (0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1 ∧ ‖p.2.val‖ < 1)) :
      k (e.symm p) = b p := by
    have he : ‖(e.symm p).val‖ = 1 := by
      apply (disk_norm_le _ _).eq_of_not_lt
      intro hl
      apply hp
      simpa only [e,Homeomorph.apply_symm_apply] using
        (prismHomeomorph_interior m (e.symm p)).mp hl
    let z : Sphere (m+1) := ⟨(e.symm p).val,by simpa only [Metric.mem_sphere,dist_zero_right] using he⟩
    exact (hk z).trans (congrArg b (e.apply_symm_apply p))
  let K : C(Disk m × I,Y) := ⟨fun z => k (e.symm (z.2,z.1)),by fun_prop⟩
  refine ⟨K.curry,?_,?_⟩
  · intro z
    apply ContinuousMap.ext
    intro s
    change k (e.symm (s,boundaryInclusion m z)) = _
    have he : ‖z.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using z.property
    rw [val _ (by simp [boundaryInclusion,he])]
    unfold b
    split
    · exact Fs z s
    · exact side z s
  · intro z
    change k (e.symm (0,z)) = _ ∧ k (e.symm (1,z)) = _
    rw [val _ (by simp), val _ (by simp)]
    simp [b,ht.le,ht'.not_ge,F0,G1]

private lemma extendMap [PathConnectedSpace Y] {y : Y} {n : ℕ} (h : Truncated y n)
    {i : C(X,Z)} (hi : IsClosedEmbedding i) (hb : CWSpec.lowerBound Z (range i) (n+2))
    (f : C(X,Y)) : ∃ g : C(Z,Y), g.comp i = f := by
  obtain ⟨R,low⟩ := hb
  let e := hi.isEmbedding.toHomeomorph
  obtain ⟨g,hg,_⟩ := extend R (fun _ _ => True) (f.comp ⟨e.symm,e.symm.continuous⟩)
    (fun _ => trivial) (by
      intro m c a _
      have hm : n+2 ≤ m := le_of_not_gt fun lt => (low m lt).false c
      obtain ⟨r,er⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
      rw [Nat.add_comm] at er
      subst m
      obtain ⟨d,hd⟩ := fill h r (by omega) a
      exact ⟨d,hd,fun _ => trivial⟩)
  exact ⟨g,ContinuousMap.ext fun x => (hg (e x)).trans (congrArg f (e.symm_apply_apply x))⟩

private lemma reflect [PathConnectedSpace Y] {y : Y} {n : ℕ} (h : Truncated y n)
    {i : C(X,Z)} (hi : IsClosedEmbedding i) (hb : CWSpec.lowerBound Z (range i) (n+2))
    (x : X) (f g : C(Z,Y)) (H : (f.comp i).HomotopicRel (g.comp i) {x}) :
    f.HomotopicRel g {i x} := by
  obtain ⟨R,low⟩ := hb
  obtain ⟨D⟩ := H
  let e := hi.isEmbedding.toHomeomorph
  let a : C(range i × I,Y) := ⟨fun p => D (p.2,e.symm p.1),
    D.continuous.comp (continuous_snd.prodMk (e.symm.continuous.comp continuous_fst))⟩
  let P (z : Z) (p : C(I,Y)) := p 0 = f z ∧ p 1 = g z
  have ha (z : range i) : P z.val (a.curry z) := by
    obtain ⟨w,rfl⟩ := e.surjective z
    change D (0,e.symm (e w)) = f (i w) ∧ D (1,e.symm (e w)) = g (i w)
    rw [e.symm_apply_apply,D.apply_zero,D.apply_one]
    exact ⟨rfl,rfl⟩
  obtain ⟨k,hk,hP⟩ := extend R P a.curry ha (by
    intro m c b hbc
    have hm : n+2 ≤ m := le_of_not_gt fun lt => (low m lt).false c
    let l : C(Disk m,Z) := ⟨fun z => ((R.layer m).disk c z).val,
      continuous_subtype_val.comp ((R.layer m).disk c).continuous⟩
    apply prism h m (by omega) (f.comp l) (g.comp l) b
    intro z
    change P (((R.layer m).disk c (boundaryInclusion _ z)).val) (b z)
    rw [(R.layer m).boundary]
    exact hbc z)
  refine ⟨{ toFun := fun p => k p.2 p.1
            continuous_toFun := k.uncurry.continuous.comp continuous_swap
            map_zero_left := fun z => (hP z).1
            map_one_left := fun z => (hP z).2
            prop' := ?_ }⟩
  rintro t _ rfl
  change k (e x).val t = f (i x)
  rw [hk]
  change D (t,e.symm (e x)) = _
  rw [e.symm_apply_apply]
  exact D.eq_fst _ (mem_singleton x)

private lemma positive {i : C(X,Z)} (hi : IsClosedEmbedding i) {n : ℕ}
    (hb : CWSpec.lowerBound Z (range i) (n+2)) (x : X) : Universal x i n := by
  intro Y _ _ y h
  apply classes (basedSetoid (i x) y) (basedSetoid x y)
    (fun g => ⟨g.val.comp i,g.property⟩)
  · intro f g
    refine ⟨reflect h hi hb x f.val g.val,?_⟩
    rintro ⟨H⟩
    exact ⟨{ toHomotopy := H.toHomotopy.compContinuousMap i
             prop' := by rintro t _ rfl; exact H.eq_fst _ (mem_singleton _) }⟩
  · intro b
    obtain ⟨g,hg⟩ := extendMap h hi hb b.val
    refine ⟨⟨g,(DFunLike.congr_fun hg x).trans b.property⟩,?_⟩
    change (g.comp i).HomotopicRel b.val {x}
    rw [hg]
    exact .refl _

private lemma bij {A B : Type u} [Subsingleton A] [Subsingleton B] [Nonempty A]
    (f : A → B) : Function.Bijective f :=
  ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨Classical.arbitrary A,Subsingleton.elim _ _⟩⟩

private lemma weakConst [PathConnectedSpace Y] (y : Y) (h : Truncated y 0) :
    HPi.Spec.weakEquivalence (ContinuousMap.const Y y) := by
  refine ⟨bij _,fun r z => ?_⟩
  let := move h z r (by omega)
  let := h r (by omega)
  exact bij (higherInduced r (⟨ContinuousMap.const Y y,rfl⟩ : PointedMap Y Y z y))

variable [CWStructure X]

/-- The constant endomorphism of a path-connected zero-type is a weak equivalence.
Relative reflection applies even when the target has no CW structure. -/
private lemma nullZero (x : X) (hx : x ∈ skeleton X 0)
    [PathConnectedSpace Y] (y : Y) (h : Truncated y 0) (f : C(X,Y)) (hf : f x = y) :
    f.HomotopicRel (ContinuousMap.const X y) {x} := by
  obtain ⟨A,hA⟩ := C2_3.vertexPair x hx
  rw [← hA]
  apply HWeakLift.reflectRel _ (weakConst y h) A
  · rw [hA]
    rintro _ rfl
    exact hf
  · exact .refl _

variable [ConnectedSpace X]

private lemma nullOne (x : X) (hx : x ∈ skeleton X 0) (hs : Subsingleton (HigherPi 1 X x))
    [PathConnectedSpace Y] (y : Y) (h : Truncated y 1) (f : C(X,Y)) (hf : f x = y) :
    f.HomotopicRel (ContinuousMap.const X y) {x} := by
  obtain ⟨W,tw,cw,i,pc,hv,sub,hb,_,lo,hi⟩ := HKill.truncation X x hx 1 le_rfl
  have tr : Truncated (i x) 0 := by
    intro r _
    cases r with
    | zero => exact (lo 0 le_rfl).surjective.subsingleton
    | succ r => exact hi _ (by omega)
  obtain ⟨j,hj,_,⟨D⟩⟩ := C2_3.whiteheadBased _ (weakConst _ tr) (i x) (i x) hv hv rfl
  obtain ⟨g,hg⟩ := extendMap h sub.1 hb f
  have K : (ContinuousMap.const X (g (i x))).HomotopyRel (g.comp i) {x} :=
    { toHomotopy := ((D.compContinuousMap g).toHomotopy.compContinuousMap i)
      prop' := by
        rintro t _ rfl
        exact congrArg g (D.eq_fst t (mem_singleton _)) }
  have hy : g (i x) = y := (DFunLike.congr_fun hg x).trans hf
  rw [hy,hg] at K
  exact ⟨K.symm⟩

private lemma pointPi [Subsingleton Y] (y : Y) : Truncated y 0 := by
  intro r _
  have : Subsingleton (CubeMap (r+1) y) :=
    ⟨fun a b => Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩
  exact (C1_1.representatives.1 r Y y).subsingleton

omit [CWStructure X] [ConnectedSpace X] in
private lemma pointUniversal [Subsingleton Z] (x : X) (i : C(X,Z)) (n : ℕ)
    (null : ∀ (Y : Type u) [TopologicalSpace Y] [PathConnectedSpace Y] (y : Y),
      Truncated y n → ∀ f : C(X,Y), f x = y → f.HomotopicRel (ContinuousMap.const X y) {x}) :
    Universal x i n := by
  intro Y _ _ y h
  have eq (g : basedMap (i x) y) : g.val = ContinuousMap.const Z y :=
    ContinuousMap.ext fun z => (congrArg g.val (Subsingleton.elim z (i x))).trans g.property
  apply classes (basedSetoid (i x) y) (basedSetoid x y)
    (fun g => ⟨g.val.comp i,g.property⟩)
  · intro a b
    have e : a = b := Subtype.ext ((eq a).trans (eq b).symm)
    subst b
    exact ⟨fun _ => ContinuousMap.HomotopicRel.refl _,fun _ => ContinuousMap.HomotopicRel.refl _⟩
  · intro b
    exact ⟨⟨ContinuousMap.const Z y,rfl⟩,(null Y y h b.val b.property).symm⟩

private lemma vertexAll {W : Type u} [TopologicalSpace W] [CWStructure W]
    {w : W} (hw : w ∈ skeleton W 0) (k : ℕ) : w ∈ skeleton W k := by
  rw [P202.Topology.skeletonIndexing]
  apply skeletonLT_mono (show 1 ≤ k+1 by omega)
  rwa [← P202.Topology.skeletonIndexing 0]

private lemma pointStage (x : X) (hx : x ∈ skeleton X 0) (b n : ℕ) (hn : n ≤ b)
    (hb : b = 0 ∨ (b = 1 ∧ Subsingleton (HigherPi 1 X x))) :
    Nonempty (Stage x b n) := by
  obtain ⟨A,hA⟩ := C2_3.vertexPair x hx
  obtain ⟨cw,e,he⟩ := CWTopology.induced A
  let a : A := ⟨x,hA.ge (mem_singleton x)⟩
  have uniq (z : A) : z = a := Subtype.ext (mem_singleton_iff.mp (hA.le z.property))
  let : Subsingleton A := ⟨fun z w => (uniq z).trans (uniq w).symm⟩
  let : Nonempty A := ⟨a⟩
  have hv : a ∈ skeleton A 0 := by
    simp only [skeleton,mem_iUnion] at hx ⊢
    obtain ⟨m,hm,c,hc⟩ := hx
    have sel := selected_of_openCell_mem A c hc a.property
    obtain ⟨z,_⟩ := hc
    exact ⟨m,hm,e m ⟨c,sel⟩,z,uniq _⟩
  let := CWTopology.localPaths X
  let : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  let : PathConnectedSpace A := ⟨⟨a⟩,fun z w => by rw [uniq z,uniq w]⟩
  let i := ContinuousMap.const X a
  refine ⟨⟨A,i,hv,fun k _ _ => vertexAll hv k,fun _ => inferInstance,
    fun h => (hn.not_gt h).elim,bij _,?_,fun r _ => pointPi a r (by omega),?_⟩⟩
  · intro r hr
    have hs : Subsingleton (HigherPi (r+1) X x) := by
      rcases hb with h | ⟨h,hs⟩
      · omega
      have : r = 0 := by omega
      subst r
      exact hs
    let := pointPi a r (by omega)
    exact bij (higherInduced r (⟨i,rfl⟩ : PointedMap X A x a))
  · apply pointUniversal
    intro Y _ _ y h f hf
    by_cases nz : n = 0
    · subst n
      exact nullZero x hx y h f hf
    rcases hb with h0|⟨h1,hs⟩
    · omega
    have : n = 1 := by omega
    subst n
    exact nullOne x hx hs y h f hf

private lemma stageExists (x : X) (hx : x ∈ skeleton X 0) (b : ℕ)
    (hb : b = 0 ∨ (b = 1 ∧ Subsingleton (HigherPi 1 X x))) (n : ℕ) :
    ∃ P : Stage x b n, b < n → CWSpec.lowerBound P.space (range P.i) (n+2) := by
  rcases le_or_gt n b with h|h
  · obtain ⟨P⟩ := pointStage x hx b n h hb
    exact ⟨P,fun hn => (h.not_gt hn).elim⟩
  obtain ⟨W,tw,cw,i,pc,hv,sub,lb,co,lo,hi⟩ := HKill.truncation X x hx n (by omega)
  have hc : Cellular i := by
    intro k
    rw [P202.Topology.skeletonIndexing,P202.Topology.skeletonIndexing]
    exact preserves sub _
  exact ⟨⟨W,i,hv,hc,fun le => (h.not_ge le).elim,fun _ => sub,
    co,lo,hi,positive sub.1 lb x⟩,fun _ => lb⟩

omit [ConnectedSpace X] in
private lemma bonding {x : X} {b n : ℕ} (P : Stage x b (n+1)) (Q : Stage x b n)
    (lb : b < n+1 → CWSpec.lowerBound P.space (range P.i) (n+1+2)) :
    ∃ q : C(P.space,Q.space), Cellular q ∧ q.comp P.i = Q.i := by
  rcases le_or_gt n b with hn|hn
  · let := Q.point hn
    exact ⟨ContinuousMap.const _ (Q.i x),fun k _ _ => vertexAll Q.vertex k,
      ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩
  have gt : b < n+1 := by omega
  have tr : Truncated (Q.i x) (n+1) := fun r hr => Q.high r (by omega)
  obtain ⟨emb,A,hA,e,he⟩ := P.inclusion gt
  obtain ⟨q,hq⟩ := extendMap tr emb (lb gt) Q.i
  have rel (k : ℕ) : MapsTo q (A.carrier ∩ skeleton P.space k) (skeleton Q.space k) := by
    rintro z ⟨hz,hs⟩
    simp only [skeleton,mem_iUnion] at hs
    obtain ⟨m,hm,c,hc⟩ := hs
    have sel := selected_of_openCell_mem A c hc hz
    obtain ⟨d,hd⟩ := (e m).surjective ⟨c,sel⟩
    obtain ⟨w,rfl⟩ := hc
    have eq : interiorMap P.space m c w = P.i (interiorMap X m d w) := by
      have he' := he m d
      rw [hd] at he'
      exact DFunLike.congr_fun he' (interiorInclusion m w)
    rw [eq,← ContinuousMap.comp_apply,hq]
    apply Q.cellular
    exact mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨hm,mem_iUnion.mpr ⟨d,w,rfl⟩⟩⟩
  obtain ⟨g,hg,⟨H⟩⟩ := relativeCellularApproximation A q rel
  refine ⟨g,hg,ContinuousMap.ext fun z => ?_⟩
  have mem : P.i z ∈ A.carrier := hA.ge (mem_range_self z)
  exact (H.fst_eq_snd mem).symm.trans (DFunLike.congr_fun hq z)

theorem tower : Spec.tower.{u} := by
  intro X _ _ _ x hx b hb
  choose P lb using stageExists x hx b hb
  choose q hc he using fun n => bonding (P (n+1)) (P n) (lb (n+1))
  exact ⟨P,q,fun n => ⟨hc n,he n⟩⟩

end JointTopology.Homotopy.HTrunc
