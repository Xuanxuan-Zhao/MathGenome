import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HBarRational
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HBarHomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BCircle
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DCup
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients

noncomputable section
namespace JointTopology.Homotopy.Bar.Rational
open P202.Cellular P202Specs.Topology P202Specs.SingularChains P202Specs.CupProduct
open P202Specs.CohomologyPairs P202Specs.HurewiczOne
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

theorem dual : dualSpec.{u} := fun X n =>
  P202.UniversalCoefficients.evaluation_bijective ℚ (ordinaryComplex ℚ ℚ X) n

theorem stages : stagesSpec := by
  have step (j : ℕ) (z : ℤ) :
      stage (j+1) (Multiplicative.ofAdd (((j+1 : ℕ) : ℤ) * z)) =
        stage j (Multiplicative.ofAdd z) := by
    apply Multiplicative.toAdd.injective
    change (((((j+1 : ℕ) : ℤ) * z : ℤ) : ℚ) / ((j+1).factorial : ℚ)) =
      (z : ℚ) / (j.factorial : ℚ)
    rw [Nat.factorial_succ, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    exact mul_div_mul_left _ _ (by positivity)
  refine ⟨?_, monotone_nat_of_le_succ ?_, ?_, step⟩
  · intro j x y h
    apply Multiplicative.toAdd.injective
    have e := congrArg Multiplicative.toAdd h
    change (x.toAdd : ℚ) / (j.factorial : ℚ) = (y.toAdd : ℚ) / (j.factorial : ℚ) at e
    exact_mod_cast (div_left_inj' (show (j.factorial : ℚ) ≠ 0 by positivity)).mp e
  · rintro j _ ⟨z,rfl⟩
    exact ⟨_,step j z.toAdd⟩
  · intro x
    let q := x.toAdd
    obtain ⟨k,hk⟩ := Nat.dvd_factorial q.den_pos (le_refl q.den)
    have kp : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ Nat.factorial_pos q.den)
    refine ⟨q.den, Multiplicative.ofAdd (q.num * (k : ℤ)), ?_⟩
    apply Multiplicative.toAdd.injective
    change ((q.num * (k : ℤ) : ℤ) : ℚ) / (q.den.factorial : ℚ) = q
    rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_div_mul_right _ _ (by positivity)]
    exact Rat.num_div_den q

theorem barPath (G : Type u) [Group G] : PathConnectedSpace (BG G) := by
  let := (bar_contraction G).1
  exact (bar_quotient_map G).surjective.pathConnectedSpace (barMap G).hom.continuous

theorem transitions : transitionsSpec := by
  obtain ⟨b,_,hb⟩ := classifyingSpace.{0}.2.2.2.2.2
  obtain ⟨h,_,nh⟩ := HHureOne.hurewiczOne.{0}
  let (G : Type) [Group G] : PathConnectedSpace (BG G) := barPath G
  let p (G : Type) [Group G] := (HPi.Spec.oneEquiv (vertex G)).trans (b G)
  let e (G : Type) [CommGroup G] :=
    (MulEquiv.toAdditive (Abelianization.equivOfComm.trans
      (p G).symm.abelianizationCongr)).trans (h (BG G) (vertex G))
  refine ⟨e, ?_⟩
  intro G A _ _ f g
  let m : PointedMap (BG G) (BG A) (vertex G) (vertex A) :=
    ⟨(mapB f).hom, (bar_natural.2 f).2.1⟩
  have eq : HPi.Spec.induced 0 m ((p G).symm g) = (p A).symm (f g) := by
    apply (p A).injective
    rw [MulEquiv.apply_symm_apply]
    obtain ⟨a,ha⟩ := P202.Topology.cubeClass_surjective ((p G).symm g)
    have hg := congrArg (p G) ha
    rw [MulEquiv.apply_symm_apply] at hg
    rw [← ha, ← hg]
    change b A (HPi.Spec.oneEquiv _ (cubeClass (cubeMap m a))) =
      f (b G (HPi.Spec.oneEquiv _ (cubeClass a)))
    rw [C1_1.lowDegrees.{0,0}.1, C1_1.lowDegrees.{0,0}.1]
    have hh := hb f m.point (loopClass (genLoopEquivOfUnique (Fin 1) a))
    rw [P202.Topology.inducedFormula] at hh
    exact hh
  refine (nh _ _ _ _ m (Abelianization.of ((p G).symm g))).symm.trans ?_
  change h _ _ (Additive.ofMul (Abelianization.of (HPi.Spec.induced 0 m ((p G).symm g)))) = _
  rw [eq]
  rfl

open P202.Topology Set Topology
open P202.Topology.SurfaceBouquet (edgeCircle edgeCircle_continuous edgeCircle_surjective
  edgeCircle_openDisk intervalCircleHomeomorph openDiskIntervalHomeomorph)

private def CC : ℕ → Type
  | 0 | 1 => Unit
  | _+2 => Empty

private def chartC : ∀ n, CC n → C(Disk n, Circle)
  | 0, _ => ContinuousMap.const _ 1
  | 1, _ => ⟨edgeCircle, edgeCircle_continuous⟩
  | _+2, e => Empty.elim e

private theorem circleCW : ∃ W : CWStructure Circle, letI := W
    (1 : Circle) ∈ skeleton Circle 0 ∧ ∀ n, IsEmpty (Cell Circle (n+2)) := by
  classical
  let : CellStructure Circle := ⟨CC,chartC⟩
  have h0 (c : Cell Circle 0) : openCell Circle 0 c = {1} := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩; rfl
    · rintro (rfl : z = 1)
      exact ⟨⟨0,by simp [Metric.mem_ball]⟩,rfl⟩
  let k := openDiskIntervalHomeomorph.trans intervalCircleHomeomorph
  have h1 (c : Cell Circle 1) : interiorMap Circle 1 c = Subtype.val ∘ k :=
    funext edgeCircle_openDisk
  have dis (a : Cell Circle 0) (b : Cell Circle 1) :
      Disjoint (openCell Circle 0 a) (openCell Circle 1 b) := by
    rw [h0,openCell,h1]
    exact disjoint_left.mpr fun z hz ⟨t,ht⟩ => (k t).property (ht.trans hz)
  have hi (n) (c : Cell Circle n) : IsEmbedding (interiorMap Circle n c) := by
    match n with
    | 0 => exact IsEmbedding.of_subsingleton _
    | 1 => rw [h1]; exact IsEmbedding.subtypeVal.comp k.isEmbedding
    | _+2 => exact Empty.elim c
  have hd : (univ : Set (Σ n, Cell Circle n)).PairwiseDisjoint
      (fun d => openCell Circle d.1 d.2) := by
    rintro ⟨n,c⟩ _ ⟨m,d⟩ _ ne
    match n,m with
    | 0,0 => exact False.elim (ne (by cases c; cases d; rfl))
    | 1,1 => exact False.elim (ne (by cases c; cases d; rfl))
    | 0,1 => exact dis c d
    | 1,0 => exact (dis d c).symm
    | _+2,_ => exact Empty.elim c
    | _,_+2 => exact Empty.elim d
  have cover (z : Circle) : z ∈ openCell Circle 0 () ∨ z ∈ openCell Circle 1 () := by
    by_cases h : z = 1
    · left; rwa [h0]
    · right; rw [openCell,h1]
      obtain ⟨t,ht⟩ := k.surjective ⟨z,h⟩
      exact ⟨t,congrArg Subtype.val ht⟩
  have hc : ⋃ n, ⋃ c : Cell Circle n, openCell Circle n c = univ := by
    apply eq_univ_of_forall
    intro z
    exact mem_iUnion₂.mpr ((cover z).elim (fun h => ⟨0,(),h⟩) (fun h => ⟨1,(),h⟩))
  have hb (n) (c : Cell Circle n) :
      MapsTo (boundaryMap Circle n c) univ (skeletonLT Circle n) := by
    intro z _
    match n with
    | 0 =>
      have hz := z.property
      simp [show z.val = 0 from Subsingleton.elim _ _] at hz
    | 1 =>
      refine mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by decide,mem_iUnion.mpr ⟨(),?_⟩⟩⟩
      rw [h0]
      let j : Fin 1 × Bool := ⟨0,false⟩
      apply SurfaceBouquet.circleInclusion_injective 1 j
      exact (SurfaceBouquet.edgeCharacteristic_boundary 1 j z).trans
        (SurfaceBouquet.circleInclusion_one 1 j).symm
    | _+2 => exact Empty.elim c
  have hf (n) (c : Cell Circle n) : ∃ F : Finset (Σ m, Cell Circle m),
      closedCell Circle n c ⊆ ⋃ d ∈ F, openCell Circle d.1 d.2 := by
    refine ⟨{⟨0,()⟩,⟨1,()⟩}, fun z _ => mem_iUnion₂.mpr ?_⟩
    exact (cover z).elim (fun h => ⟨⟨0,()⟩,by simp,h⟩) (fun h => ⟨⟨1,()⟩,by simp,h⟩)
  have hw (A : Set Circle) : IsClosed A ↔
      ∀ n (c : Cell Circle n), IsClosed (characteristic Circle n c ⁻¹' A) := by
    exact ⟨fun h n c => h.preimage (characteristic Circle n c).continuous,
      fun h => (edgeCircle_continuous.isClosedMap.isQuotientMap edgeCircle_continuous
        edgeCircle_surjective).isCoinducing.isClosed_preimage.mp (h 1 ())⟩
  refine ⟨cwStructureOfWeak hi hd hc hb hf hw, ?_, fun n => inferInstanceAs (IsEmpty Empty)⟩
  exact mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by decide,mem_iUnion.mpr ⟨(),by rw [h0]; rfl⟩⟩⟩

theorem barCW (G : Type u) [Group G] :
    ∃ W : CWStructure (BG G), letI := W
      vertex G ∈ skeleton (BG G) 0 := by
  obtain ⟨e,_,h⟩ := bar_cells.{u}.1
  obtain ⟨W,idx,hc,_⟩ := h (orbits G)
  let := W
  obtain ⟨t,_,ht⟩ := (bar_cells.2 G).2.2
  let x : (orbits G).nonDegenerate 0 :=
    ⟨(projection G).app _ (fun _ => 1), by rw [SSet.nonDegenerate_zero]; trivial⟩
  refine ⟨W,mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by decide,mem_iUnion.mpr
    ⟨(idx 0).symm x,⟨0,by simp [Metric.mem_ball]⟩,?_⟩⟩⟩⟩
  unfold interiorMap
  rw [Function.comp_apply,hc,Equiv.apply_symm_apply,ht]
  exact congrArg _ (Subsingleton.elim _ _)

theorem compare {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] [ConnectedSpace X] [ConnectedSpace Y]
    {x : X} {y : Y} (hx : x ∈ skeleton X 0) (hy : y ∈ skeleton Y 0)
    (vx : ∀ n, Subsingleton (HigherPi (n+2) X x))
    (vy : ∀ n, Subsingleton (HigherPi (n+2) Y y))
    (e : Pi1 X x ≃* Pi1 Y y) : Nonempty (ContinuousMap.HomotopyEquiv X Y) := by
  obtain ⟨f,hf⟩ := C3_2.realize hx vy e.toMonoidHom
  obtain ⟨g,hg⟩ := C3_2.realize hy vx e.symm.toMonoidHom
  obtain ⟨l⟩ := C3_2.basedUnique hx vx (g.comp f) (PointedMap.id x) (by
    rw [induced_comp,hf,hg,P202.Topology.induced_id]
    ext a
    exact e.symm_apply_apply a)
  obtain ⟨r⟩ := C3_2.basedUnique hy vy (f.comp g) (PointedMap.id y) (by
    rw [induced_comp,hf,hg,P202.Topology.induced_id]
    ext a
    exact e.apply_symm_apply a)
  exact ⟨⟨f.map,g.map,⟨l.toHomotopy⟩,⟨r.toHomotopy⟩⟩⟩

theorem cyclicCompare (G : Type u) [Group G] (e : G ≃* Z) :
    Nonempty (ContinuousMap.HomotopyEquiv (BG G) Circle) := by
  obtain ⟨W,h⟩ := barCW G
  obtain ⟨D,hc,_⟩ := circleCW
  let := barPath G
  obtain ⟨b,_,_⟩ := classifyingSpace.{u}.2.2.2.2.2
  obtain ⟨w,_⟩ := Bundles.BCircle.winding.2
  let := Bundles.BCircle.winding.1.1.1.pathConnectedSpace
    BasicFundamentalGroups.circleCover.continuous
  exact compare h hc (classifyingSpace.2.2.2.2.1 G) (Bundles.BCircle.higher 1)
    ((b G).trans (e.trans w.symm))

theorem circle : circleSpec := cyclicCompare Z (MulEquiv.refl _)

open CategoryTheory HomologicalComplex P202Specs.CellularChains

open P202.Homology Normalized
abbrev Van (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  Subsingleton (homology ℚ ℚ (TopCat.of X) ((n+2 : ℕ) : ℤ))

theorem transfer {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) {n : ℕ} (h : Van Y n) : Van X n := by
  let F := homologyFunctor ℚ ℚ ((n+2 : ℕ) : ℤ)
  let f := TopCat.ofHom e.toFun
  let g := TopCat.ofHom e.invFun
  obtain ⟨H⟩ := e.left_inv
  have eq : F.map f ≫ F.map g = 𝟙 _ := by
    rw [← F.map_comp, ← F.map_id]
    exact (P202.PrismHomotopy.homology ℚ ℚ (f := f ≫ g) (g := 𝟙 _) H _).1
  constructor
  intro a b
  have E := congrArg (F.map g) (h.elim (F.map f a) (F.map f b))
  rwa [← ModuleCat.comp_apply,← ModuleCat.comp_apply,eq] at E

theorem vanCy (G : Type u) [Group G] (e : G ≃* Z) (n : ℕ) : Van (BG G) n := by
  obtain ⟨f⟩ := cyclicCompare G e
  let Y := ULift.{u} Circle
  apply transfer (f.trans (Homeomorph.ulift.symm : Circle ≃ₜ Y).toHomotopyEquiv)
  obtain ⟨W,_,h⟩ := circleCW
  let := UniverseLift.cwStructure.{u} (X := Circle)
  have : IsEmpty (Cell Y (n+2)) := ⟨fun c => (h n).false c.down⟩
  obtain ⟨a,_⟩ := CellularComparison.comparison.{0,0,u} ℚ ℚ
  apply ModuleCat.isZero_iff_subsingleton.mp
  apply (a Y (n+2)).isZero_iff.mp
  apply ExactAt.isZero_homology
  apply ExactAt.of_isZero
  apply (cellGroupSumIso Y ℚ ℚ (n+2) (n+2)).isZero_iff.mp
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact ⟨fun x y => Finsupp.ext fun i => isEmptyElim i⟩

theorem barExact (G : Type u) [Group G] (n : ℕ) : Van (BG G) n ↔
    ∀ x, d G ℚ ℚ (n+1) x = 0 → ∃ y, d G ℚ ℚ (n+2) y = x := by
  obtain ⟨W,_,_,b,_,_,hb,_⟩ := cellularTheorem G ℚ ℚ
  obtain ⟨a,_⟩ := CellularComparison.comparison.{0,0,u} ℚ ℚ
  unfold Van
  rw [← ModuleCat.isZero_iff_subsingleton, ← (a (BG G) (n+2)).isZero_iff,
    ← exactAt_iff_isZero_homology, exactAt_iff' _ (n+3) _ (n+1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  let K := cellularComplex (BG G) ℚ ℚ
  change (∀ x, K.d (n+2) (n+1) x = 0 → ∃ y, K.d (n+3) (n+2) y = x) ↔ _
  have kd (j : ℕ) : K.d (j+1) j = differential (BG G) ℚ ℚ j := ChainComplex.of_d _ _ _
  rw [kd (n+1),kd (n+2)]
  change (∀ x, differential (BG G) ℚ ℚ (n+1) x = 0 →
    ∃ y, differential (BG G) ℚ ℚ (n+2) y = x) ↔ _
  constructor
  · intro h x hx
    obtain ⟨z,rfl⟩ := (b _).surjective x
    obtain ⟨t,rfl⟩ := h z ((b _).injective (by rw [hb,hx,map_zero]))
    exact ⟨b _ t,(hb _ _).symm⟩
  · intro h x hx
    obtain ⟨y,hy⟩ := h (b _ x) (by rw [← hb,hx,map_zero])
    obtain ⟨t,rfl⟩ := (b _).surjective y
    exact ⟨t,(b _).injective (by rw [hb,hy])⟩

theorem modelVan (X : Type u) [TopologicalSpace X] [CWStructure X]
    (m : HEM.Spec.Model Q 0 X) (n : ℕ) : Van X n := by
  let G := ULift.{u} Q
  let e : G ≃* Q := MulEquiv.ulift
  let L (j : ℕ) := ((stage j).range).comap e.toMonoidHom
  have hd : Directed (· ≤ ·) L :=
    (show Monotone L from fun _ _ h => Subgroup.comap_mono (stages.2.1 h)).directed_le
  have hu (g : G) : ∃ j, g ∈ L j := stages.2.2.1 (e g)
  obtain ⟨W,hv⟩ := barCW G
  obtain ⟨b,_,_⟩ := classifyingSpace.{u}.2.2.2.2.2
  let := barPath G
  let := m.connected
  obtain ⟨f⟩ := compare m.vertex hv (fun j => m.vanishes (j+1) (by omega))
    (classifyingSpace.2.2.2.2.1 G)
    (((HPi.Spec.oneEquiv m.point).symm.trans m.label).trans (e.symm.trans (b G).symm))
  apply transfer f
  apply (barExact G n).mpr
  intro x hx
  obtain ⟨chain,desc,_⟩ := filteredTheorem G ℚ ℚ ℕ L hd hu (n+2)
  obtain ⟨j,y,hy,hcy⟩ := desc x
  let k : L j ≃* (stage j).range :=
    { toFun := fun a => ⟨e a.val,a.property⟩
      invFun := fun a => ⟨e.symm a.val, by
        change e (e.symm a.val) ∈ (stage j).range
        rw [e.apply_symm_apply]; exact a.property⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun a => Subtype.ext (e.apply_symm_apply _)
      map_mul' := fun a b => Subtype.ext (map_mul e _ _) }
  have H := vanCy (L j) (k.trans (MonoidHom.ofInjective (stages.1 j)).symm) n
  obtain ⟨z,hz⟩ := (barExact (L j) n).mp H y (hcy hx)
  exact ⟨_,(chain j z).trans (by rw [hz,hy])⟩

open P202.CupProduct P202.HurewiczOne

variable {X : TopCat.{u}}

def rationalize {n : ℕ} (f : Chains ℤ X n →ₗ[ℤ] ℚ) : Cochain ℚ X n :=
  Finsupp.linearCombination ℚ (fun s => f (Finsupp.single s 1))

lemma coext {n : ℕ} {a b : Cochain ℚ X n}
    (h : ∀ s, a (Finsupp.single s 1) = b (Finsupp.single s 1)) : a = b := by
  apply Finsupp.lhom_ext
  intro s t
  rw [show Finsupp.single s t = t • Finsupp.single s (1 : ℚ) by simp,
    map_smul,map_smul,h]

lemma ratSingle {n : ℕ} (f : Chains ℤ X n →ₗ[ℤ] ℚ) (s : Simplex X n) :
    rationalize f (Finsupp.single s 1) = f (Finsupp.single s 1) := by
  simp [rationalize]

lemma ratDelta {n : ℕ} (f : Chains ℤ X n →ₗ[ℤ] ℚ) :
    delta ℚ X n (rationalize f) = rationalize (f.comp (boundary ℤ ℤ X n)) := by
  apply coext
  intro s
  rw [ratSingle,LinearMap.comp_apply]
  change rationalize f (boundary ℚ ℚ X n _) = _
  rw [P202.SingularChains.boundary_single]
  refine Eq.trans ?_ (congrArg f (P202.SingularChains.boundary_single ℤ ℤ X n s 1)).symm
  simp only [map_sum,map_zsmul,ratSingle]

lemma edgeFunctional (a : Cochain ℚ X 1) (ha : delta ℚ X 1 a = 0) :
    ∃ f : EdgeQuotient X →ₗ[ℤ] ℚ, a = rationalize (f.comp (edgeProjection X)) := by
  let g : Chains ℤ X 1 →ₗ[ℤ] ℚ :=
    Finsupp.linearCombination ℤ (fun s => a (Finsupp.single s 1))
  have hg : rationalize g = a := by
    apply coext
    intro s
    simp [ratSingle,g]
  have h : g.comp (boundary ℤ ℤ X 1) = 0 := by
    have eq := ratDelta g
    rw [hg,ha] at eq
    apply Finsupp.lhom_ext
    intro s t
    have ez := LinearMap.congr_fun eq (Finsupp.single s 1)
    rw [ratSingle,LinearMap.zero_apply] at ez
    rw [show Finsupp.single s t = t • Finsupp.single s (1 : ℤ) by simp,
      map_zsmul,← ez,smul_zero,LinearMap.zero_apply]
  have le : LinearMap.range (boundary ℤ ℤ X 1) ≤ LinearMap.ker g := by
    rintro _ ⟨y,rfl⟩
    exact LinearMap.congr_fun h y
  exact ⟨Submodule.liftQ _ g le,hg.symm⟩

lemma degreeOne [PathConnectedSpace X] (x : X) (e : Pi1 X x ≃* Q) :
    ∃ c : (ordinaryCochains ℚ ℚ X).cycles (1 : ℤ),
      Function.Bijective (fun t : ℚ => t • classMap ℚ X 1 c) ∧
      ∀ a : Path x x, cocycleValue ℚ X 1 c (Finsupp.single (pathSimplex a) 1) =
        (e (loopClass a)).toAdd := by
  let l : ∀ y : X, Path x y := fun y => PathConnectedSpace.somePath x y
  let E : AbelianPi1 X x ≃+ ℚ := MulEquiv.toAdditiveLeft
    (e.abelianizationCongr.trans Abelianization.equivOfComm.symm)
  let g := E.toAddMonoidHom.toIntLinearMap.comp (connectorChain l)
  have hg : delta ℚ X 1 (rationalize g) = 0 := by
    rw [ratDelta]
    apply coext
    intro s
    rw [ratSingle,show g.comp (boundary ℤ ℤ X 1) = 0 by
      unfold g
      rw [LinearMap.comp_assoc,connectorChain_boundary,LinearMap.comp_zero]]
    rfl
  let c := cycleOfCochain ℚ X 1 (rationalize g) hg
  have hc : cocycleValue ℚ X 1 c = rationalize g := cocycleValue_cycleOfCochain ..
  have eval (a : Path x x) :
      cocycleValue ℚ X 1 c (Finsupp.single (pathSimplex a) 1) = (e (loopClass a)).toAdd := by
    rw [hc,ratSingle]
    change E (connectorChain l (pathChain a)) = _
    rw [connectorChain_pathChain,connectorClass_loop]
    rfl
  refine ⟨c,⟨?_,?_⟩,eval⟩
  · have hn : classMap ℚ X 1 c ≠ 0 := by
      intro h
      obtain ⟨b,hb⟩ := (homologyπ_eq_zero_iff_positive ℚ X 0 c).mp h
      obtain ⟨a,ha⟩ := loopClass_surjective (e.symm (Multiplicative.ofAdd 1))
      have H := eval a
      rw [ha,e.apply_symm_apply,← hb] at H
      change b (boundary ℚ ℚ X 0 (Finsupp.single (pathSimplex a) 1)) = (1 : ℚ) at H
      rw [P202.SingularChains.boundary_single] at H
      simp [Fin.sum_univ_two] at H
    exact smul_left_injective ℚ hn
  · intro v
    obtain ⟨d,rfl⟩ := classMap_surjective ℚ X 1 v
    obtain ⟨f,hf⟩ := edgeFunctional _ (cocycleValue_delta ℚ X 1 d)
    let A : AbelianPi1 X x →+ ℚ :=
      f.toAddMonoidHom.comp ((homologyToEdge X).toAddMonoidHom.comp (abelianizedHurewicz x))
    let B := A.comp E.symm.toAddMonoidHom
    let t := B 1
    have hA (z : AbelianPi1 X x) : A z = t • E z := by
      have h := map_rat_smul B (E z) (1 : ℚ)
      rw [smul_eq_mul,mul_one,smul_eq_mul,mul_comm] at h
      exact (congrArg A (E.symm_apply_apply z)).symm.trans h
    refine ⟨t, Eq.symm (sub_eq_zero.mp ?_)⟩
    dsimp only
    rw [← map_smul,← map_sub]
    apply (homologyπ_eq_zero_iff_positive ℚ X 0 _).mpr
    refine ⟨rationalize (f.comp (vertexConnectorChain l)),?_⟩
    change _ = cocycleValueLinear ℚ X 1 (d - t • c)
    rw [map_sub,map_smul,ratDelta]
    change _ = cocycleValue ℚ X 1 d - t • cocycleValue ℚ X 1 c
    rw [hf,hc]
    apply coext
    intro s
    rw [LinearMap.sub_apply,LinearMap.smul_apply,ratSingle,ratSingle,ratSingle]
    let z := Finsupp.single s (1 : ℤ)
    have H := hA (connectorChain l z)
    change f (homologyToEdge X (abelianizedHurewicz x (connectorChain l z))) = _ at H
    rw [connector_chain_identity,map_sub] at H
    change f (vertexConnectorChain l (boundary ℤ ℤ X 0 z)) = f (edgeProjection X z) - t • E (connectorChain l z)
    rw [← H,sub_sub_cancel]

lemma degreeZero [PathConnectedSpace X] (x : X) (r : CohomologyRing ℚ X) :
    letI := r.gradedRing
    Function.Bijective (fun t : ℚ => t • (GradedMonoid.GOne.one : H ℚ X 0)) := by
  let := r.gradedRing
  obtain ⟨a,ha,he⟩ := r.unit_represents
  rw [he]
  have h (s : Simplex X 0) : cocycleValue ℚ X 0 a (Finsupp.single s 1) = 1 := by
    rw [ha,oneCochain,P202.SingularChains.augmentationLinear_single]
  constructor
  · apply smul_left_injective ℚ
    intro hz
    have e := (homologyπ_eq_zero_iff_zero ℚ X a).mp hz
    have H := h (pointSimplex x)
    rw [e,cocycleValue_zero,LinearMap.zero_apply] at H
    exact zero_ne_one H
  · intro v
    obtain ⟨b,rfl⟩ := classMap_surjective ℚ X 0 v
    let t := cocycleValue ℚ X 0 b (Finsupp.single (pointSimplex x) 1)
    refine ⟨t,?_⟩
    change t • classMap ℚ X 0 a = classMap ℚ X 0 b
    rw [← map_smul]
    apply congrArg (classMap ℚ X 0)
    apply cocycleValue_injective ℚ X 0
    change cocycleValueLinear ℚ X 0 (t • a) = _
    rw [map_smul]
    apply coext
    intro s
    rw [LinearMap.smul_apply]
    change t • cocycleValue ℚ X 0 a _ = _
    rw [h,smul_eq_mul,mul_one]
    let y := simplexEquiv X 0 s (.single 0)
    have ey : pointSimplex y = s := by
      apply (simplexEquiv X 0).injective
      rw [simplexEquiv_point]
      ext w
      exact congrArg (simplexEquiv X 0 s) (Subsingleton.elim _ _)
    let p := PathConnectedSpace.somePath x y
    have H := LinearMap.congr_fun (cocycleValue_delta ℚ X 0 b)
      (Finsupp.single (pathSimplex p) 1)
    change cocycleValue ℚ X 0 b (boundary ℚ ℚ X 0 _) = 0 at H
    rw [P202.SingularChains.boundary_single] at H
    simpa [Fin.sum_univ_two,ey,sub_eq_add_neg,t] using (eq_of_sub_eq_zero
      (show cocycleValue ℚ X 0 b (Finsupp.single (pointSimplex y) 1) - t = 0 by
        simpa [Fin.sum_univ_two,sub_eq_add_neg,t] using H)).symm

theorem exterior : exteriorSpec.{u} := by
  intro X _ _ m
  let := m.connected
  let := cw_pathConnectedSpace (X := X)
  let Y := TopCat.of X
  obtain ⟨R⟩ := P202.CupProduct.cohomologyRing.{0,u} ℚ
  obtain ⟨c,hc,he⟩ := degreeOne (X := Y) m.point
    ((HPi.Spec.oneEquiv m.point).symm.trans m.label)
  have hv (n : ℕ) : Subsingleton (H ℚ Y (n+2)) := by
    let := modelVan X m n
    constructor
    intro a b
    apply (dual Y (n+2)).1
    apply LinearMap.ext
    intro z
    rw [Subsingleton.elim z 0,map_zero,map_zero]
  exact ⟨R.ring Y, classMap ℚ Y 1 c,degreeZero m.point (R.ring Y),hc,hv,
    (hv 0).elim _ _,c,rfl,he⟩

end JointTopology.Homotopy.Bar.Rational
