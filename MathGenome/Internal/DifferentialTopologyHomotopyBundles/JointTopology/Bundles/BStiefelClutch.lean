import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BStiefelClutch
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerOb
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Convex.Contractible

noncomputable section
namespace JointTopology.Bundles.Stages.Connecting
open JointTopology.Homotopy C1_8.Spec C1_2.Spec HRel.Spec HMarkedDisk.Spec
open P202Specs.Topology P202.Cellular EulerOb P202.Topology
open scoped unitInterval
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
attribute [-instance] AddCommGroup.toIntModule
variable {n i N j : ℕ}

private lemma pair_ext {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (a b : HigherPi (n+1) (X × Y) (x,y))
    (h : higherInduced n (⟨⟨Prod.fst,continuous_fst⟩,rfl⟩ : PointedMap _ _ (x,y) x) a =
         higherInduced n (⟨⟨Prod.fst,continuous_fst⟩,rfl⟩ : PointedMap _ _ (x,y) x) b)
    (k : higherInduced n (⟨⟨Prod.snd,continuous_snd⟩,rfl⟩ : PointedMap _ _ (x,y) y) a =
         higherInduced n (⟨⟨Prod.snd,continuous_snd⟩,rfl⟩ : PointedMap _ _ (x,y) y) b) :
    a = b := by
  obtain ⟨u,rfl⟩ := cubeClass_surjective a
  obtain ⟨v,rfl⟩ := cubeClass_surjective b
  rw [higherInducedFormula,higherInducedFormula] at h k
  obtain ⟨H⟩ := (higherClassEquality _ _ _ _ _).mp h
  obtain ⟨K⟩ := (higherClassEquality _ _ _ _ _).mp k
  exact (higherClassEquality _ _ _ _ _).mpr ⟨{
    toFun := fun z => (H z,K z)
    continuous_toFun := H.continuous.prodMk K.continuous
    map_zero_left := fun z => Prod.ext (H.apply_zero z) (K.apply_zero z)
    map_one_left := fun z => Prod.ext (H.apply_one z) (K.apply_one z)
    prop' := fun t z hz => Prod.ext (H.prop t z hz) (K.prop t z hz) }⟩

/-- Read degree on a single domain cube for all image basepoints.
In dimension one, translate the output loop to the identity before winding. -/
private lemma readDegree (n : ℕ) :
    ∃ (p : S (n+2)) (q : CubeMap (n+1) p), ∀ y : S (n+2),
    ∃ L : HigherPi (n+1) _ y →* Multiplicative ℤ, ∀ f : PointedMap _ _ p y,
      Degree f.map (L (cubeClass (cubeMap f q))).toAdd := by
  cases n with
  | succ m =>
    obtain ⟨p,_⟩ := HSphereConn.sphere (m+2) (by omega)
    obtain ⟨q,hq⟩ := (EulerOb.higher m p).1
    refine ⟨p,q,fun y => ?_⟩
    obtain ⟨L,hL⟩ := (EulerOb.higher m p).2 q hq y
    exact ⟨{ toFun := fun a => Multiplicative.ofAdd (L (Additive.ofMul a))
             map_one' := congrArg Multiplicative.ofAdd (map_zero L)
             map_mul' := fun a b => congrArg Multiplicative.ofAdd
               (map_add L (Additive.ofMul a) (Additive.ofMul b)) },hL⟩
  | zero =>
    obtain ⟨e,w,_,_,hw⟩ := EulerOb.circle
    let p := Loop.positive 0
    let q : CubeMap 1 p := (genLoopEquivOfUnique (Fin 1)).symm (Loop.around (ContinuousMap.id _))
    refine ⟨p,q,fun y => ?_⟩
    let r : PointedMap _ Circle y 1 :=
      ⟨⟨fun z => e z / e y, by fun_prop⟩,div_self' _⟩
    refine ⟨w.toMonoidHom.comp ((higherPiOneEquiv (1 : Circle)).toMonoidHom.comp
      (higherInduced 0 r)),fun f => ?_⟩
    have eq : genLoopEquivOfUnique (Fin 1) (cubeMap r (cubeMap f q)) =
        BCircle.Spec.normalize (Loop.around ((asContinuous e).comp f.map)) := by
      rw [cubeMap_one_loop,cubeMap_one_loop]
      unfold q
      rw [Equiv.apply_symm_apply]
      apply Path.ext
      funext t
      change e (f.map (Loop.positive t)) / e y = e (f.map (Loop.positive t)) / e (f.map p)
      rw [f.point]
    change Degree f.map (w (loopClass (genLoopEquivOfUnique (Fin 1)
      (cubeMap r (cubeMap f q))))).toAdd
    rw [eq]
    exact hw f.map

private lemma degree_hom {f g : C(S i,S i)} {d : ℤ} (h : f.Homotopic g)
    (hd : Degree g d) : Degree f d := by
  intro z
  rw [(P202.PrismHomotopy.homology ℤ ℤ (f := TopCat.ofHom f)
    (g := TopCat.ofHom g) h.some _).2]
  exact hd z

private lemma actionDegree (M : C(S (n+2) × S (n+2), S (n+2)))
    (b : C(S (n+2),S (n+2))) {d : ℤ} (hd : Degree b d)
    (o y : S (n+2)) (ho : ∀ v, M (o,v) = v) (hb : ∀ z, M (z,b z) = y)
    (a : C(S (n+2),S (n+2))) (ha : a.Nullhomotopic) :
    Degree (M.comp ((ContinuousMap.id _).prodMk a)) (-d) := by
  obtain ⟨p,q,H⟩ := readDegree n
  obtain ⟨L,hL⟩ := H y
  obtain ⟨_,_,hne,hpc,_⟩ := HSphereConn.sphere (n+1) (by omega)
  let : PathConnectedSpace (S (n+2)) := hpc (by omega)
  let I₀ := ContinuousMap.id (S (n+2))
  let c (z : S (n+2)) := ContinuousMap.const (S (n+2)) z
  let r := (p,b p)
  let U : PointedMap _ _ p r := ⟨I₀.prodMk (c (b p)),rfl⟩
  let V₀ : PointedMap _ _ p r := ⟨(c p).prodMk b,rfl⟩
  let W : PointedMap _ _ p r := ⟨I₀.prodMk b,rfl⟩
  let T : PointedMap _ _ r y := ⟨M,hb p⟩
  -- Split the graph of b in the product before applying the action.
  -- This argument works even for fundamental groups.
  have split : cubeClass (cubeMap W q) =
      cubeClass (cubeMap U q) * cubeClass (cubeMap V₀ q) := by
    apply pair_ext
    · rw [map_mul]
      change cubeClass q = cubeClass q * (1 : HigherPi (n+1) _ p)
      rw [mul_one]
    · rw [map_mul]
      change cubeClass (cubeMap (⟨b,rfl⟩ : PointedMap _ _ p (b p)) q) =
        1 * cubeClass (cubeMap (⟨b,rfl⟩ : PointedMap _ _ p (b p)) q)
      rw [one_mul]
  have zero : higherInduced n T (cubeClass (cubeMap W q)) = 1 := by
    have he : cubeMap T (cubeMap W q) = GenLoop.const :=
      Subtype.ext (ContinuousMap.ext fun t => hb (q.val t))
    rw [higherInducedFormula,he,(higherGroupConvention n _ y).2.1]
  have eq := congrArg L zero
  rw [split,map_mul,map_mul,map_one] at eq
  -- Move the first argument of the second factor to the corner,
  -- where the action is the identity. Free homotopy suffices for degree.
  have hv : Degree (T.comp V₀).map d := by
    have hp : (c p).Homotopic (c o) :=
      ContinuousMap.homotopic_const_iff.mpr (PathConnectedSpace.joined _ _)
    apply degree_hom ((ContinuousMap.Homotopic.refl M).comp (hp.prodMk (.refl b)))
    rw [show M.comp ((c o).prodMk b) = b from ContinuousMap.ext fun z => ho (b z)]
    exact hd
  have ev : (L (higherInduced n T (cubeClass (cubeMap V₀ q)))).toAdd = d :=
    Degree.unique (by omega) (hL (T.comp V₀)) hv
  obtain ⟨s,hs⟩ := ha
  have he : a.Homotopic (c (b p)) :=
    hs.trans (ContinuousMap.homotopic_const_iff.mpr (PathConnectedSpace.joined _ _))
  apply degree_hom ((ContinuousMap.Homotopic.refl M).comp ((ContinuousMap.Homotopic.refl I₀).prodMk he))
  have hu : (L (higherInduced n T (cubeClass (cubeMap U q)))).toAdd = -d := by
    rw [eq_inv_of_mul_eq_one_left eq,← ev]
    rfl
  rw [← hu]
  exact hL (T.comp U)

private lemma rayTrans {u v w : Ambient ℝ N} (h : Ray u v) (k : Ray v w) : Ray u w := by
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := k
  exact ⟨t*s,mul_pos ht hs,mul_smul _ _ _⟩

private lemma unitNorm (x : S i) : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property

private lemma sphereNe (x : S i) : x.val ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [unitNorm]; exact one_ne_zero)

private lemma rayUnique {A : DiskSpec.E i →ₗ[ℝ] Ambient ℝ N} (h : Function.Injective A)
    {v w : S i} {y : Ambient ℝ N} (hv : Ray (A v.val) y) (hw : Ray (A w.val) y) : v = w := by
  obtain ⟨s,hs,rfl⟩ := hv
  obtain ⟨t,ht,eq⟩ := hw
  have e : t • w.val = s • v.val := h (by rw [map_smul,map_smul,eq])
  have a := congrArg norm e
  simp only [norm_smul,Real.norm_of_nonneg ht.le,Real.norm_of_nonneg hs.le,unitNorm,mul_one] at a
  subst t
  exact Subtype.ext (smul_right_injective _ hs.ne' e.symm)

/-- A positive ray has a unique unit representative in an injective frame.
Cross multiplication of norms gives a closed graph with compact target. -/
private lemma coords {X : Type} [TopologicalSpace X]
    (A : X → DiskSpec.E i →ₗ[ℝ] Ambient ℝ N) (w : X → Ambient ℝ N)
    (hA : Continuous (fun z : X × S i => A z.1 z.2.val)) (hw : Continuous w)
    (inj : ∀ z, Function.Injective (A z)) (ne : ∀ z, w z ≠ 0)
    (mem : ∀ z, w z ∈ LinearMap.range (A z)) :
    ∃ f : C(X,S i), ∀ z, Ray (A z (f z).val) (w z) := by
  have ex (z) : ∃ v : S i, Ray (A z v.val) (w z) := by
    obtain ⟨u,hu⟩ := mem z
    have hn : u ≠ 0 := by intro h; apply ne z; rw [← hu,h,map_zero]
    refine ⟨⟨‖u‖⁻¹ • u,mem_sphere_zero_iff_norm.mpr (by simp [norm_smul,hn])⟩,
      ‖u‖,norm_pos_iff.mpr hn,?_⟩
    dsimp
    rw [map_smul,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn),hu]
  choose f hf using ex
  refine ⟨⟨f,?_⟩,hf⟩
  apply continuous_of_isClosed_graph
  have eq : Function.graph f = {z : X × S i |
      ‖w z.1‖ • A z.1 z.2.val = ‖A z.1 z.2.val‖ • w z.1} := by
    ext ⟨z,v⟩
    change f z = v ↔ ‖w z‖ • A z v.val = ‖A z v.val‖ • w z
    constructor
    · rintro rfl
      obtain ⟨t,ht,he⟩ := hf z
      rw [← he,norm_smul,Real.norm_of_nonneg ht.le,mul_smul,smul_comm]
    · intro h
      have hn : A z v.val ≠ 0 := fun h => sphereNe v (inj z (h.trans (map_zero _).symm))
      apply rayUnique (inj z) (hf z)
      refine ⟨‖A z v.val‖⁻¹ * ‖w z‖,mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn))
        (norm_pos_iff.mpr (ne z)),?_⟩
      rw [mul_smul,h,inv_smul_smul₀ (norm_ne_zero_iff.mpr hn)]
  rw [eq]
  exact isClosed_eq ((hw.comp continuous_fst).norm.smul hA)
    (hA.norm.smul (hw.comp continuous_fst))

theorem clutchingComparisonTheorem : clutchingComparisonType := by
  intro N j n x D hD u A b d hA hsp hb hd
  let U := HMarkedDisk.Spec.forget D u
  let w := fun z => (U z).val (Fin.last j)
  have span (z) : Spans (drop (U z)) (A z) := by
    have h := hsp (D.symm z)
    rw [D.apply_symm_apply] at h
    exact h
  have hw : Continuous w :=
    (continuous_apply (Fin.last j)).comp (continuous_subtype_val.comp U.continuous)
  have ne (z) : w z ≠ 0 := norm_ne_zero_iff.mp
    (by rw [show ‖w z‖ = 1 from (U z).property.norm_eq_one _]; exact one_ne_zero)
  have mem (z) : w z ∈ LinearMap.range (A z) :=
    ((span z).2 _).mpr fun i => (U z).property.inner_eq_zero (Fin.castSucc_ne_last i)
  obtain ⟨a,ha⟩ := coords A w
    (hA.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    hw (fun z => (span z).1) ne mem
  let c := D 0
  have hc : U c = x := by
    change u.val (D.symm (D 0)) = x
    rw [D.symm_apply_apply]
    exact u.property.1 _ (Or.inr rfl)
  have sc : Spans (drop x) (A c) := hc ▸ span c
  let o : S (n+2) := ⟨c.val,(hD 0).mpr (Or.inl (Or.inr rfl))⟩
  let R : C(S (n+2),Disk (n+2)) := ⟨boundaryInclusion _,continuous_subtype_val.subtype_mk _⟩
  have sr (z : S (n+2)) : Spans (drop x) (A (R z)) := by
    have hr : D (D.symm (R z)) ∈ HMarkedDisk.Spec.rim (n+1) := by
      rw [D.apply_symm_apply]
      exact z.property
    have he : drop (U (R z)) = drop x := by
      rcases (hD _).mp hr with h|h
      · exact congrArg drop (u.property.1 _ h)
      · exact u.property.2 h
    rw [← he]
    exact span _
  -- Express the moving frame in the fixed corner frame along the rim.
  let W := fun z : S (n+2) × S (n+2) => A (R z.1) z.2.val
  have hW : Continuous W := hA.comp ((R.continuous.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))
  have nW (z) : W z ≠ 0 :=
    fun h => sphereNe z.2 ((sr z.1).1 (h.trans (map_zero _).symm))
  have mW (z) : W z ∈ LinearMap.range (A c) :=
    (sc.2 _).mpr (((sr z.1).2 _).mp ⟨z.2.val,rfl⟩)
  obtain ⟨M,hM⟩ := coords (fun _ => A c) W
    (hA.comp (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)))
    hW (fun _ => sc.1) nW mW
  have ho (v) : M (o,v) = v :=
    rayUnique sc.1 (hM (o,v)) ⟨1,one_pos,one_smul _ _⟩
  have h0 : Ray (A c (a c).val) (x.val (Fin.last j)) := by
    have h := ha c
    unfold w at h
    rwa [hc] at h
  have hmb (z) : M (z,b z) = a c :=
    rayUnique sc.1 (rayTrans (hM _) (hb z)) h0
  let : ContractibleSpace (Disk (n+2)) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin (n+2))) 1).contractibleSpace
      ⟨c.val,c.property⟩
  have hn : (a.comp R).Nullhomotopic :=
    ((id_nullhomotopic (Disk (n+2))).comp_right a).comp_left R
  exact ⟨_,actionDegree M b hd o (a c) ho hmb (a.comp R) hn,
    fun z => rayTrans (hM (z,a (R z))) (ha (R z))⟩

end JointTopology.Bundles.Stages.Connecting
