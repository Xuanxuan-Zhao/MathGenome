import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HDivisibleBar
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Products
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCells
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_2
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open CategoryTheory CategoryTheory.Limits P202.Cellular P202Specs.Topology
open P202Specs.SingularChains P202Specs.TopologicalKunneth P202Specs.AlexanderWhitney
open scoped TensorProduct
namespace JointTopology.Homotopy.HDivisibleBar
open HCG HCGMaps
universe u v
open P202.Topology P202Specs.SingularDegreeZero
section
variable (k : Type) [Field k] {X Y Z : TopCat.{u}}

lemma hmcomp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (z : H k X n) :
    hMap k (f ≫ g) n z = hMap k g n (hMap k f n z) :=
  congrArg (fun a => a.hom z) ((homologyFunctor k k (n : ℤ)).map_comp f g)

@[simp] lemma hmid (n : ℕ) (z : H k X n) : hMap k (𝟙 X) n z = z :=
  congrArg (fun a => a.hom z) ((homologyFunctor k k (n : ℤ)).map_id X)

def fixed (x : X) : X ⟶ X := TopCat.ofHom (ContinuousMap.const X x)

lemma fixed_pos (x : X) (n : ℕ) (hn : 0 < n) (z : H k X n) :
    hMap k (fixed x) n z = 0 := by
  let a : X ⟶ point.{u} := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let b : point.{u} ⟶ X := TopCat.ofHom (ContinuousMap.const _ x)
  have : Subsingleton (H k point.{u} n) := ModuleCat.isZero_iff_subsingleton.mp
    (P202.SingularDegreeZero.totallyDisconnectedHomology k k point n (by omega))
  rw [show fixed x = a ≫ b from rfl, hmcomp, Subsingleton.elim (hMap k a n z) 0, map_zero]

lemma fixed_zero [PathConnectedSpace X] (x : X) (z : H k X 0) :
    hMap k (fixed x) 0 z = z := by
  let a : X ⟶ point.{u} := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let b : point.{u} ⟶ X := TopCat.ofHom (ContinuousMap.const _ x)
  have l : Function.LeftInverse (hMap k a 0) (hMap k b 0) := fun w => by
    rw [← hmcomp, show b ≫ a = 𝟙 _ from rfl, hmid]
  let : Unique (ZerothHomotopy X) := uniqueOfSubsingleton (ZerothHomotopy.mk x)
  let e : H k X 0 ≃ₗ[k] k := (P202.SingularDegreeZero.degreeZero k k X).some.trans
    (Finsupp.uniqueLinearEquiv k k (ZerothHomotopy.mk x))
  let d : H k point.{u} 0 ≃ₗ[k] k := (P202.SingularDegreeZero.pointOrdinaryZero k k).some
  have := Module.Finite.of_injective e.toLinearMap e.injective
  have := Module.Finite.of_injective d.toLinearMap d.injective
  obtain ⟨w,rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (d.finrank_eq.trans e.finrank_eq.symm)).mp l.injective z
  rw [show fixed x = a ≫ b from rfl, hmcomp, l w]

/-- In the first possible positive degree only the two axes contribute to Künneth. -/
lemma axes [PathConnectedSpace X] (x : X) (n : ℕ) (hn : 0 < n)
    (ih : ∀ j, j < n → 0 < j → Subsingleton (H k X j))
    (z : H k (productSpace X X) n) :
    hMap k (productMap (𝟙 X) (fixed x)) n z +
      hMap k (productMap (fixed x) (𝟙 X)) n z = z := by
  obtain ⟨P,T,⟨s⟩,_⟩ := Products.kunneth.{0,u} k
  obtain ⟨y,rfl⟩ := (Products.fieldHomology k P T s X X n).2.surjective z
  have nat (f g : X ⟶ X) : hMap k (productMap f g) n (s.α X X n y) =
      s.α X X n (tensorSumMap k f g n y) := LinearMap.congr_fun (s.naturality_α f g n) y
  rw [nat, nat, ← map_add]
  congr 1
  suffices tensorSumMap k (𝟙 X) (fixed x) n + tensorSumMap k (fixed x) (𝟙 X) n =
      LinearMap.id from LinearMap.congr_fun this y
  apply DirectSum.linearMap_ext
  intro i
  apply TensorProduct.ext'
  intro a b
  simp only [LinearMap.comp_apply, LinearMap.add_apply, tensorSumMap, DirectSum.lmap_lof,
    TensorProduct.map_tmul, hmid, LinearMap.id_apply]
  rcases i with ⟨⟨i,j⟩,h⟩
  change i + j = n at h
  cases i with
  | zero => simp [fixed_zero, fixed_pos k x j (by omega)]
  | succ i =>
    cases j with
    | zero => simp [fixed_zero, fixed_pos k x (i+1) (by omega)]
    | succ j =>
      have := ih (i+1) (by omega) (by omega)
      simp [Subsingleton.elim a 0]
end

section
variable {X : Type u} [TopologicalSpace X]
abbrev Square (X : Type u) [TopologicalSpace X] := K (Bool → X)
def center (x : X) : Square X := forgetK.symm (fun _ => x)
def readPair (X : Type u) [TopologicalSpace X] :
    TopCat.of (Square X) ⟶ productSpace (TopCat.of X) (TopCat.of X) :=
  TopCat.ofHom ⟨fun z => (forgetK z false, forgetK z true),
    ((continuous_apply false).comp forgetContinuous).prodMk
      ((continuous_apply true).comp forgetContinuous)⟩

/-- Passing from the CW square to the ordinary product preserves the singular set. -/
lemma read_iso (X : Type u) [TopologicalSpace X] :
    IsIso (TopCat.toSSet.map (readPair X)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  apply (CategoryTheory.isIso_iff_bijective _).mpr
  let A := Convexity.StdSimplex ℝ (Fin (m.unop.len + 1))
  let f : C(A, Square X) → C(A, X × X) := fun g => (readPair X).hom.comp g
  have hf : Function.Bijective f := by
    constructor
    · intro g h e
      apply ContinuousMap.ext; intro t
      apply forgetK.injective
      funext i
      cases i
      · exact congrArg Prod.fst (DFunLike.congr_fun e t)
      · exact congrArg Prod.snd (DFunLike.congr_fun e t)
    · intro g
      let a : A → Bool → X := fun t b => cond b (g t).2 (g t).1
      have ha : Continuous a := continuous_pi fun b => by
        cases b
        · exact g.continuous.fst
        · exact g.continuous.snd
      have : T2Space A := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m.unop.len + 1))).t2Space
      have : CompactSpace A := Convexity.StdSimplex.compactSpace _ _
      have : UCompactlyGeneratedSpace.{u} A := raiseProbes.{0,u} A
      exact ⟨⟨_, liftContinuous ha⟩,rfl⟩
  exact (TopCat.toSSetObjEquiv (TopCat.of (X × X)) m).symm.bijective.comp
    (hf.comp (TopCat.toSSetObjEquiv (TopCat.of (Square X)) m).bijective)

lemma read_inj (k : Type) [Field k] (n : ℕ) :
    Function.Injective (hMap k (readPair X) n) := by
  have := read_iso X
  have : IsIso ((homologyFunctor k k (n : ℤ)).map (readPair X)) := by
    unfold homologyFunctor ordinaryFunctor chainFunctor
    simp only [Functor.comp_map]
    infer_instance
  exact (ConcreteCategory.bijective_of_isIso ((homologyFunctor k k (n : ℤ)).map (readPair X))).1

lemma square_path [PathConnectedSpace X] (x : X) : PathConnectedSpace (Square X) := by
  refine ⟨⟨center x⟩, fun y z => ?_⟩
  let a := PathConnectedSpace.somePath (forgetK y) (forgetK z)
  exact ⟨⟨⟨_, liftContinuous a.continuous⟩, congrArg forgetK.symm a.source,
    congrArg forgetK.symm a.target⟩⟩

lemma square_cw [CWStructure X] {x : X} (hx : x ∈ skeleton X 0) :
    ∃ _ : CWStructure (Square X), center x ∈ skeleton (Square X) 0 := by
  simp only [skeleton,Set.mem_iUnion] at hx
  obtain ⟨n,hn,c,hc⟩ := hx
  have : n = 0 := by omega
  subst n
  obtain ⟨q,hq,_⟩ := HCells.disks
  let Y : Bool → Type u := fun _ => X
  obtain ⟨W,a,_,ha,_⟩ := HCells.product Y q hq
    (fun n b => (HCells.ordering _ n b.property).some)
  let := W
  let b : HCells.Layer Y 0 := ⟨fun _ => ⟨0,c⟩, by simp [HCells.dim]⟩
  refine ⟨W,?_⟩
  simp only [skeleton, Set.mem_iUnion]
  exact ⟨0,le_rfl,a 0 b,(ha 0 b _).mpr (fun _ => hc)⟩
end

section
variable {X : Type u} [TopologicalSpace X] {x : X}
def proj (x : X) (b : Bool) : PointedMap (Square X) X (center x) x :=
  ⟨⟨fun z => forgetK z b, (continuous_apply b).comp forgetContinuous⟩,rfl⟩

def joinMaps [CompactlyGeneratedSpace X] (f g : PointedMap X X x x) :
    PointedMap X (Square X) x (center x) := by
  let a : X → Bool → X := fun t b => cond b (g.map t) (f.map t)
  have ha : Continuous a := continuous_pi fun b => by
    cases b
    · exact f.map.continuous
    · exact g.map.continuous
  refine ⟨⟨_, liftContinuous ha⟩, congrArg forgetK.symm ?_⟩
  funext b
  cases b
  · exact f.point
  · exact g.point

def base (x : X) : PointedMap X X x x := ⟨ContinuousMap.const X x,rfl⟩

lemma base_induced (a : Pi1 X x) : (base x).induced a = 1 := by
  obtain ⟨b,rfl⟩ := loopClass_surjective a
  rw [inducedFormula]
  rfl

def arrow {Y : Type u} [TopologicalSpace Y] {y : Y} (f : PointedMap X Y x y) :
    TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom f.map

variable (k : Type) [Field k]
lemma diagonal [PathConnectedSpace X] [CompactlyGeneratedSpace X]
    (n : ℕ) (hn : 0 < n)
    (ih : ∀ j, j < n → 0 < j → Subsingleton (H k (TopCat.of X) j))
    (z : H k (TopCat.of X) n)
    (m : PointedMap (Square X) X (center x) x) :
    hMap k (arrow (m.comp (joinMaps (.id x) (base x)))) n z +
      hMap k (arrow (m.comp (joinMaps (base x) (.id x)))) n z =
      hMap k (arrow (m.comp (joinMaps (.id x) (.id x)))) n z := by
  let a := arrow (joinMaps (.id x) (base x))
  let b := arrow (joinMaps (base x) (.id x))
  let d := arrow (joinMaps (.id x) (.id x))
  have eq : hMap k a n z + hMap k b n z = hMap k d n z := by
    apply read_inj k n
    rw [map_add, ← hmcomp, ← hmcomp, ← hmcomp]
    let c := fixed (X := TopCat.of X) x
    rw [show a ≫ readPair X = (d ≫ readPair X) ≫ productMap (𝟙 _) c from rfl,
        show b ≫ readPair X = (d ≫ readPair X) ≫ productMap c (𝟙 _) from rfl,
        hmcomp k (d ≫ readPair X), hmcomp k (d ≫ readPair X)]
    exact axes k (X := TopCat.of X) x n hn ih _
  change hMap k (a ≫ arrow m) n z + hMap k (b ≫ arrow m) n z =
    hMap k (d ≫ arrow m) n z
  rw [hmcomp, hmcomp, hmcomp, ← map_add, eq]

variable [CWStructure X] [ConnectedSpace X]
lemma same (hx : x ∈ skeleton X 0) (van : ∀ j : ℕ, Subsingleton (HigherPi (j+2) X x))
    (f g : PointedMap X X x x) (he : ∀ a, f.induced a = g.induced a) (n : ℕ) :
    hMap k (arrow f) n = hMap k (arrow g) n := by
  obtain ⟨h⟩ := C3_2.basedUnique hx van f g (MonoidHom.ext he)
  have t : TopCat.Homotopy (arrow f) (arrow g) := h.toHomotopy
  exact congrArg ModuleCat.Hom.hom ((P202.PrismHomotopy.ordinaryPrism k k t).homologyMap_eq
    (n : ℤ)).symm

variable {D : Type v} [AddCommGroup D]
/-- Realize the sum of two induced homomorphisms via the CW square and diagonal. -/
lemma addMaps (hx : x ∈ skeleton X 0) (van : ∀ j : ℕ, Subsingleton (HigherPi (j+2) X x))
    (e : Pi1 X x ≃* Multiplicative D) (n : ℕ) (hn : 0 < n)
    (ih : ∀ j, j < n → 0 < j → Subsingleton (H k (TopCat.of X) j))
    (z : H k (TopCat.of X) n) (f g : PointedMap X X x x) :
    ∃ h : PointedMap X X x x, (∀ a, e (h.induced a) = e (f.induced a) * e (g.induced a)) ∧
      hMap k (arrow h) n z = hMap k (arrow f) n z + hMap k (arrow g) n z := by
  have := cw_pathConnectedSpace (X := X)
  have := C1_6.cwGenerated X
  have := square_path x
  obtain ⟨W,hw⟩ := square_cw hx
  let l := e.toMonoidHom.comp (f.induced.comp (proj x false).induced)
  let r := e.toMonoidHom.comp (g.induced.comp (proj x true).induced)
  obtain ⟨m,hm⟩ := C3_2.realize hw van (e.symm.toMonoidHom.comp (l*r))
  have eval (a b : PointedMap X X x x) (t : Pi1 X x) :
      e ((m.comp (joinMaps a b)).induced t) =
        e (f.induced (a.induced t)) * e (g.induced (b.induced t)) := by
    rw [induced_comp, hm]
    exact e.apply_symm_apply ((l*r) ((joinMaps a b).induced t)) |>.trans (by
      change e (f.induced ((proj x false).induced ((joinMaps a b).induced t))) *
        e (g.induced ((proj x true).induced ((joinMaps a b).induced t))) = _
      rw [← MonoidHom.comp_apply (proj x false).induced, ← induced_comp,
        ← MonoidHom.comp_apply (proj x true).induced, ← induced_comp]
      rfl)
  refine ⟨m.comp (joinMaps (.id x) (.id x)), fun t => by simpa using eval (.id x) (.id x) t, ?_⟩
  rw [← diagonal k n hn ih z m,
    same k hx van (m.comp (joinMaps (.id x) (base x))) f (fun a => e.injective (by rw [eval]; simp [base_induced])) n,
    same k hx van (m.comp (joinMaps (base x) (.id x))) g (fun a => e.injective (by rw [eval]; simp [base_induced])) n]
end

/-- An inverse to multiplication by p gives a p-th root of the identity
in the based homotopy classes. In the first possible positive degree,
the Künneth calculation makes the action of this sum additive. -/
lemma positive (p : Nat.Primes) {D : Type v} [AddCommGroup D]
    (hp : Function.Bijective (fun d : D => p.val • d))
    {X : Type u} [TopologicalSpace X] [CWStructure X]
    (M : HEM.Spec.Model (Multiplicative D) 0 X) (n : ℕ) (hn : 0 < n) :
    Subsingleton (H (ZMod p.val) (TopCat.of X) n) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have := M.connected
  let x := M.point
  let e : Pi1 X x ≃* Multiplicative D := (higherPiOneEquiv x).symm.trans M.label
  have van (j : ℕ) : Subsingleton (HigherPi (j+2) X x) := M.vanishes (j+1) (by omega)
  let P : Multiplicative D →* Multiplicative D := powMonoidHom p.val
  have bij : Function.Bijective P := by
    change Function.Bijective (fun a : Multiplicative D => a ^ p.val)
    exact hp
  let root := (MulEquiv.ofBijective P bij).symm
  obtain ⟨g,hg⟩ := C3_2.realize M.vertex van
    (e.symm.toMonoidHom.comp (root.toMonoidHom.comp e.toMonoidHom))
  have gr (a : Pi1 X x) : e (g.induced a) ^ p.val = e a := by
    rw [hg]
    change e (e.symm (root (e a))) ^ p.val = _
    rw [e.apply_symm_apply]
    exact (MulEquiv.ofBijective P bij).apply_symm_apply (e a)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    suffices ∀ z : H (ZMod p.val) (TopCat.of X) n, z = 0 from
      ⟨fun a b => (this a).trans (this b).symm⟩
    intro z
    have powers (m : ℕ) : ∃ f : PointedMap X X x x,
        (∀ a, e (f.induced a) = e (g.induced a) ^ m) ∧
        hMap (ZMod p.val) (arrow f) n z = m • hMap (ZMod p.val) (arrow g) n z := by
      induction m with
      | zero =>
        refine ⟨base x, fun a => by simp [base_induced], ?_⟩
        rw [zero_smul]
        exact fixed_pos _ (X := TopCat.of X) x n hn z
      | succ m h =>
        obtain ⟨f,hf,hz⟩ := h
        obtain ⟨l,hl,ht⟩ := addMaps (ZMod p.val) M.vertex van e n hn ih z f g
        exact ⟨l, fun a => by rw [hl,hf,pow_succ], by rw [ht,hz,succ_nsmul]⟩
    obtain ⟨f,hf,hz⟩ := powers p.val
    have he : ∀ a, f.induced a = (PointedMap.id x).induced a := fun a =>
      e.injective (by rw [hf,gr,P202.Topology.induced_id]; rfl)
    rw [same _ M.vertex van _ _ he n, show arrow (PointedMap.id x) = 𝟙 _ from rfl,
      hmid, ← Nat.cast_smul_eq_nsmul (ZMod p.val), ZMod.natCast_self, zero_smul] at hz
    exact hz

lemma reduced_zero (k : Type) [Field k] (X : TopCat.{u}) [PathConnectedSpace X] (x : X) :
    IsZero (reducedHomology k k X 0) := by
  obtain ⟨e⟩ := P202.SingularDegreeZero.reducedDegreeZero k k X
  have inj : Function.Injective (componentSum k k X) := by
    let i := ZerothHomotopy.mk x
    have h (a : ComponentSums k X) : componentSum k k X a = a i := by
      have ha : a = Finsupp.single i (a i) := by
        ext j
        rw [Subsingleton.elim j i, Finsupp.single_eq_same]
      conv => lhs; rw [ha]
      simp [componentSum,sumCoefficients]
    intro a b hab
    ext j
    rw [Subsingleton.elim j i, ← h, ← h,hab]
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact ⟨fun a b => e.injective (Subtype.ext (inj ((LinearMap.mem_ker.mp (e a).property).trans
    (LinearMap.mem_ker.mp (e b).property).symm)))⟩

theorem acyclic : acyclicSpec.{u,v} := by
  intro p D _ hp X _ _ M n
  have := M.connected
  have := cw_pathConnectedSpace (X := X)
  have : Fact p.val.Prime := ⟨p.property⟩
  by_cases h : n < -1
  · exact (P202.SingularChains.reduced_below_minus_one _ _ _ n h).2
  by_cases hm : n = -1
  · subst n
    exact P202.SingularDegreeZero.nonemptyReducedMinusOne _ _ _
  by_cases hz : n = 0
  · subst n
    exact reduced_zero (ZMod p.val) (TopCat.of X) M.point
  obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
  have hm' : 0 < m := by omega
  apply (P202.SingularDegreeZero.reducedPositiveIso (ZMod p.val) (ZMod p.val)
    (TopCat.of X) m hm').isZero_iff.mpr
  exact ModuleCat.isZero_iff_subsingleton.mpr (positive p hp M m hm')

end JointTopology.Homotopy.HDivisibleBar
