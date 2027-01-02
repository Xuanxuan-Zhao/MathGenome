import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftHomotopySquare
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftEquivalence
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.ComplexProjectiveRing
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Applications.InvarianceDomain
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_A5
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelDuality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelGenerators
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.PreferredBasis
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.EvenKernel.Local
open P202.Cellular P202Specs.ComplexProjectiveRing P202.ComplexProjectiveRing
open P202Specs.LocalOrientation P202Specs.SpheresDisks P202Specs.RelativeSingularChains
open P202Specs.SingularChains CategoryTheory Set Topology
open P202Specs.RelativeFundamentalClass.EmbeddingLocal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

abbrev center (n : ℕ) : StandardSimplex n := Convexity.StdSimplex.barycenter
variable {n : ℕ}

private theorem sumW (x : StandardSimplex n) : ∑ j, x.weights j = 1 := by
  have h := x.total
  rw [Finsupp.sum_fintype _ _ (by simp)] at h
  exact h

theorem sameWeights {x y : StandardSimplex n}
    (h : ∀ i : Fin n, x.weights i.succ = y.weights i.succ) : x = y := by
  have eq := (sumW x).trans (sumW y).symm
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at eq
  simp_rw [h] at eq
  apply Convexity.StdSimplex.ext
  ext j
  exact Fin.cases (add_right_cancel eq) h j

theorem posInj (n : ℕ) : Function.Injective (positiveSimplexCoordinates n) := by
  intro x y h
  have hc (j : Fin (n+1)) : x.weights j - y.weights j = x.weights 0 - y.weights 0 := by
    refine Fin.cases rfl (fun i => ?_) j
    have e : x.weights i.succ - x.weights 0 = y.weights i.succ - y.weights 0 := congrFun h i
    linarith
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hc j)
  rw [Finset.sum_sub_distrib,sumW,sumW,sub_self,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  have d := (mul_eq_zero.mp e.symm).resolve_left (by positivity)
  exact sameWeights fun i => sub_eq_zero.mp ((hc _).trans d)

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private def region (n : ℕ) : Set (E n) := {v | (∀ i, 0 < v i) ∧ ∑ i, v i < 1}
private theorem openRegion (n : ℕ) : IsOpen (region n) := by
  change IsOpen ({v : E n | ∀ i, 0 < v i} ∩ {v | ∑ i, v i < 1})
  rw [show {v : E n | ∀ i, 0 < v i} = ⋂ i, {v : E n | 0 < v i} by ext; simp]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (PiLp.continuous_apply _ _ i)).inter
    (isOpen_lt (continuous_finsetSum _ (fun i _ => PiLp.continuous_apply _ _ i)) continuous_const)

private def point (v : region n) : StandardSimplex n where
  weights := Finsupp.equivFunOnFinite.symm
    (Fin.cases (1 - ∑ i, v.val i) (fun i => v.val i))
  nonneg j := by
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using (sub_nonneg.mpr v.property.2.le)
    · simpa using (v.property.1 i).le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_succ]
    simp

private theorem pointCont (n : ℕ) : Continuous (point (n := n)) := by
  rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).continuous_iff]
  apply continuous_pi
  intro j
  change Continuous (fun v : region n => Fin.cases (motive := fun _ => ℝ) (1 - ∑ i, v.val i) (fun i => v.val i) j)
  have c (i : Fin n) : Continuous (fun v : region n => v.val i) :=
    (PiLp.continuous_apply _ _ i).comp continuous_subtype_val
  refine Fin.cases ?_ (fun i => ?_) j
  · change Continuous (fun v : region n => (1:ℝ) - ∑ i, v.val i)
    exact continuous_const.sub (continuous_finsetSum _ fun i _ => c i)
  · simpa using c i

private theorem pointInj (n : ℕ) : Function.Injective (point (n := n)) := by
  intro v w e
  apply Subtype.ext
  ext i
  simpa [point] using congrArg (fun x : StandardSimplex n => x.weights i.succ) e

private theorem hasCenter (n : ℕ) : ∃ v : region n, point v = center n := by
  let v : E n := WithLp.toLp 2 (fun i => (center n).weights i.succ)
  have h (j) : 0 < (center n).weights j := by
    rw [center,Convexity.StdSimplex.weights_barycenter_apply]
    positivity
  have hv : v ∈ region n := by
    refine ⟨fun i => h i.succ,?_⟩
    change ∑ i : Fin n, (center n).weights i.succ < 1
    have e := sumW (center n)
    rw [Fin.sum_univ_succ] at e
    linarith [h 0]
  exact ⟨⟨v,hv⟩,sameWeights (fun i => by simp [point,v])⟩


/-- Invariance of domain in a chart, applied only to the interior parameters. -/
theorem insideRange {X : Type} [TopologicalSpace X] (hn : 1 ≤ n)
    (s : C(StandardSimplex n,X)) (hi : Function.Injective s)
    (O : Set X) (hO : IsOpen O) (hs : s (center n) ∈ O)
    (c : X → (Fin n → ℝ)) (hc : ContinuousOn c O) (ic : InjOn c O) :
    s (center n) ∈ interior (range s) := by
  let U := (s ∘ point) ⁻¹' O
  have hu : IsOpen U := hO.preimage (s.continuous.comp (pointCont n))
  let j : U → E n := fun v => v.val.val
  have hj : IsOpenEmbedding j := (openRegion n).isOpenEmbedding_subtypeVal.comp
    hu.isOpenEmbedding_subtypeVal
  let e := hj.isEmbedding.toHomeomorph
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  let g : U → E n := fun u => L (c (s (point u.val)))
  have cg : Continuous g := L.continuous.comp
    (hc.comp_continuous (s.continuous.comp ((pointCont n).comp continuous_subtype_val))
      (fun u => u.property))
  have ig : Function.Injective g := fun u v h =>
    Subtype.ext (pointInj n (hi (ic u.property v.property (L.injective h))))
  have op := (P202.InvarianceDomain.invarianceDomain n hn (range j) hj.isOpen_range
    (g ∘ e.symm) (cg.comp e.symm.continuous) (ig.comp e.symm.injective)).2.1
  have og : IsOpen (range g) := by rwa [e.symm.surjective.range_comp] at op
  obtain ⟨v,hv⟩ := hasCenter n
  have mem : L (c (s (center n))) ∈ range g :=
    ⟨⟨v,by change s (point v) ∈ O; rwa [hv]⟩,by change L (c (s (point v))) = _; rw [hv]⟩
  rw [mem_interior_iff_mem_nhds]
  have nh := (L.continuous.continuousAt.comp (hc.continuousAt (hO.mem_nhds hs))).preimage_mem_nhds
    (og.mem_nhds mem)
  apply Filter.mem_of_superset (Filter.inter_mem (hO.mem_nhds hs) nh)
  rintro x ⟨hx,u,h⟩
  exact ⟨point u.val,ic u.property hx (L.injective h)⟩

private def posMap (n : ℕ) : C(StandardSimplex n,Fin n → ℝ) :=
  ⟨_,positiveSimplexCoordinates_continuous n⟩

def toCenter (n : ℕ) : simplexPair n ⟶ localPair (StandardSimplex n) (center n) where
  map := 𝟙 _
  mapsTo := by
    intro x hx he
    apply positiveSimplexCoordinates_ne_zero_on_boundary n x hx
    change x = center n at he
    rw [he]
    exact positiveSimplexCoordinates_barycenter _

theorem centerIso (hn : 1 ≤ n) (i : ℤ) :
    IsIso ((relativeHomologyFunctor ℤ ℤ i).map (toCenter n)) := by
  let f := posMap n
  have hi : Function.Injective f := posInj n
  have h := insideRange hn f hi univ isOpen_univ (mem_univ _) id
    continuous_id.continuousOn (injOn_id _)
  have he := (f.continuous.isClosedEmbedding hi).isEmbedding
  have := P202.RelativeFundamentalClass.EmbeddingLocal.localMap_isIso ℤ f he (center n) h i
  have := positiveRealLocalSimplex_isIso n i
  have eq (y : Fin n → ℝ) (hy : y = 0)
      (a : simplexPair n ⟶ localPair (Fin n → ℝ) y)
      (ha : a.map = (positiveRealLocalSimplex n).map) :
      IsIso ((relativeHomologyFunctor ℤ ℤ i).map a) := by
    subst y
    rw [P202Specs.RelativeSingularChains.PairMap.ext a (positiveRealLocalSimplex n) ha]
    infer_instance
  have iso := eq (f (center n)) (positiveSimplexCoordinates_barycenter n)
    (toCenter n ≫ localMap f he.injective (center n)) rfl
  rw [Functor.map_comp] at iso
  exact IsIso.of_isIso_comp_right _ ((relativeHomologyFunctor ℤ ℤ i).map (localMap f he.injective (center n)))

variable {X : Type} [TopologicalSpace X] [T2Space X]

def diskMap (s : C(StandardSimplex n,X)) (hi : Function.Injective s) :
    simplexPair n ⟶ localPair X (s (center n)) :=
  toCenter n ≫ localMap s hi (center n)

theorem diskIso (hn : 1 ≤ n) (s : C(StandardSimplex n,X)) (hi : Function.Injective s)
    (hs : s (center n) ∈ interior (range s)) (i : ℤ) :
    IsIso ((relativeHomologyFunctor ℤ ℤ i).map (diskMap s hi)) := by
  have := centerIso hn i
  have := P202.RelativeFundamentalClass.EmbeddingLocal.localMap_isIso ℤ s
    (s.continuous.isClosedEmbedding hi).isEmbedding (center n) hs i
  rw [diskMap,Functor.map_comp]
  infer_instance

open HomologicalComplex P202Specs.CellularChains
abbrev oneChain (s : Simplex (TopCat.of X) n) (m : ℤ) (x : X) :=
  (projection (ordinaryFunctor ℤ ℤ) (localPair X x)).f (n : ℤ)
    ((ordinaryNonnegativeIso ℤ ℤ (TopCat.of X) n).inv (Finsupp.single s m))

omit [T2Space X] in
theorem pushAffine (s : Simplex (TopCat.of X) n) (m : ℤ)
    (hi : Function.Injective (simplexEquiv (TopCat.of X) n s)) :
    let f := simplexEquiv (TopCat.of X) n s
    (relativeMap (ordinaryFunctor ℤ ℤ) (diskMap f hi)).f (n : ℤ)
      (relativeAffineChain ℤ ℤ n m) = oneChain s m (f (center n)) := by
  intro f
  let a := diskMap f hi
  have e := congrArg (fun g => g.f (n:ℤ)) (projection_map (ordinaryFunctor ℤ ℤ) a)
  simp only [comp_f] at e
  have k := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) (affineChainZ ℤ ℤ n m)
  refine k.trans ?_
  change (projection (ordinaryFunctor ℤ ℤ) (localPair X (f (center n)))).f (n:ℤ) (((ordinaryFunctor ℤ ℤ).map (TopCat.ofHom f)).f (n:ℤ)
      (affineChainZ ℤ ℤ n m)) = oneChain s m (f (center n))
  have nat : ((ordinaryFunctor ℤ ℤ).map (TopCat.ofHom f)).f (n:ℤ) ≫
      (ordinaryNonnegativeIso ℤ ℤ (TopCat.of X) n).hom =
      (ordinaryNonnegativeIso ℤ ℤ (simplex n) n).hom ≫
      (chainMap ℤ ℤ (TopCat.ofHom f)).f n := by
    change (extendMap (chainMap ℤ ℤ (TopCat.ofHom f)) (degreeEmbedding 0)).f _ ≫ _ = _
    rw [extendMap_f _ _ (show (degreeEmbedding 0).f n = (n : ℤ) by
      change (0 : ℤ) + n = n; omega)]
    simp [ordinaryNonnegativeIso]
  rw [← Iso.eq_comp_inv,Category.assoc,← Iso.inv_comp_eq] at nat
  apply congrArg ((projection (ordinaryFunctor ℤ ℤ) (localPair X (f (center n)))).f (n:ℤ))
  refine (congrArg (fun g => g.hom (affineChain ℤ n m)) nat).trans ?_
  apply congrArg (ordinaryNonnegativeIso ℤ ℤ (TopCat.of X) n).inv
  unfold affineChain
  erw [P202.SingularChains.chainMap_single]
  congr 1

theorem diskGenerator (hn : 1 ≤ n) (s : Simplex (TopCat.of X) n) (m : ℤ)
    (hm : m = 1 ∨ m = -1)
    (hi : Function.Injective (simplexEquiv (TopCat.of X) n s))
    (hs : simplexEquiv (TopCat.of X) n s (center n) ∈ interior (range (simplexEquiv (TopCat.of X) n s))) :
    let x := simplexEquiv (TopCat.of X) n s (center n)
    let K := ordinary ℤ ℤ (localPair X x)
    ∃ h : K.d (n:ℤ) ((n:ℤ)-1) (oneChain s m x) = 0,
      IsGenerator ℤ (classOf ℤ K (n:ℤ) (oneChain s m x) h) := by
  intro x K
  let f := simplexEquiv (TopCat.of X) n s
  let a := diskMap f hi
  let g := relativeMap (ordinaryFunctor ℤ ℤ) a
  have iso := diskIso hn f hi hs n
  let e := asIso ((relativeHomologyFunctor ℤ ℤ (n:ℤ)).map a)
  obtain ⟨hz,L,hL⟩ := P202.SpheresDisks.simplexGenerator ℤ ℤ n
  have gen : IsGenerator ℤ m := by
    rcases hm with rfl|rfl
    · exact P202.LocalOrientation.generator_one ℤ
    · exact (P202.LocalOrientation.generator_map_iff ℤ (LinearEquiv.neg ℤ (M := ℤ)) 1).mpr
        (P202.LocalOrientation.generator_one ℤ)
  rw [← hL m,P202.LocalOrientation.generator_map_iff] at gen
  have gen' := (P202.LocalOrientation.generator_map_iff ℤ e.toLinearEquiv _).mpr gen
  have h : K.d (n:ℤ) ((n:ℤ)-1) (g.f (n:ℤ) (relativeAffineChain ℤ ℤ n m)) = 0 := by
    rw [← ModuleCat.comp_apply,g.comm,ModuleCat.comp_apply,hz]
    exact map_zero _
  have p : g.f (n:ℤ) (relativeAffineChain ℤ ℤ n m) = oneChain s m x := pushAffine s m hi
  rw [← p]
  refine ⟨h,?_⟩
  have map := P202.MayerVietoris.classOf_map g (n:ℤ) _ (hz m) h
  change IsGenerator ℤ (P202Specs.MayerVietoris.classOf _ _ _ h)
  rw [← map]
  exact gen'

theorem chartInside (M : GEO12.Manifold) (hd : M.dim = n) (hn : 1 ≤ n)
    (s : C(StandardSimplex n,M)) (hi : Function.Injective s) :
    s (center n) ∈ interior (range s) := by
  subst n
  let c := chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) (s (center M.dim))
  exact insideRange hn s hi c.source c.open_source (mem_chart_source _ _)
    (fun x => (c x).val) (continuous_subtype_val.comp_continuousOn c.continuousOn)
    (fun _ hu _ hv h => c.injOn hu hv (Subtype.ext h))

theorem centered {X : Type} [TopologicalSpace X] (s : C(StandardSimplex n,X)) (x : X)
    (hx : x ∈ range s) (u : X → Fin n → ℝ) (hu : u x = 0)
    (r : ℝ) (hr : 0 < r)
    (hs : ∀ t i, u (s t) i = r * (t.weights i.succ - 1 / ((n : ℝ) + 1))) :
    Function.Injective s ∧ s (center n) = x := by
  constructor
  · intro a b h
    apply sameWeights
    intro i
    have e := congrArg (fun z => u z i) h
    rw [hs,hs] at e
    exact sub_left_inj.mp (mul_left_cancel₀ hr.ne' e)
  · obtain ⟨t,ht⟩ := hx
    suffices center n = t by rwa [this]
    apply sameWeights
    intro i
    have e := hs t i
    rw [ht,hu,Pi.zero_apply] at e
    have h := sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left hr.ne')
    rw [h,center,Convexity.StdSimplex.weights_barycenter_apply]
    simp

end IndexGeometry.TOP08.EvenKernel.Local
end

noncomputable section
namespace IndexGeometry.TOP08.EvenKernel
open SimpleMaps KernelSpec SmoothPDSpec DeckSpec KernelDualitySpec
open P202.Cellular P202Specs.Topology DualCells P202Specs.CupProduct
open JointTopology.Homotopy KTheoryFoundations.EquivariantPrismChainsSpec
open KTheoryFoundations.RelativeObstructionStages P202.Topology.MappingCylinder
open scoped MonoidAlgebra Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {G : Type} [Group G] {A B C D V K R T U : Chains G} {n : ℕ}

private def parity (i : ℤ) := (-1 : ℤ)^(i%2).toNat

private theorem parity_sq (i : ℤ) : parity i * parity i = 1 := by
  unfold parity
  rcases show (i%2).toNat = 0 ∨ (i%2).toNat = 1 by omega with h|h <;> simp [h]

private def unsigned (n : ℕ) (T : Chains G) : Chains G where
  r := T.r
  bounded := T.bounded
  d i := parity (n-i) • T.d i
  dd i x := by simp only [LinearMap.smul_apply,map_zsmul,T.dd,smul_zero]

private theorem unsignedDual (J : Dual n R T) : Nonempty (Preferred.Dual n R (unsigned n T)) := by
  refine ⟨⟨J.index, ?_⟩⟩
  intro i j hij x y
  let e := J.index i (j+1) (by omega)
  let f := J.index (i+1) j (by omega)
  have expand {r : ℕ} (v : Fin r → ℤ[G]) :
      v = ∑ a, v a • (Pi.single a 1 : Fin r → ℤ[G]) := by
    funext a
    simp [Pi.single_apply]
  change Preferred.evalAt e (R.d i x) y =
    Preferred.evalAt f x (parity (n-j) • T.d j y)
  have hy : y = ∑ a, y (e a) • (Pi.single (e a) 1 : T.V (j+1)) :=
    (expand y).trans (Equiv.sum_comp e _).symm
  have coeff (a b) : parity (n-j) • T.d j (Pi.single (e a) 1) (f b) =
      Quadratic.bar (R.d i (Pi.single b 1) a) := by
    rw [J.diff i j (by omega), show (n:ℤ)-j=i+1 by omega, smul_smul]
    change (parity (i+1) * parity (i+1)) • _ = _
    rw [parity_sq,one_smul]
    rfl
  have row (b) : (parity (n-j) • T.d j y) (f b) =
      ∑ a, y (e a) * Quadratic.bar (R.d i (Pi.single b 1) a) := by
    conv_lhs => rw [hy]
    simp only [map_sum,Finset.smul_sum,Finset.sum_apply,map_smul,Pi.smul_apply,
      smul_eq_mul,← mul_smul_comm,coeff]
  unfold Preferred.evalAt
  simp_rw [row]
  conv_lhs => rw [expand x,map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,map_sum,Quadratic.bar_mul,
    Quadratic.bar_bar,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

/-- The cumulative front-cap sign has period four. -/
private def phase (p : ℤ) := (p+1)/2

private theorem phase_step (p : ℤ) :
    parity (phase p) = parity (phase (p+1)) * parity (p+1) := by
  unfold phase parity
  have h : ((p+1)/2%2).toNat = 0 ∨ ((p+1)/2%2).toNat = 1 := by omega
  have g : ((p+1)%2).toNat = 0 ∨ ((p+1)%2).toNat = 1 := by omega
  rcases h with h|h <;> rcases g with g|g <;>
    first | rw [h,g,show ((p+1+1)/2%2).toNat = 0 by omega]; norm_num
          | rw [h,g,show ((p+1+1)/2%2).toNat = 1 by omega]; norm_num

private def comparison (n : ℕ) (T : Chains G) : Map (unsigned n T) T where
  app i := parity (phase (n-i)) • LinearMap.id
  comm i x := by
    change T.d i (parity (phase ((n:ℤ)-(i+1))) • x) =
      parity (phase ((n:ℤ)-i)) • parity (n-i) • T.d i x
    rw [map_zsmul,smul_smul,phase_step ((n:ℤ)-(i+1)),show (n:ℤ)-(i+1)+1=n-i by omega]

private theorem belowTransfer {k : ℤ} (q : Map K R) (hq : Equivalence q)
    (lo : Preferred.Below K k) : Preferred.Below R k := by
  obtain ⟨g,_,H,hH⟩ := hq
  intro i hi x hx
  obtain ⟨y,hy⟩ := lo i hi (g.app _ x) (by rw [g.comm,hx,map_zero])
  refine ⟨q.app _ y + H (i+1) x,?_⟩
  rw [map_add,q.comm,hy]
  simpa only [identity,comp,LinearMap.id_apply,LinearMap.comp_apply,hx,map_zero,add_zero]
    using (hH i x).symm

private theorem reduce (red : Preferred.Reduction.{0}) (compose : ChainComposition.{0})
    (k : ℕ) {p : Map A B} {r : Map C D} (a : Fiber p R) (l : Fiber r K)
    (q : Map K R) (E : Dual (2*k) A V) (F : Dual (2*k) B U) (h : Map V C)
    (hh : torsion h 0) (hg : ∀ u, Pull E F p u → torsion (comp r (comp h u)) 0)
    (hq : torsion q 0) (eq : Equivalence q) (lo : Preferred.Below K k)
    (dual : FibreDuality) (simple : ∀ T : Chains G, torsion (comparison (2*k) T) 0) :
    Middle k a l q E h := by
  obtain ⟨T,J,b,c,tb,tc,hc,hb,ev⟩ := dual p r a l E F h hh hg
  obtain ⟨J'⟩ := unsignedDual J
  have hj : Preferred.Dual ((k:ℤ)+k) R (unsigned (2*k) T) := by
    rw [show (k:ℤ)+k=((2*k:ℕ):ℤ) by omega]
    exact J'
  have t : torsion (comp b (comparison (2*k) T)) 0 := by
    simpa using compose _ _ _ _ (simple T) tb
  obtain ⟨hK,hR,bK,bR⟩ := red _ _ hj _ t lo (belowTransfer q eq lo)
  refine ⟨hK,bK,hR,bR,hq,T,J,b,c,tb,tc,hc,hb,?_⟩
  intro i hi
  exact ev (i+1) i (by omega)

/-- Turn a vanishing quotient into the cycle lifting condition. -/
theorem below_of_vanishing (K : Chains G) (k : ℤ)
    (h : ∀ i, i < k → Subsingleton (KernelGeneratorsSpec.homology K i)) :
    Preferred.Below K k := by
  intro i hi x hx
  let z : KernelGeneratorsSpec.cycles K (i+1) :=
    ⟨x,(KernelGeneratorsSpec.out_zero K i x).mpr hx⟩
  let B := LinearMap.range (KernelGeneratorsSpec.intoCycles K (i+1))
  have hz : B.mkQ z = 0 := (h _ hi).elim _ _
  have hb : z ∈ B := (Submodule.Quotient.mk_eq_zero B).mp hz
  obtain ⟨y,hy⟩ := hb
  exact ⟨y,congrArg Subtype.val hy⟩

open P202.Topology GeometryRows

section
variable {X Y : TopCat.{0}} [CWStructure X] [CWStructure Y]
variable (S : Subcomplex X) (W : Subcomplex Y) (f : C(X,Y)) (b : Y)

abbrev outside (n : ℕ) (j : RelCell S n) : RelCell (emptySubcomplex X) n :=
  ⟨j.val,by simp [emptySubcomplex]⟩

def restrictLifts (a : Choices f b (emptySubcomplex X)) : Choices f b S :=
  fun n j => a n (outside S n j)

/-- The paired enumerations use the same lifts for every surviving cell. -/
structure RowsPair (ω : ∀ n, DiskOrientation.{0} n) [CWStructure (DeckSpec.Space f b)] where
  lifts : Choices f b (emptySubcomplex X)
  abs : Frame f b (emptySubcomplex X) ω lifts
  rel : Frame f b S ω (restrictLifts S f b lifts)
  full : Chains (Pi1 Y b)
  part : Chains (Pi1 Y b)
  allRows : Enumeration abs full
  relRows : Enumeration rel part

theorem getRows [ConnectedSpace Y] [Finite (Σ n, Cell X n)]
    (ω : ∀ n, DiskOrientation.{0} n) :
    ∃ _ : CWStructure (DeckSpec.Space f b), Nonempty (RowsPair S f b ω) := by
  have hp := ((Covering.cw Y).2.2.2 b).2.1.1
  let a : Choices f b (emptySubcomplex X) :=
    fun n j => Classical.choice ((DeckChains.coordinates f b hp _ n).1 j)
  obtain ⟨cw,build⟩ := DeckChains.frames f b hp
  obtain ⟨P⟩ := build _ ω a
  obtain ⟨Q⟩ := build S ω (restrictLifts S f b a)
  obtain ⟨C,⟨m⟩⟩ := enumerate P
  obtain ⟨A,⟨e⟩⟩ := enumerate Q
  exact ⟨cw,⟨⟨a,P,Q,C,A,m,e⟩⟩⟩

variable {S W f b} {ω : ∀ n, DiskOrientation.{0} n}
  [CWStructure (DeckSpec.Space f b)] [CWStructure (IdSpace b)]
  (P : RowsPair S f b ω) (Q : RowsPair W (ContinuousMap.id Y) b ω)

def RowsPair.row (n : ℕ) (j : Fin (P.part.r n)) : Fin (P.full.r n) :=
  (P.allRows.index n).symm (outside S n (P.relRows.index n j))

omit [CWStructure Y] [CWStructure (IdSpace b)] in
theorem RowsPair.row_eq (n : ℕ) (j : Fin (P.part.r n)) :
    (P.allRows.index n (P.row n j)).val = (P.relRows.index n j).val ∧
    (P.lifts n (P.allRows.index n (P.row n j))).val =
      (restrictLifts S f b P.lifts n (P.relRows.index n j)).val := by
  rw [RowsPair.row,Equiv.apply_symm_apply]
  exact ⟨rfl,rfl⟩

def Projects {r : Map P.full Q.full} {p : Map P.part Q.part}
    {K R : Chains (Pi1 Y b)} (l : Fiber r K) (u : Fiber p R) (q : Map K R) :=
  ∀ (n : ℕ) j y x, ((u.e n).symm (q.app n (l.e n (y,x)))).2 j = x (P.row n j)

end

open private idZero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Kernel

private def fibreSeq {p : Map A B} (u : Fiber p R) :
    Seq (Kernel.desuspend B) R A where
  e := u.e
  basis := u.basis
  inc i x := by rw [u.bd,map_zero,map_zero,add_zero]; rfl
  proj i x y := by rw [u.bd,LinearEquiv.symm_apply_apply]

/-- The correction from a change of the chain representative has zero
torsion and fixes the source coordinate on the nose. -/
theorem fibreShear {p p' : Map A B} (u : Fiber p R) (u' : Fiber p' T)
    (h : Homotopic p p') :
    ∃ q : Map R T, torsion q 0 ∧
      ∀ i y x, ((u'.e i).symm (q.app i (u.e i (y,x)))).2 = x := by
  obtain ⟨s,hs⟩ := h
  let t := fun i => ((u.e i).symm.trans (DeckSpec.shear (s i))).trans (u'.e i)
  have ht (i : ℤ) y x : t i (u.e i (y,x)) = u'.e i (y-s i x,x) := by
    simp only [t,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    rfl
  have comm (i : ℤ) (z : R.V (i+1)) : T.d i (t (i+1) z) = t i (R.d i z) := by
    obtain ⟨⟨y,x⟩,rfl⟩ := (u.e (i+1)).surjective z
    rw [ht,u'.bd,u.bd,ht,hs,map_sub]
    congr 2
    abel
  let q : Map R T := ⟨fun i => (t i).toLinearMap,comm⟩
  have proj (i : ℤ) y x : ((u'.e i).symm (q.app i (u.e i (y,x)))).2 = x := by
    change ((u'.e i).symm (t i _)).2 = x
    rw [ht,LinearEquiv.symm_apply_apply]
  refine ⟨q,?_,proj⟩
  have incl (i : ℤ) x : q.app i (u.e i (x,0)) = u'.e i (x,0) := by
    change t i _ = _
    rw [ht,map_zero,sub_zero]
  simpa using Preferred.triangular (fibreSeq u) (fibreSeq u') (identity _) q (identity _) incl proj
    (idZero (Kernel.desuspend B)) (idZero A)

theorem deleteBoundary {L M : Chains G} (S : Seq L C A) (W : Seq M D B)
    {r r' : Map C D} {p p' : Map A B} (l : Fiber r K) (u : Fiber p R)
    (hr : Homotopic r r') (hp : Homotopic p' p) (f : Map L M) (hf : torsion f 0)
    (inc : ∀ i x, r'.app i (S.e i (x,0)) = W.e i (f.app i x,0))
    (proj : ∀ i x y, ((W.e i).symm (r'.app i (S.e i (x,y)))).2 = p'.app i y) :
    ∃ q : Map K R, torsion q 0 ∧ ∀ i y x,
      ((u.e i).symm (q.app i (l.e i (y,x)))).2 = ((S.e i).symm x).2 := by
  obtain ⟨K',⟨l'⟩⟩ := Kernel.existsFiberProof r'
  obtain ⟨R',⟨u'⟩⟩ := Kernel.existsFiberProof p'
  obtain ⟨F,⟨a⟩⟩ := Kernel.existsFiberProof f
  obtain ⟨g,tg,eg⟩ := fibreShear l l' hr
  obtain ⟨h,th,eh⟩ := fibreShear u' u hp
  obtain ⟨E,he⟩ := Kernel.sequencesProof S W f r' p' inc proj a l' u'
  have tq := Kernel.deletionProof f hf a E
  have te : torsion (comp E.quot g) 0 := by simpa using chainCompositionProof _ _ _ _ tg tq
  refine ⟨comp h (comp E.quot g),by simpa using chainCompositionProof _ _ _ _ te th,?_⟩
  intro i y x
  obtain ⟨⟨y',x'⟩,e⟩ := (l'.e i).surjective (g.app i (l.e i (y,x)))
  have ex := eg i y x
  rw [← e,LinearEquiv.symm_apply_apply] at ex
  change x' = x at ex
  subst x'
  obtain ⟨⟨w,v⟩,rfl⟩ := (W.e (i+1)).surjective y'
  obtain ⟨⟨s,t⟩,rfl⟩ := (S.e i).surjective x
  simp only [comp,LinearMap.comp_apply,← e,← he,Seq.quot,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,LinearMap.snd_apply,eh]

private theorem simpleComparison (n : ℕ) (T : Chains G) : torsion (comparison n T) 0 := by
  let w : ℤ → Transport.Weight G := fun i =>
    (⟨parity i,parity i,parity_sq i,parity_sq i⟩,1)
  apply Transport.monoTorsion (comparison n T) (fun i => Equiv.refl _) (fun i _ => w (phase (n-i)))
  intro i j
  have hw (s) : Transport.unit (w s) = parity s • (1 : RingOf G) := by
    change MonoidAlgebra.single 1 (parity s) = _
    rw [MonoidAlgebra.one_def,MonoidAlgebra.smul_single]
    simp
  rw [hw,smul_assoc,one_smul]
  rfl

section
variable {X Y : TopCat.{0}} [CWStructure X] [CWStructure Y]
  {S : Subcomplex X} {W : Subcomplex Y} {f : C(X,Y)} {b : Y}

/-- The boundary rows and relative rows give compatible triangles after
replacing the two singular comparison maps by homotopic cellular maps. -/
def Triangles (S : Subcomplex X) (W : Subcomplex Y) (f : C(X,Y)) (b : Y) : Prop :=
  ∀ {ω : ∀ n, DiskOrientation.{0} n}
    [CWStructure (DeckSpec.Space f b)] [CWStructure (IdSpace b)]
    (P : RowsPair S f b ω) (Q : RowsPair W (ContinuousMap.id Y) b ω)
    (r : Map P.full Q.full) (p : Map P.part Q.part),
    KernelDualitySpec.Lift (X := X) (Y := Y) P.allRows Q.allRows r →
    KernelDualitySpec.Lift (X := X) (Y := Y) P.relRows Q.relRows p →
    ∃ (L M : Chains (Pi1 Y b)) (s : Seq L P.full P.part) (t : Seq M Q.full Q.part)
      (a : Map L M) (r' : Map P.full Q.full) (p' : Map P.part Q.part),
      torsion a 0 ∧ Homotopic r r' ∧ Homotopic p' p ∧
      (∀ i x, r'.app i (s.e i (x,0)) = t.e i (a.app i x,0)) ∧
      (∀ i x y, ((t.e i).symm (r'.app i (s.e i (x,y)))).2 = p'.app i y) ∧
      ∀ (n : ℕ) x j, ((s.e n).symm x).2 j = x (P.row n j)

def Lower (k : ℕ) (f : C(X,Y)) (b : Y) : Prop :=
  ∀ {ω : ∀ n, DiskOrientation.{0} n}
    [CWStructure (DeckSpec.Space f b)] [CWStructure (IdSpace b)]
    {S : Subcomplex X} {W : Subcomplex Y}
    (P : RowsPair S f b ω) (Q : RowsPair W (ContinuousMap.id Y) b ω)
    (r : Map P.full Q.full) {K : Chains (Pi1 Y b)} (_ : Fiber r K),
    KernelDualitySpec.Lift (X := X) (Y := Y) P.allRows Q.allRows r →
    Preferred.Below K k

theorem assemble [ConnectedSpace Y] (k : ℕ) (z : PDSpec.H S.carrier (2*k))
    (w : PDSpec.H W.carrier (2*k)) (hS : simplePair S (2*k) z)
    (hW : simplePair W (2*k) w) (hf : PDSpec.pairDegreeOne (TopCat.ofHom f) z w)
    (tri : Triangles S W f b) (lower : Lower k f b)
    (geo : Geometric) (dual : FibreDuality)
    (rev : ∀ A : Chains (Pi1 Y b), ∃ V, Nonempty (Dual (2*k) A V)) :
    ModelResult S k z W f b := by
  let := hS.1.1
  let := hW.1.1
  obtain ⟨ω,_⟩ := DeckChains.coneCoordinates.{0}
  obtain ⟨cx,⟨P⟩⟩ := getRows S f b ω
  obtain ⟨cy,⟨Q⟩⟩ := getRows W (ContinuousMap.id Y) b ω
  obtain ⟨V,⟨E⟩⟩ := rev P.part
  obtain ⟨U,⟨F⟩⟩ := rev Q.part
  obtain ⟨p,r,h,v,z',lp,lr,hz,pushz,cap,th,hg⟩ :=
    geo S W (2*k) z w (TopCat.ofHom f) b hS hW hf S (emptySubcomplex X) W
      (emptySubcomplex Y) (.inr ⟨rfl,rfl,emptySubcomplex_carrier,emptySubcomplex_carrier⟩)
      ω _ _ _ _ P.rel Q.rel P.abs Q.abs P.relRows Q.relRows P.allRows Q.allRows E F
  obtain ⟨R,⟨u⟩⟩ := Kernel.existsFiberProof p
  obtain ⟨K,⟨l⟩⟩ := Kernel.existsFiberProof r
  obtain ⟨L,M,s,t,a,r',p',ta,hr,hp,inc,proj,rows⟩ := tri P Q r p lr lp
  obtain ⟨q,tq,eq⟩ := deleteBoundary s t l u hr hp a ta inc proj
  refine ⟨_,_,emptySubcomplex_carrier,emptySubcomplex_carrier,ω,_,_,P.lifts,Q.lifts,
    cx,cy,P.rel,Q.rel,P.abs,Q.abs,_,_,_,_,V,K,R,P.relRows,Q.relRows,P.allRows,Q.allRows,
    p,r,u,l,q,E,h,v,z',lp,lr,hz,pushz,cap,th,?_,?_⟩
  · intro n j
    refine ⟨P.row n j,(P.row_eq n j).1,(P.row_eq n j).2,fun y x => ?_⟩
    rw [eq,rows]
  · exact reduce Preferred.reductionProof chainCompositionProof k u l q E F h th hg tq
      ((torsionExistsIff q).mp ⟨0,tq⟩) (lower P Q r l lr) dual (simpleComparison _)
end

/-- Entrywise bijectivity of changes of oriented cellular lifts. -/
theorem rowBijective {r : Map A C} (m : Transport.Monomial r) (i : ℤ) :
    Function.Bijective (r.app i) := by
  obtain ⟨σ,w,h⟩ := m
  have read := Transport.evalMono (σ i) (w i) (r.app i) (h i)
  constructor
  · intro x y e
    funext j
    have hj := congrFun e (σ i j)
    rw [read,read] at hj
    simpa only [mul_assoc,Transport.timesInv,mul_one] using
      congrArg (fun z => z * Transport.unit (w i j)⁻¹) hj
  · intro y
    refine ⟨fun j => y (σ i j) * Transport.unit (w i j)⁻¹,?_⟩
    funext j
    obtain ⟨a,rfl⟩ := (σ i).surjective j
    rw [read,mul_assoc,show Transport.unit (w i a)⁻¹ * Transport.unit (w i a) = 1 by
      simpa only [inv_inv] using Transport.timesInv (w i a)⁻¹,mul_one]

/-- Vanishing transfers across a homotopy square with invertible vertical rows.
The correction subtracts the square homotopy on the shifted target. -/
theorem belowSquare {p : Map A B} {r : Map C D} (u : Fiber p R) (l : Fiber r K)
    (s : Map A C) (t : Map B D)
    (hs : ∀ i, Function.Bijective (s.app i)) (ht : ∀ i, Function.Bijective (t.app i))
    (h : Homotopic (comp t p) (comp r s)) {k : ℤ} (lo : Preferred.Below K k) :
    Preferred.Below R k := by
  obtain ⟨H,hH⟩ := h
  let q (i : ℤ) (z : R.V i) :=
    let w := (u.e i).symm z
    l.e i (t.app (i+1) w.1 - H i w.2,s.app i w.2)
  have eq (i : ℤ) y x : q i (u.e i (y,x)) = l.e i (t.app (i+1) y - H i x,s.app i x) := by
    simp [q]
  have bij (i : ℤ) : Function.Bijective (q i) := by
    constructor
    · intro v w
      obtain ⟨⟨y,x⟩,rfl⟩ := (u.e i).surjective v
      obtain ⟨⟨a,b⟩,rfl⟩ := (u.e i).surjective w
      rw [eq,eq,(l.e i).injective.eq_iff,Prod.mk.injEq]
      rintro ⟨h₁,h₂⟩
      obtain rfl := (hs i).1 h₂
      obtain rfl := (ht _).1 (sub_left_inj.mp h₁)
      rfl
    · intro v
      obtain ⟨⟨a,b⟩,rfl⟩ := (l.e i).surjective v
      obtain ⟨x,rfl⟩ := (hs i).2 b
      obtain ⟨y,hy⟩ := (ht (i+1)).2 (a + H i x)
      exact ⟨u.e i (y,x),by rw [eq,hy,add_sub_cancel_right]⟩
  have comm (i : ℤ) z : K.d i (q (i+1) z) = q i (R.d i z) := by
    obtain ⟨⟨y,x⟩,rfl⟩ := (u.e (i+1)).surjective z
    have e := hH i x
    simp only [comp,LinearMap.comp_apply] at e
    rw [eq,l.bd,u.bd,eq,e,map_sub,t.comm,s.comm,map_neg,map_add]
    congr 2
    abel
  intro i hi x hx
  obtain ⟨y,hy⟩ := lo i hi (q _ x) (by rw [comm,hx]; simp [q])
  obtain ⟨z,rfl⟩ := (bij _).2 y
  exact ⟨z,(bij _).1 ((comm _ _).symm.trans hy)⟩

open private loops from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelWeak
open private bottomHomeo piComp weakOf pathOf modelResult cylinderConnected cylinderMap
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelGenerators

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
open HRel.Spec

theorem inclusionPi {A : Set X} (a : A) {k : ℕ} (hk : 2 ≤ k)
    (hc : relativeConnected k A) :
    Function.Bijective (inducedAt (⟨Subtype.val,continuous_subtype_val⟩ : C(A,X)) a) := by
  let := hc.2 0 (by omega) a
  let := hc.2 1 (by omega) a
  obtain ⟨j,hj,_⟩ := (C1_2.inclusion X A a).1
  obtain ⟨ker,im,_⟩ := C1_4.exactGroups X A a 0
  let g := higherInduced 0 (C1_4.Spec.incl a)
  have eq : Function.Bijective g := by
    constructor
    · apply (injective_iff_map_eq_one g).mpr
      intro x hx
      obtain ⟨y,hy⟩ := (ker x).mpr hx
      obtain ⟨z,hz⟩ := (ker 1).mpr (map_one _)
      exact hy.symm.trans ((congrArg _ (Subsingleton.elim y z)).trans hz)
    · intro x
      exact (im j hj x).mpr (Subsingleton.elim _ _)
  apply ((higherPiOneEquiv a).bijective.of_comp_iff _).mp
  have h : (C1_4.Spec.incl a).induced ∘ higherPiOneEquiv a =
      higherPiOneEquiv a.val ∘ g :=
    funext fun x => (higherPiOneNaturality A X a _ (C1_4.Spec.incl a) x).symm
  change Function.Bijective ((C1_4.Spec.incl a).induced ∘ higherPiOneEquiv a)
  rw [h]
  exact (higherPiOneEquiv _).bijective.comp eq

theorem pi_of_connected (f : C(X,Y)) (x : X) {k : ℕ} (hk : 2 ≤ k)
    (hc : relativeConnected k (Set.range (bottom f))) : Function.Bijective (inducedAt f x) := by
  let e := (bottomHomeo f).toHomotopyEquiv
  let i : C(Set.range (bottom f),MappingCylinder.Space f) := ⟨Subtype.val,continuous_subtype_val⟩
  have hi : Function.Bijective (inducedAt i (e x)) := inclusionPi _ hk hc
  have h : Function.Bijective (inducedAt (i.comp e.toFun) x) := by
    rw [piComp]
    exact hi.comp (loops _ (weakOf e) x)
  change Function.Bijective (inducedAt ((retract f).comp (bottom f)) x)
  rw [piComp]
  exact (loops _ (weakOf (retractEquivalence f)) _).comp h

theorem cellularVanishing [CWStructure X] [CWStructure Y] [PathConnectedSpace X]
    [ConnectedSpace Y] [Finite (Σ n, Cell X n)] [Finite (Σ n, Cell Y n)]
    (g : C(X,Y)) (hg : IsCellular g) (b : Y) (k : ℕ) (hk : 3 ≤ k)
    (hc : relativeConnected k (Set.range (bottom g))) :
    ∃ (C D K : Chains (Pi1 Y b)) (a : Map C D), lifted g b a ∧
      Nonempty (Fiber a K) ∧ Preferred.Below K k := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, k = n+1 := ⟨k-1,by omega⟩
  let := (Covering.cw Y).2.1
  let x : X := Classical.arbitrary X
  let p := PathConnectedSpace.somePath b (g x)
  let h : C(Unit,X) := ContinuousMap.const _ x
  let j : C(Unit,Y) := ContinuousMap.const _ b
  let H : j.Homotopy (g.comp h) :=
    { toFun := fun z => p z.1
      continuous_toFun := p.continuous.comp continuous_fst
      map_zero_left := fun _ => p.source
      map_one_left := fun _ => p.target }
  obtain ⟨C,D,K,a,l,u,van,_⟩ := modelResult g hg h j H () n
    (pi_of_connected g x (by omega : 2 ≤ n+1) hc) hc
  refine ⟨C,D,K,a,l,u,below_of_vanishing K _ ?_⟩
  exact_mod_cast van

end

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
open HRel.Spec

theorem sourceConnected [PathConnectedSpace Y] (f : C(X,Y)) {k : ℕ} (hk : 1 ≤ k)
    (hc : relativeConnected k (Set.range (bottom f))) : PathConnectedSpace X := by
  let A := Set.range (bottom f)
  let := pathOf (retractEquivalence f)
  obtain ⟨a,_⟩ := hc.1 (Classical.arbitrary _)
  let := hc.2 0 hk a
  have eq (b : A) : ZerothHomotopy.mk b = ZerothHomotopy.mk a := by
    have h := (C1_4.pairSequence.{0,0}.2.2.2.1 _ A a).2.1
    have mem (x : A) := (h (ZerothHomotopy.mk x)).mpr
      (ZerothHomotopy.sound (PathConnectedSpace.somePath x.val a.val))
    obtain ⟨u,hu⟩ := mem b
    obtain ⟨v,hv⟩ := mem a
    exact hu.symm.trans ((congrArg _ (Subsingleton.elim u v)).trans hv)
  let : PathConnectedSpace A := ⟨⟨a⟩,fun b c => Quotient.exact ((eq b).trans (eq c).symm)⟩
  exact (bottomHomeo f).symm.pathConnectedSpace

theorem cellularReplacement [CWStructure X] [CWStructure Y] [ConnectedSpace Y]
    [Finite (Σ n, Cell X n)] [Finite (Σ n, Cell Y n)]
    (f : C(X,Y)) (b : Y) (k : ℕ) (hk : 3 ≤ k)
    (hc : relativeConnected k (Set.range (bottom f))) :
    ∃ (g : C(X,Y)), IsCellular g ∧ f.Homotopic g ∧
      ∃ (C D K : Chains (Pi1 Y b)) (a : Map C D), lifted g b a ∧
        Nonempty (Fiber a K) ∧ Preferred.Below K k := by
  let := (Covering.cw Y).2.1
  let := sourceConnected f (by omega : 1 ≤ k) hc
  obtain ⟨g,hg,⟨H⟩⟩ := cellularApproximation (emptySubcomplex X) f
    (by intro i v hv; simpa using hv.1)
  obtain ⟨F,s,fb,hw,hr⟩ := cylinderMap f g (.refl _) (.refl _) H.toHomotopy
  let x : X := Classical.arbitrary X
  have hg' := cylinderConnected f g x x k hc F s (fb x) hw hr
  exact ⟨g,hg,⟨H.toHomotopy⟩,cellularVanishing g hg b k hk hg'⟩
end

section
open SmoothBoundaryOrientation NormalMapSpec NormalSpec P202Specs.SingularChains
open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec JointTopology.Bundles

private theorem sameLocal {X : Type} [TopologicalSpace X] {n : ℕ}
    {A B : Set X} (h : A ⊆ B) (c d : PDSpec.cycles (X := TopCat.of X) A n)
    (e : PDSpec.cls c = PDSpec.cls d) (hc : relCycle B c.val) (hd : relCycle B d.val) :
    SmoothBoundaryOrientation.cls B c.val hc = SmoothBoundaryOrientation.cls B d.val hd := by
  obtain ⟨w,hw⟩ := representative_difference c d e
  have hz : relZero B (c.val - d.val) := ⟨w,fun s hs t => h (hw s hs t)⟩
  simpa only [one_smul] using
    (cls_multiple B c.val d.val hc hd 1).mp (by simpa only [one_smul] using hz)

/-- Local calculation needed for the orientation convention in 4.1.
The projection gives centered barycentric coordinates of the simplex. -/
def LocalSimplex {X : TopCat.{0}} {ξ : Oriented X} {n : ℕ} (R : Representative n ξ) :=
  ∀ (x : R.M), x ∉ bd R.M → ∀ (b : GEO12.Frame R.M x)
    (P : BordismSpec.V R.b.ambient →ₗ[ℝ] BordismSpec.V n) (r : ℝ) (s : Simplex (space R.M) n) (m : ℤ),
    0 < r → (m : ℝ) = R.o.sign x b →
    (∀ i, P (NormalSpec.derivative R.M R.b.emb x (b i)) = Pi.single (Fin.cast R.dim i) 1) →
    x ∈ Set.range (simplexEquiv (space R.M) n s) →
    (∀ t i, P (R.b.emb (simplexEquiv (space R.M) n s t) - R.b.emb x) i =
        r * (t.weights i.succ - 1 / ((n : ℝ) + 1))) →
    ∀ y : ZChain R.M n, relCycle {x}ᶜ y →
      ∃! a : ℤ, relZero {x}ᶜ (y - a • (Finsupp.single s m : ZChain R.M n))

private theorem cycleOfQuotient {X : Type} [TopologicalSpace X] {n : ℕ}
    {T : Set X} (z : ZChain X n)
    (hc : (SmoothBoundaryOrientation.K T).d (n:ℤ) ((n:ℤ)-1) (quotient T n z) = 0) :
    relCycle T z := by
  cases n with
  | zero => trivial
  | succ n =>
    rw [show ((n.succ : ℕ) : ℤ)-1 = (n : ℤ) by omega,quotient_boundary] at hc
    exact (quotient_zero T _).mp hc

theorem localSimplex {X : TopCat.{0}} {ξ : Oriented X} {n : ℕ} (R : Representative n ξ)
    (hn : 1 ≤ n) : LocalSimplex R := by
  intro x _ b P r s m hr hm _ hx hcoord
  have hm' : m = 1 ∨ m = -1 := by
    have h := R.o.unit x b
    rw [← hm,abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at h
    exact_mod_cast h
  let f := simplexEquiv (space R.M) n s
  obtain ⟨hi,hx'⟩ := Local.centered f x hx (fun z => P (R.b.emb z - R.b.emb x))
    (by simp) r hr hcoord
  have hinside := Local.chartInside R.M R.dim hn f hi
  obtain ⟨hc,hg⟩ := Local.diskGenerator hn s m hm' hi hinside
  let z : ZChain R.M n := Finsupp.single s m
  have hz := cycleOfQuotient (T := {f (Local.center n)}ᶜ) z hc
  rw [← hx']
  exact (generator_iff _ z hz).mp hg

theorem orientedCycle {X : TopCat.{0}} {ξ : Oriented X} {n : ℕ} (R : Representative n ξ)
    (localGen : LocalSimplex R) (d : PDSpec.cycles (X := space R.M) (bd R.M) n)
    (hd : PDSpec.cls d = R.z) : fundamental (bd R.M) d.val := by
  refine ⟨representative_cycle d,?_⟩
  intro x hx
  obtain ⟨b,P,r,s,c,m,hr,hm,hP,hs,hcoord,hc,a,e,ha,he,heq⟩ := R.fundamental x hx
  have sub : bd R.M ⊆ {x}ᶜ := fun y hy h => hx ((show y = x from h) ▸ hy)
  have cd := cycle_mono sub (representative_cycle d)
  have cc := cycle_mono sub (representative_cycle c)
  apply (generator_iff _ d.val cd).mp
  rw [sameLocal sub d c (hd.trans hc.symm) cd cc]
  have ca := representative_cycle a
  have ce := representative_cycle e
  have eqc : SmoothBoundaryOrientation.cls {x}ᶜ c.val cc =
      SmoothBoundaryOrientation.cls {x}ᶜ a.val ca := by
    congr 1
    exact ha.symm
  rw [eqc,sameLocal (Set.Subset.refl _) a e heq ca ce]
  apply (generator_iff _ e.val ce).mpr
  rw [he]
  exact localGen x hx b P r s m hr hm hP hs hcoord

end

section
open NormalMapSpec NormalSpec IndexGeometry.TOP05 JointTopology.Bundles

theorem sourceSimple {X : TopCat.{0}} {ξ : Oriented X} {n : ℕ} (R : Representative n ξ)
    (localGen : LocalSimplex R) (P : SimpleSpec.SmoothPair R.M (bd R.M)) :
    letI := P.cw
    simplePair P.sub n (P.carrier.symm ▸ R.z) := by
  let := P.cw
  let := R.compact
  obtain ⟨d,hd⟩ := (PDSpec.nullCycles (X := space R.M) (bd R.M) n).mkQ_surjective R.z
  have fd := orientedCycle R localGen d hd
  have aux (m : ℕ) (hm : R.M.dim = m)
      (c : PDSpec.cycles (X := space R.M) P.sub.carrier m)
      (fc : fundamental (bd R.M) c.val) :
      simplePair P.sub m (PDSpec.cls c) := by
    subst m
    exact SmoothPD.smooth R.M P c fc
  rw [← show PDSpec.cls d = R.z from hd]
  generalize he : P.carrier.symm ▸ PDSpec.cls d = y
  have rep (A : Set (space R.M)) (e : bd R.M = A) :
      ∃ c : PDSpec.cycles (X := space R.M) A n,
        PDSpec.cls c = (e ▸ PDSpec.cls d) ∧ fundamental (bd R.M) c.val := by
    subst A
    exact ⟨d,rfl,fd⟩
  obtain ⟨c,ec,fc⟩ := rep P.sub.carrier P.carrier.symm
  exact (ec.trans he) ▸ aux n R.dim c fc
end

open NormalMapSpec

/-- Comparison with a cellular replacement, on absolute chains only. -/
def ReplacementSquare (X Y : TopCat.{0}) [CWStructure X] [CWStructure Y]
    (f : C(X,Y)) (b : Y) : Prop :=
  ∀ {ω : ∀ n, DiskOrientation.{0} n}
    [CWStructure (DeckSpec.Space f b)] [CWStructure (IdSpace b)]
    {S : Subcomplex X} {W : Subcomplex Y}
    (P : RowsPair S f b ω) (Q : RowsPair W (ContinuousMap.id Y) b ω)
    (r : Map P.full Q.full),
    KernelDualitySpec.Lift (X := X) (Y := Y) P.allRows Q.allRows r →
    ∀ (g : C(X,Y)), IsCellular g → f.Homotopic g →
    ∀ {C D : Chains (Pi1 Y b)} (a : Map C D), lifted g b a →
    ∃ (s : Map P.full C) (t : Map Q.full D),
      Transport.Monomial s ∧ Transport.Monomial t ∧ Homotopic (comp t r) (comp a s)

namespace Change
open CapSectionSpec JointTopology.CellComparison JointTopology.CellChains
open CategoryTheory HomologicalComplex P202Specs.RelativeSingularChains
open P202Specs.PrismHomotopy P202.PrismHomotopy
open Transport
set_option backward.defeqAttrib.useBackward true

section
variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V] [CWStructure U] [CWStructure V]
  {G : Type} [Group G] {A : Subcomplex U} {B : Subcomplex V}
  (a : Action G A) (b : Action G B)
  (f : C(U,V)) (g : CellularMap U V)
  (hf : Set.MapsTo f A.carrier B.carrier) (hg : Set.MapsTo g.map A.carrier B.carrier)
  (K : PairHomotopy (continuousPair A B f hf) (onTotal A B g hg))
  (he : ∀ r t x, K.homotopy (t,(a.act r).map x) = (b.act r).map (K.homotopy (t,x)))

include he in
lemma prism :
    ∃ H : Homotopy (JointTopology.CellComparison.push A B g hg) (continuousPush A B f hf),
      ∀ r i j, (leftS a r).f i ≫ H.hom i j = H.hom i j ≫ (leftS b r).f j := by
  let C := P202Specs.SingularChains.chainFunctor.{0,0,0} ℤ ℤ
  let D := chainPrism ℤ ℤ K.homotopy
  let S := chainPrism ℤ ℤ (restrictHomotopy K)
  let H := quotientPrism C (g := onTotal A B g hg) (f := continuousPair A B f hf)
    D S (chainPrism_subspace ℤ ℤ K)
  let proj (T : P202Specs.RelativeSingularChains.Pair) := P202Specs.RelativeSingularChains.projection C T
  have eq (i j : ℕ) : (proj (total A)).f i ≫ H.hom i j = D.hom i j ≫ (proj (total B)).f j :=
    projection_quotientPrismComponent C D S (chainPrism_subspace ℤ ℤ K) i j
  refine ⟨H,fun r i j => ?_⟩
  let u := onTotal A A (a.act r) (a.stable r)
  let v := onTotal B B (b.act r) (b.stable r)
  have comm : (C.map u.map).f i ≫ D.hom i j = D.hom i j ≫ (C.map v.map).f j :=
    DeckChains.chainPrism_comm K.homotopy u.map v.map (he r) i j
  have natA : (proj (total A)).f i ≫ (leftS a r).f i =
      (C.map u.map).f i ≫ (proj (total A)).f i := congrArg (fun k => k.f i) (projection_map C u)
  have natB : (proj (total B)).f j ≫ (leftS b r).f j =
      (C.map v.map).f j ≫ (proj (total B)).f j := congrArg (fun k => k.f j) (projection_map C v)
  apply (cancel_epi ((proj (total A)).f i)).mp
  simp only [← Category.assoc,natA]
  rw [Category.assoc,eq,← Category.assoc,comm,Category.assoc,Category.assoc,natB]

include he in
lemma cellTrack (p : Comparison a) (q : Comparison b) :
    ∃ (F : CCell A ⟶ CCell B)
      (L : Homotopy F ((p.e.hom ≫ continuousPush A B f hf) ≫ q.e.inv)),
      (∀ n, F.f n = layerPush A B g hg n) ∧
      ∀ r i j, leftC a r i ≫ L.hom i j = L.hom i j ≫ leftC b r j := by
  have eg (r x) : g.map ((a.act r).map x) = (b.act r).map (g.map x) := by
    exact (K.homotopy.map_one_left _).symm.trans ((he r 1 x).trans (congrArg (b.act r).map (K.homotopy.map_one_left x)))
  obtain ⟨F,h,hF,hh⟩ := DeckChains.cellular_factor a b (MonoidHom.id G) g hg p q eg
  obtain ⟨s,hs⟩ := prism a b f g hf hg K he
  let t := (s.compLeft p.e.hom).compRight q.e.inv
  refine ⟨F,h.symm.trans t,hF,fun r i j => ?_⟩
  have ht : leftC a r i ≫ t.hom i j = t.hom i j ≫ leftC b r j := by
    simp only [t,Homotopy.compRight_hom,Homotopy.compLeft_hom,Category.assoc]
    rw [← Category.assoc,p.forward,Category.assoc,← Category.assoc ((leftS a r).f i),
      hs,Category.assoc,q.backward]
  have hh' : leftC a r i ≫ h.hom i j = h.hom i j ≫ leftC b r j := hh r i j
  simp only [Homotopy.trans_hom,Homotopy.symm_hom,Preadditive.comp_add,
    Preadditive.add_comp,Preadditive.comp_neg,Preadditive.neg_comp,ht,hh']
end

section
variable {X Y : TopCat.{0}} [CWStructure X] [CWStructure Y] {f : C(X,Y)} {b : Y}
  {R : Subcomplex X} {T : Subcomplex Y} {ω : ∀ k, DiskOrientation.{0} k}
  {l : Choices f b R} {k : Choices (ContinuousMap.id Y) b T}
  [CWStructure (DeckSpec.Space f b)] [CWStructure (IdSpace b)]
  {P : Frame f b R ω l} {Q : Frame (ContinuousMap.id Y) b T ω k}
  {U V : Chains (Pi1 Y b)} (e : Enumeration P U) (d : Enumeration Q V)

lemma rowsTrack {a c : SimpleMaps.Map U V} {M N : CCell P.B ⟶ CCell Q.B}
    (s : Homotopy N M)
    (hs : ∀ g i j, leftC P.action g i ≫ s.hom i j = s.hom i j ≫ leftC Q.action g j)
    (ha : ∀ (n : ℕ) x, a.app n (coord e n x) = coord d n (M.f n x))
    (hc : ∀ (n : ℕ) x, c.app n (coord e n x) = coord d n (N.f n x)) :
    SimpleMaps.Homotopic a c := by
  choose u hu using fun n => coordLinear e d n n.succ (s.hom n n.succ) (hs · n n.succ)
  let t : ∀ i, U.V i →ₗ[ℤ[Pi1 Y b]] V.V (i+1)
    | .negSucc _ => 0
    | .ofNat n => u n
  refine ⟨t,?_⟩
  have step (i : ℕ) : (ComplexShape.down ℕ).Rel (i+1) i := rfl
  rintro (i|(_|i)) x
  · obtain ⟨z,rfl⟩ := (coord e i.succ).surjective x
    have h := s.comm i.succ
    rw [prevD_eq _ (step i.succ), dNext_eq _ (step i)] at h
    simp only [JointTopology.CellChains.complex,ChainComplex.of_d] at h
    change c.app (↑i.succ) _ = a.app (↑i.succ) _ +
      V.d (↑i.succ) (u i.succ _) + u i (U.d i _)
    erw [hc,ha,hu,coordBoundary d i.succ,coordBoundary e i,hu]
    have hz := congrArg (coord d i.succ) (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) z)
    rw [add_comm (_ + _) (coord d _ _), add_comm (coord d _ _) (coord d _ _), ← add_assoc, ← map_add, ← map_add]
    exact hz
  · obtain ⟨z,rfl⟩ := (coord e 0).surjective x
    have h := s.comm 0
    rw [prevD_eq _ (step 0), dNext_eq_zero _ _ (by simp),zero_add] at h
    simp only [JointTopology.CellChains.complex,ChainComplex.of_d] at h
    change c.app (↑(0 : ℕ)) _ = a.app (↑(0 : ℕ)) _ + V.d (↑(0 : ℕ)) (u 0 _) + 0
    erw [add_zero,hc,ha,hu,coordBoundary d 0,add_comm,← map_add]
    exact congrArg (coord d 0) (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) z)
  · funext j
    exact False.elim (by have := d.negative (Int.negSucc (i+1)+1) (by omega); have := j.isLt; omega)

open CylinderTracks DeckChains
open private skeletal from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks
open scoped unitInterval

lemma changeLift [ConnectedSpace Y] {a : SimpleMaps.Map U V}
    (ha : KernelDualitySpec.Lift (X := X) (Y := Y) e d a)
    {g : C(X,Y)} (hg : IsCellular g) (H : f.Homotopy g)
    (h : ∀ t x, x ∈ R.carrier → H (t,x) ∈ T.carrier) :
    ∃ (G : CellularMap (DeckSpec.Space f b) (IdSpace b))
      (hG : Set.MapsTo G.map P.B.carrier Q.B.carrier) (c : SimpleMaps.Map U V),
      (∀ x, (G.map x).val.1 = g x.val.1) ∧
      (∀ r x, G.map (move r x) = move r (G.map x)) ∧
      Realizes e d c G hG ∧ SimpleMaps.Homotopic a c ∧
      ∀ x, ∃ v : C(I,IdSpace b), (∀ t, (v t).val.1 = H (t,x.val.1)) ∧
        (v 0).val = (f x.val.1,x.val.2) ∧ v 1 = G.map x := by
  obtain ⟨F,hF,vF,ha⟩ := ha
  have cov := covering_to_library (Covering.pullCovering (ContinuousMap.id Y)
    ((Covering.cw Y).2.2.2 b).2.1.1)
  let L : C(I × DeckSpec.Space f b,Y) :=
    ⟨fun z => H (z.1,z.2.val.1), by fun_prop⟩
  have hz (x) : L (0,x) = (F x).val.1 := (H.apply_zero _).trans (congrArg Prod.fst (vF x)).symm
  let K := cov.liftHomotopy L F hz
  have pr (t x) : (K (t,x)).val.1 = H (t,x.val.1) :=
    congrFun (cov.liftHomotopy_lifts L F hz) (t,x)
  have z (x) : K (0,x) = F x := cov.liftHomotopy_zero L F hz x
  have eqv (r : Pi1 Y b) (x) (t : I) : K (t,move r x) = move r (K (t,x)) := by
    let D := moving (ContinuousMap.id Y) b r
    have e0 : K (0,move r x) = D (K (0,x)) := by
      rw [z,z]
      apply Subtype.ext
      rw [vF]
      have hFx : F x = (⟨(f x.val.1,x.val.2),x.property⟩ : IdSpace b) := Subtype.ext (vF x)
      rw [hFx]; rfl
    have et : (fun u : I => K (u,move r x)) = fun u : I => D (K (u,x)) :=
      cov.eq_of_comp_eq (K.continuous.comp (continuous_id.prodMk continuous_const))
        (D.continuous.comp (K.continuous.comp (continuous_id.prodMk continuous_const)))
        (by funext u; exact (pr u (move r x)).trans (pr u x).symm) 0 e0
    exact congrFun et t
  have last (x) : (K (1,x)).val.1 = g x.val.1 := (pr 1 x).trans (H.apply_one _)
  let G : CellularMap (DeckSpec.Space f b) (IdSpace b) :=
    ⟨⟨fun x => K (1,x), by fun_prop⟩,fun n x hx => (skeletal Q n _).mpr (by
      change (K (1,x)).val.1 ∈ skeletonLT Y n
      rw [last]
      exact Cells.cellular_skeletonLT g hg ((skeletal P n x).mp hx))⟩
  have pairs (t x) (hx : x ∈ P.B.carrier) : K (t,x) ∈ Q.B.carrier := by
    rw [P.carrier] at hx
    rw [Q.carrier]
    change (K (t,x)).val.1 ∈ T.carrier
    rw [pr]
    exact h t _ hx
  have hG : Set.MapsTo G.map P.B.carrier Q.B.carrier := fun _ => pairs 1 _
  let J : PairHomotopy (continuousPair P.B Q.B F hF) (onTotal P.B Q.B G hG) :=
    ⟨⟨K,z,fun _ => rfl⟩,fun t x => pairs t _ x.property⟩
  obtain ⟨c,hc⟩ := realize e d G hG (fun r x => eqv r x 1)
  refine ⟨G,hG,c,last,fun r x => eqv r x 1,hc,?_,fun x =>
    ⟨⟨fun t => K (t,x),by fun_prop⟩,fun t => pr t x,
      (congrArg Subtype.val (z x)).trans (vF x),rfl⟩⟩
  obtain ⟨N,s,hn,hs⟩ := cellTrack P.action Q.action F G hF hG J
    (by intro r t x; rw [P.acts,Q.acts]; exact eqv r x t) P.cmp Q.cmp
  apply rowsTrack e d s hs
  · intro n x
    rw [Category.assoc]
    exact ha n x
  · intro n x
    rw [hn]
    exact hc n x
end

open LiftArgument
open private sameEmpty from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftHomotopySquare
open private post join from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftEquivalence
theorem replacementSquare (X Y : TopCat.{0}) [CWStructure X] [CWStructure Y] [ConnectedSpace Y]
    (f : C(X,Y)) (b : Y) : ReplacementSquare X Y f b := by
  intro ω W T S B P Q r lr g hg h C D a ha
  obtain ⟨H⟩ := h
  obtain ⟨G,hG,c,last,eqv,hc,track,_⟩ :=
    changeLift (X := X) (Y := Y) P.allRows Q.allRows lr hg H (by simp)
  let R : Over f g b b (MonoidHom.id _) :=
    ⟨⟨fun x => ⟨(x.val.1,(G.map x).val.2),(last x).symm.trans (G.map x).property⟩,
      by fun_prop⟩,fun _ => rfl,fun r x => Subtype.ext
        (Prod.ext rfl (congrArg (fun y : IdSpace b => y.val.2) (eqv r x)))⟩
  let J : Over (ContinuousMap.id Y) (ContinuousMap.id Y) b b (MonoidHom.id _) :=
    ⟨ContinuousMap.id _,fun _ => rfl,fun _ _ => rfl⟩
  let u : C(DeckSpec.Space f b,IdSpace b) := G.map
  let d0 := Q.allRows
  obtain ⟨A',B',hA',hB',η,l',k',W',T',P',Q',e',j',m',⟨⟨L,hL,Lval,hm'⟩,_⟩,hd⟩ := ha
  obtain rfl := sameEmpty (emptySubcomplex_carrier (X := X)) hA'
  obtain rfl := sameEmpty (emptySubcomplex_carrier (X := Y)) hB'
  have hp := ((Covering.cw Y).2.2.2 b).2.1.1
  have rd := realizeEntries e' j' a m' L hL hm' hd
  obtain ⟨s,hs,ms⟩ := overMonomial P.allRows e' R hp
  obtain ⟨t,ht,mt⟩ := @overMonomial Y Y _ _ _ _ _ b T T' _ _ _ _ _ _ _ _ _ d0 j' J hp
  refine ⟨s,t,ms,mt,join (post t track) (realizeHomotopy P.allRows j'
    (@realizeComp X Y Y _ _ _ _ _ _ _ b W T _ _ _ _ _ _ _ _ _ _ P.allRows d0
      Y _ _ _ T' _ _ _ _ _ j' _ _ _ _ _ _ hc ht)
    (realizeComp P.allRows e' j' hs rd)
    ⟨⟨u.comp ContinuousMap.snd,fun _ => rfl,?_⟩,?_⟩ ?_)⟩
  · intro x
    change u x = L.map (R.map x)
    apply Subtype.ext
    rw [Lval]
    exact Prod.ext (last x) rfl
  · intro t x
    have hx := x.property
    change x.val ∈ P.abs.B.carrier at hx
    rw [P.abs.carrier] at hx
    simp at hx
  · intro r t x
    rw [P.abs.acts,Q'.acts]
    exact eqv r x
end Change



namespace Change
section
variable {X Y : TopCat.{0}} [CWStructure X] [CWStructure Y]
  (S : Subcomplex X) (W : Subcomplex Y) (f : C(X,Y))
open Set

lemma sk (n : ℤ) (x : S) :
    letI := subcomplexCWStructure S
    x ∈ skeleton S n ↔ x.val ∈ skeleton X n := by
  let := subcomplexCWStructure S
  simp only [skeleton,mem_iUnion]
  constructor
  · rintro ⟨m,e,c,z,h⟩
    exact ⟨m,e,c.val,z,congrArg Subtype.val h⟩
  · rintro ⟨m,e,c,h⟩
    have hc := P202.Topology.HomotopyExtension.selected_of_openCell_mem S c h x.property
    obtain ⟨z,hz⟩ := h
    exact ⟨m,e,⟨c,hc⟩,z,Subtype.ext hz⟩

theorem approximate (hs : BoundarySimple (X := X) (Y := Y) S W f) :
    letI := subcomplexCWStructure S
    letI := subcomplexCWStructure W
    ∃ (g : C(X,Y)) (H : f.Homotopy g) (a u : C(S,W)),
      IsCellular g ∧ IsCellular u ∧ SimpleSpec.simple a ∧ a.Homotopic u ∧
      (∀ x, (a x).val = f x.val) ∧ (∀ x, (u x).val = g x.val) ∧
      ∀ t x, x ∈ S.carrier → H (t,x) ∈ W.carrier := by
  let := subcomplexCWStructure S
  let := subcomplexCWStructure W
  obtain ⟨a,ha,sa⟩ := hs
  obtain ⟨u,hu,⟨K⟩⟩ := cellularApproximation (emptySubcomplex S) a
    (by intro n x hx; simpa using hx.1)
  let J : (f.comp (P202Specs.Topology.HomotopyExtension.subcomplexInclusion S)).Homotopy
      ((P202Specs.Topology.HomotopyExtension.subcomplexInclusion W).comp u) :=
    ⟨⟨fun z => (K z).val,continuous_subtype_val.comp K.continuous⟩,
      fun x => (congrArg Subtype.val (K.apply_zero x)).trans (ha x),
      fun x => congrArg Subtype.val (K.apply_one x)⟩
  obtain ⟨F,H,extH⟩ := cwHomotopyExtension X Y S f _ J
  have endH (x : S) : F x.val = (u x).val :=
    (H.apply_one x.val).symm.trans ((extH 1 x).trans (J.apply_one x))
  have cell : IsCellularOn F S := by
    intro n x hx
    let y : S := ⟨x,hx.1⟩
    rw [show F x = _ from endH y]
    exact (sk W _ _).mp (hu n ((sk S _ y).mpr hx.2))
  obtain ⟨g,hg,⟨L⟩⟩ := cellularApproximation S F cell
  refine ⟨g,H.trans L.toHomotopy,a,u,hg,hu,sa,⟨K.toHomotopy⟩,ha,
    fun x => (endH x).symm.trans (L.fst_eq_snd x.property),?_⟩
  intro t x hx
  let y : S := ⟨x,hx⟩
  rw [ContinuousMap.Homotopy.trans_apply]
  split
  · exact (extH _ y).symm ▸ (K (_,y)).property
  · exact ((L.eq_fst _ hx).trans (endH y)).symm ▸ (u y).property
end
end Change
namespace RowsPair
open Transport CategoryTheory JointTopology.CellChains JointTopology.CellComparison
open P202Specs.RelativeSingularChains JointTopology.CellQuotients
variable {X Y : TopCat.{0}} [CWStructure X] {f : C(X,Y)} {b : Y} {S : Subcomplex X}
  {ω : ∀ n, DiskOrientation.{0} n} [CWStructure (DeckSpec.Space f b)]
  (P : RowsPair S f b ω)

theorem inclusion : Set.MapsTo (CellularMap.id _).map P.abs.B.carrier P.rel.B.carrier := by
  rw [P.abs.carrier]
  intro x hx; simp at hx

theorem projection :
    ∃ q : SimpleMaps.Map P.full P.part,
      Realizes P.allRows P.relRows q (CellularMap.id _) P.inclusion ∧
      ∀ (n : ℕ) x j, q.app n x j = x (P.row n j) := by
  obtain ⟨q,hq⟩ := realize P.allRows P.relRows (CellularMap.id _) P.inclusion (fun _ _ => rfl)
  refine ⟨q,hq,fun n => ?_⟩
  let D : P.full.V n →ₗ[ℤ[Pi1 Y b]] P.part.V n := LinearMap.pi fun j => LinearMap.proj (P.row n j)
  suffices q.app n = D by rw [this]; exact fun _ _ => rfl
  apply (Pi.basisFun ℤ[Pi1 Y b] _).ext
  intro i
  rw [Pi.basisFun_apply]
  let c := P.allRows.index n i
  let k := P.abs.idx n ⟨c,P.lifts n c⟩
  let v := diskClass P.abs.B n k (ω n)
  have hv : coord P.allRows n v = Pi.single i 1 := by
    change readRows _ (P.abs.coord n v) = _
    rw [show P.abs.coord n v = Finsupp.single c 1 from P.abs.gen n c]
    exact readRows_single _ _
  rw [← hv,hq,hv]
  let L := layerPush P.abs.B P.rel.B (CellularMap.id _) P.inclusion n
  change readRows _ (P.rel.coord n (L v)) = _
  by_cases hc : c.val ∈ S.cells n
  · have z : L v = 0 := by
      let F := diskMap P.abs.B n k
      let G := onLayer P.abs.B P.rel.B (CellularMap.id _) P.inclusion n
      have h : ∀ x, (F ≫ G).map x ∈ (layer P.rel.B n).subspace := by
        intro x
        left
        rw [P.rel.carrier]
        change DeckSpec.projection f b (characteristic _ n k.val x.down) ∈ S.carrier
        unfold k
        rw [P.abs.chart,(P.lifts n c).property]
        exact CellularApproximation.selected_disk_mem S _ hc _
      let H := relativeHomologyFunctor ℤ ℤ (n:ℤ)
      change (H.map F ≫ H.map G) (ω n 1) = 0
      rw [← H.map_comp]
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (killed ℤ ℤ _ h n)) _
    rw [z,map_zero,map_zero]
    funext j
    have hj : P.row n j ≠ i := by
      intro he
      have hx : c = outside S n (P.relRows.index n j) := by
        unfold c
        rw [← he,row,Equiv.apply_symm_apply]
      rw [hx] at hc
      exact (P.relRows.index n j).property hc
    change 0 = (Pi.single i 1 : P.full.V n) (P.row n j)
    simp [hj]
  · let a : RelCell S n := ⟨c.val,hc⟩
    let d := P.rel.idx n ⟨a,restrictLifts S f b P.lifts n a⟩
    have hv' : L v = diskClass P.rel.B n d (ω n) := by
      apply DeckChains.push_disk
      intro x
      change characteristic _ n k.val x = characteristic _ n d.val x
      unfold k d
      rw [P.abs.chart,P.rel.chart]
      rfl
    rw [hv',show P.rel.coord n (diskClass P.rel.B n d (ω n)) = Finsupp.single a 1 from P.rel.gen n a]
    funext j
    have hj : P.row n j = i ↔ a = P.relRows.index n j := by
      rw [row,Equiv.symm_apply_eq,Subtype.ext_iff,Subtype.ext_iff]
      exact eq_comm
    change Finsupp.single a (1 : ℤ[Pi1 Y b]) (P.relRows.index n j) = (Pi.single i 1 : P.full.V n) (P.row n j)
    simp [Finsupp.single_apply,Pi.single_apply,hj]
end RowsPair

namespace RowsPair
open Transport
open private joinRows joinBasis from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
variable {X Y : TopCat.{0}} [CWStructure X] {f : C(X,Y)} {b : Y} {S : Subcomplex X}
  {ω : ∀ n, DiskOrientation.{0} n} [CWStructure (DeckSpec.Space f b)]
  (P : RowsPair S f b ω)

theorem sequence :
    ∃ (A : Chains (Pi1 Y b)) (s : Seq A P.full P.part),
      Realizes P.allRows P.relRows s.quot (CellularMap.id _) P.inclusion ∧
      ∀ (n : ℕ) x j, ((s.e n).symm x).2 j = x (P.row n j) := by
  obtain ⟨q,hq,h⟩ := P.projection
  let r : ∀ i : ℤ, Fin (P.part.r i) → Fin (P.full.r i)
    | .ofNat n => P.row n
    | .negSucc n => fun j => False.elim (by
      have := P.relRows.negative (.negSucc n) (by omega); have := j.isLt; omega)
  have ri (i) : Function.Injective (r i) := by
    cases i with
    | negSucc n =>
      intro j
      have := P.relRows.negative (.negSucc n) (by omega)
      have := j.isLt
      omega
    | ofNat n =>
      intro j k e
      apply (P.relRows.index n).injective
      have hval := congrArg Subtype.val ((P.allRows.index n).symm.injective e)
      exact Subtype.ext hval
  let a (i) := Fintype.card (↥(Set.range (r i))ᶜ)
  let σ (i) : Fin (a i) ⊕ Fin (P.part.r i) ≃ Fin (P.full.r i) :=
    (Equiv.sumComm _ _).trans ((Equiv.sumCongr (Equiv.ofInjective _ (ri i))
      (Fintype.equivFin _).symm).trans (Equiv.Set.sumCompl _))
  let E (i) := joinRows (G := Pi1 Y b) (σ i)
  have proj (i) x : ((E i).symm x).2 = q.app i x := by
    funext j
    cases i with
    | negSucc n =>
      have := P.relRows.negative (.negSucc n) (by omega)
      have := j.isLt
      omega
    | ofNat n =>
      exact (h n x j).symm
  let C : Kernel.Cut P.full := {
    a := a
    b := P.part.r
    e := E
    basis := fun i => ⟨σ i,joinBasis _⟩
    closed := by
      intro i x
      rw [proj,← q.comm,← proj,LinearEquiv.symm_apply_apply]
      exact map_zero _ }
  let s : Seq C.sub P.full P.part := {
    e := E
    basis := C.basis
    inc := C.sequence.inc
    proj := by
      intro i x y
      erw [proj,← q.comm,← proj,LinearEquiv.symm_apply_apply] }
  refine ⟨C.sub,s,fun n x => (proj n _).trans (hq n x),fun n x j => ?_⟩
  exact (congrFun (proj n x) j).trans (h n x j)
end RowsPair

namespace Change
open Transport
theorem restrictMap {G : Type} [Group G] {A B C D L M : Chains G}
    (s : Seq L A C) (t : Seq M B D) (r : Map A B) (p : Map C D)
    (h : ∀ i x, t.quot.app i (r.app i x) = p.app i (s.quot.app i x)) :
    ∃ c : Map L M, ∀ i x, r.app i (s.e i (x,0)) = t.e i (c.app i x,0) := by
  let u (i : ℤ) : L.V i →ₗ[ℤ[G]] M.V i :=
    LinearMap.fst _ _ _ ∘ₗ (t.e i).symm.toLinearMap ∘ₗ r.app i ∘ₗ
      (s.e i).toLinearMap ∘ₗ LinearMap.inl _ _ _
  have eq (i : ℤ) x : r.app i (s.e i (x,0)) = t.e i (u i x,0) := by
    apply (t.e i).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    refine Prod.ext ?_ ?_
    · rfl
    exact (h i _).trans (by simp [Seq.quot])
  refine ⟨⟨u,?_⟩,eq⟩
  intro i x
  have e := r.comm i (s.e (i+1) (x,0))
  rw [eq,t.inc,s.inc,eq] at e
  exact congrArg Prod.fst ((t.e i).injective e)
end Change

namespace Change
open Transport LiftArgument
open private rev from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftEquivalence

variable {X Y : TopCat.{0}} [CWStructure X] [CWStructure Y]
  (S : Subcomplex X) (W : Subcomplex Y) (f : C(X,Y)) (b : Y)

/-- Cellular version, with one equivariant lift on both chain complexes. -/
def CellularTriangles : Prop :=
  letI := subcomplexCWStructure S
  letI := subcomplexCWStructure W
  ∀ (g : C(X,Y)) (_ : IsCellular g) (a u : C(S,W)),
    IsCellular u → SimpleSpec.simple a → a.Homotopic u →
    (∀ x, (u x).val = g x.val) →
    ∀ {ω : ∀ n, DiskOrientation.{0} n}
    [CWStructure (DeckSpec.Space f b)] [CWStructure (IdSpace b)]
    (P : RowsPair S f b ω) (Q : RowsPair W (ContinuousMap.id Y) b ω)
    (G : CellularMap (DeckSpec.Space f b) (IdSpace b))
    (ha : Set.MapsTo G.map P.abs.B.carrier Q.abs.B.carrier)
    (hr : Set.MapsTo G.map P.rel.B.carrier Q.rel.B.carrier),
    (∀ x, (G.map x).val.1 = g x.val.1) →
    (∀ r x, G.map (move r x) = move r (G.map x)) →
    ∀ (r : Map P.full Q.full) (p : Map P.part Q.part),
    Realizes P.allRows Q.allRows r G ha → Realizes P.relRows Q.relRows p G hr →
    ∃ (L M : Chains (Pi1 Y b)) (s : Seq L P.full P.part) (t : Seq M Q.full Q.part)
      (c : Map L M), torsion c 0 ∧
      (∀ i x, r.app i (s.e i (x,0)) = t.e i (c.app i x,0)) ∧
      (∀ i x y, ((t.e i).symm (r.app i (s.e i (x,y)))).2 = p.app i y) ∧
      ∀ (n : ℕ) x j, ((s.e n).symm x).2 j = x (P.row n j)

/-- Simplicity of the restriction to the boundary, with the ambient group ring. -/
def BoundaryTorsion : Prop :=
  letI := subcomplexCWStructure S
  letI := subcomplexCWStructure W
  ∀ (g : C(X,Y)) (_ : IsCellular g) (a u : C(S,W)),
    IsCellular u → SimpleSpec.simple a → a.Homotopic u →
    (∀ x, (u x).val = g x.val) →
    ∀ {ω : ∀ n, DiskOrientation.{0} n}
    [CWStructure (DeckSpec.Space f b)] [CWStructure (IdSpace b)]
    (P : RowsPair S f b ω) (Q : RowsPair W (ContinuousMap.id Y) b ω)
    (G : CellularMap (DeckSpec.Space f b) (IdSpace b))
    (ha : Set.MapsTo G.map P.abs.B.carrier Q.abs.B.carrier),
    (∀ x, (G.map x).val.1 = g x.val.1) →
    (∀ r x, G.map (move r x) = move r (G.map x)) →
    ∀ (r : Map P.full Q.full), Realizes P.allRows Q.allRows r G ha →
    ∀ {L M : Chains (Pi1 Y b)} (s : Seq L P.full P.part) (t : Seq M Q.full Q.part)
      (c : Map L M),
      (∀ (n : ℕ) x j, ((s.e n).symm x).2 j = x (P.row n j)) →
      (∀ (n : ℕ) x j, ((t.e n).symm x).2 j = x (Q.row n j)) →
      (∀ i x, r.app i (s.e i (x,0)) = t.e i (c.app i x,0)) → torsion c 0

theorem cellular (h : BoundaryTorsion (X := X) (Y := Y) S W f b) :
    CellularTriangles (X := X) (Y := Y) S W f b := by
  intro g hg a u hu sa au ug ω _ _ P Q G ha hr habove moveG r p hr' hp
  obtain ⟨L,s,hs,es⟩ := P.sequence
  obtain ⟨M,t,ht,et⟩ := Q.sequence
  have comm (i : ℤ) x : t.quot.app i (r.app i x) = p.app i (s.quot.app i x) := by
    cases i with
    | negSucc n =>
      funext j
      have := Q.relRows.negative (.negSucc n) (by omega)
      have := j.isLt
      omega
    | ofNat n =>
      obtain ⟨z,rfl⟩ := (coord P.allRows n).surjective x
      exact (realizeComp P.allRows Q.allRows Q.relRows hr' ht n z).trans
        (realizeComp P.allRows P.relRows Q.relRows hs hp n z).symm
  obtain ⟨c,inc⟩ := restrictMap s t r p comm
  exact ⟨L,M,s,t,c,h g hg a u hu sa au ug P Q G ha habove moveG r hr' s t c es et inc,
    inc,fun i x y => (comm i _).trans (by simp [Seq.quot]),es⟩

theorem triangles [ConnectedSpace Y] (hs : BoundarySimple (X := X) (Y := Y) S W f)
    (h : CellularTriangles (X := X) (Y := Y) S W f b) :
    Triangles (X := X) (Y := Y) S W f b := by
  let := subcomplexCWStructure S
  let := subcomplexCWStructure W
  obtain ⟨g,H,a,u,hg,hu,sa,au,_,ug,pair⟩ := approximate (X := X) (Y := Y) S W f hs
  intro ω _ _ P Q r p lr lp
  obtain ⟨G,hG,c,last,eqv,hc,tr,pathG⟩ :=
    changeLift (X := X) (Y := Y) P.allRows Q.allRows lr hg H (by simp)
  obtain ⟨D,hD,d,_,_,hd,td,pathD⟩ :=
    changeLift (X := X) (Y := Y) P.relRows Q.relRows lp hg H pair
  have eq : D = G := by
    have cov := covering_to_library (Covering.pullCovering (ContinuousMap.id Y)
      ((Covering.cw Y).2.2.2 b).2.1.1)
    have E : D.map = G.map := by
      ext x : 1
      obtain ⟨v,hv,zv,ev⟩ := pathD x
      obtain ⟨w,hw,zw,ew⟩ := pathG x
      have eq' : (⇑v) = ⇑w := cov.eq_of_comp_eq v.continuous w.continuous
        (by funext t; exact (hv t).trans (hw t).symm) 0 (Subtype.ext (zv.trans zw.symm))
      exact ev.symm.trans ((congrFun eq' 1).trans ew)
    cases D
    cases G
    cases E
    rfl
  subst D
  obtain ⟨L,M,s,t,m,hm,i,j,l⟩ := h g hg a u hu sa au ug P Q G hG hD last eqv c d hc hd
  exact ⟨L,M,s,t,m,c,d,hm,tr,rev td,i,j,l⟩
end Change


namespace Blocks
open KernelBlockSum Transport
variable {G I : Type} [Group G] {C D : I → Chains G} {A B : Chains G}
  {p : ∀ i, Map (C i) A} (P : Partition p)

include P in
lemma test {n : ℤ} {J : Type} [AddCommGroup J] [Module ℤ[G] J]
    (a b : A.V n →ₗ[ℤ[G]] J) (h : ∀ i x, a ((p i).app n x) = b ((p i).app n x)) :
    a = b := by
  apply (Pi.basisFun ℤ[G] _).ext
  intro j
  obtain ⟨⟨i,k⟩,rfl⟩ := (P.idx n).surjective j
  have e := congrArg (fun y => unit (P.w n i k)⁻¹ • y) (h i (Pi.single k 1))
  have inv : unit (P.w n i k)⁻¹ * unit (P.w n i k) = 1 := by
    simpa only [inv_inv] using timesInv (P.w n i k)⁻¹
  simpa only [P.basis,map_smul,smul_smul,inv,one_smul,Pi.basisFun_apply] using e

def takeBlock (i : I) (n : ℤ) : A.V n →ₗ[ℤ[G]] (C i).V n :=
  LinearMap.pi fun j => (LinearMap.proj (P.idx n ⟨i,j⟩)).smulRight (unit (P.w n i j)⁻¹)

lemma take_self (i : I) (n : ℤ) x : takeBlock P i n ((p i).app n x) = x := by
  suffices (takeBlock P i n).comp ((p i).app n) = LinearMap.id by exact DFunLike.congr_fun this x
  apply (Pi.basisFun ℤ[G] _).ext
  intro j
  funext k
  by_cases e : j = k
  · subst k
    simp [P.basis,takeBlock,timesInv]
  · simp [P.basis,takeBlock,Ne.symm e]

lemma take_other {i k : I} (e : i ≠ k) (n : ℤ) x :
    takeBlock P i n ((p k).app n x) = 0 := by
  suffices (takeBlock P i n).comp ((p k).app n) = 0 by exact DFunLike.congr_fun this x
  apply (Pi.basisFun ℤ[G] _).ext
  intro j
  funext z
  simp [P.basis,takeBlock,e]

def project (i : I) : Map A (C i) := ⟨takeBlock P i,by
  intro n x
  refine DFunLike.congr_fun (test P (((C i).d n).comp (takeBlock P i (n+1)))
    ((takeBlock P i n).comp (A.d n)) ?_) x
  intro k y
  simp only [LinearMap.comp_apply,(p k).comm]
  by_cases e : i = k
  · subst k; rw [take_self,take_self]
  · rw [take_other P e,take_other P e,map_zero]⟩

include P in
theorem sumSimple [Finite I] {r : ∀ i, Map (D i) B} (R : Partition r)
    (h : ∀ i, Map (C i) (D i)) (hh : ∀ i, torsion (h i) 0)
    (c : Map A B) (comm : ∀ i n x, c.app n ((p i).app n x) = (r i).app n ((h i).app n x)) :
    torsion c 0 := by
  obtain ⟨U,V,a,b,l,m,u,hm,hl,hu,hmu⟩ := KernelBlockSum.assemble I (project P) r h hh
  have hu' : torsion u 0 := by
    apply KernelBlockSum.mono
    intro n
    refine ⟨(b n).symm.trans (R.idx n),fun j => R.w n ((b n).symm j).1 ((b n).symm j).2,?_⟩
    intro j
    obtain ⟨⟨i,k⟩,rfl⟩ := (b n).surjective j
    simp only [hu,R.basis,Equiv.trans_apply,Equiv.symm_apply_apply]
    erw [(b n).symm_apply_apply]
  have hl' : torsion l 0 := by
    apply KernelBlockSum.mono
    intro n
    refine ⟨(P.idx n).symm.trans (a n),fun j =>
      (P.w n ((P.idx n).symm j).1 ((P.idx n).symm j).2)⁻¹,?_⟩
    intro j
    obtain ⟨⟨i,k⟩,rfl⟩ := (P.idx n).surjective j
    funext z
    obtain ⟨⟨i',k'⟩,rfl⟩ := (a n).surjective z
    rw [hl,Equiv.trans_apply,Equiv.symm_apply_apply]
    by_cases e : (⟨i',k'⟩ : Σ i, Fin ((C i).r n)) = ⟨i,k⟩
    · cases e; simp [project,takeBlock]; erw [(P.idx n).symm_apply_apply]
    · simp [project,takeBlock,e]
  have eq : c = comp u (comp m l) := by
    suffices c.app = (comp u (comp m l)).app by
      cases c
      exact congrArg (fun x => x) (by congr)
    funext n
    apply test P
    intro i x
    suffices (c.app n).comp ((p i).app n) =
        ((comp u (comp m l)).app n).comp ((p i).app n) by exact DFunLike.congr_fun this x
    apply (Pi.basisFun ℤ[G] _).ext
    intro j
    have eqL : l.app n ((p i).app n (Pi.single j 1)) = Pi.single (a n ⟨i,j⟩) 1 := by
      funext z
      obtain ⟨⟨k,t⟩,rfl⟩ := (a n).surjective z
      rw [hl]
      by_cases e : k = i
      · subst k; simp [project,take_self,Pi.single_apply]
      · simp [project,take_other P e,e]
    simp only [Pi.basisFun_apply, LinearMap.comp_apply,comp,eqL,hmu,comm]
  rw [eq]
  exact simpleComp (simpleComp hl' hm) hu'
end Blocks

namespace Blocks
open HCover.Spec SubgroupCover P202.Topology.SubgroupCoverConstruction
open Path.Homotopic.Quotient Transport Set
variable {Z : Type} [TopologicalSpace Z] {b c : Z}

def shift (a : PathClass b c) (x : Total c) : Total b := mkClass ⊥ (a.trans x.2.out)

lemma shift_mk {z} (a : PathClass b c) (p : PathClass c z) :
    shift a (mkClass ⊥ p) = mkClass ⊥ (a.trans p) := by
  have eq : (Quotient.mk (classSetoid c ⊥ z) p).out = p :=
    HCover.class_injective (congrArg (Sigma.mk z) (Quotient.out_eq _))
  exact congrArg (fun q => mkClass ⊥ (a.trans q)) eq

lemma shift_cont (a : PathClass b c) : Continuous (shift a) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨z,p,U,hU,hz,rfl⟩
  suffices shift a ⁻¹' sheet ⊥ p U = sheet ⊥ (a.symm.trans p) U by
    rw [this]
    exact sheet_isOpen ⊥ _ hU hz
  ext x
  obtain ⟨⟨w,q⟩,rfl⟩ := (HCover.identification c).2 x
  change (∃ η : SourcePath z w, (∀ t, η t ∈ U) ∧
    mkClass ⊥ (p.trans (Path.Homotopic.Quotient.mk η)) = shift a (mkClass ⊥ q)) ↔
    ∃ η : SourcePath z w, (∀ t, η t ∈ U) ∧
    mkClass ⊥ ((a.symm.trans p).trans (Path.Homotopic.Quotient.mk η)) = mkClass ⊥ q
  apply exists_congr
  intro η
  rw [shift_mk,trans_assoc,HCover.class_injective.eq_iff,HCover.class_injective.eq_iff]
  apply and_congr_right
  intro _
  constructor
  · intro e; rw [e,← trans_assoc,symm_trans,refl_trans]
  · intro e; rw [← e,← trans_assoc,trans_symm,refl_trans]

theorem rebase {X : Type} [TopologicalSpace X] (p : C(X,Z)) (a : Path b c) :
    ∃ φ : Pi1 Z c →* Pi1 Z b, Nonempty (Over p p c b φ) := by
  let d := Path.Homotopic.Quotient.mk a
  refine ⟨(changeBasepoint a).toMonoidHom,⟨⟨⟨fun x => ⟨(x.val.1,shift d x.val.2),x.property⟩,
    (continuous_subtype_val.fst.prodMk
      ((shift_cont d).comp continuous_subtype_val.snd)).subtype_mk _⟩,fun _ => rfl,?_⟩⟩⟩
  intro g x
  apply Subtype.ext
  apply Prod.ext (by rfl)
  change shift d (prepend g x.val.2) = prepend (changeBasepoint a g) (shift d x.val.2)
  generalize x.val.2 = y
  obtain ⟨⟨w,q⟩,rfl⟩ := (HCover.identification c).2 y
  change shift d (prepend g (mkClass ⊥ q)) = prepend (changeBasepoint a g) (shift d (mkClass ⊥ q))
  rw [HCover.prependClass,shift_mk,shift_mk,HCover.prependClass]
  rw [changeBasepoint_pathClass]
  change _ = mkClass ⊥ (((d.trans (pathClass g)).trans d.symm).trans (d.trans q))
  rw [trans_assoc _ d.symm,← trans_assoc d.symm,symm_trans,refl_trans,trans_assoc]
end Blocks

namespace Blocks
open Transport
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CWStructure X] [CWStructure Y] [CWStructure Z] [ConnectedSpace Z]
  [ConnectedSpace X] [ConnectedSpace Y]
  [Finite (Σ n, Cell X n)] [Finite (Σ n, Cell Y n)]
  (f : ContinuousMap.HomotopyEquiv X Y) (hf : IsCellular f.toFun) (p : C(Y,Z))

include hf in
lemma vanishes (b : Z) (y : Y) (hs : SimpleSpec.torsion f.toFun y 0)
    {t : Wh (Pi1 Z b)}
    (ht : letI := Cells.cwStructure f.toFun hf
          SimpleSpec.relative (bottomSubcomplex f.toFun hf) (p.comp (retract f.toFun)) b t) :
    t = 0 := by
  let := Cells.cwStructure f.toFun hf
  let := (Covering.cw Z).2.1
  obtain ⟨_,_,a,ha⟩ := (cylinderProof f hf y).1
  have e := ((cylinderProof f hf y).2 a ha).2 0
  have zero := e.1.mpr (e.2.mpr hs)
  obtain ⟨φ,⟨T⟩⟩ := rebase (p.comp (retract f.toFun)) (PathConnectedSpace.somePath b (p y))
  obtain ⟨U⟩ := Transport.post (p := retract f.toFun) (b := y) p
  let V : Over (retract f.toFun) (p.comp (retract f.toFun)) y b (φ.comp (inducedAt p y)) :=
    ⟨T.map.comp U.map,fun x => (T.base _).trans (U.base x),by
      intro g x
      simp only [ContinuousMap.comp_apply,U.equiv,T.equiv,MonoidHom.comp_apply]⟩
  exact (relativeMap V ((Covering.cw Z).2.2.2 b).2.1.1 zero ht).symm.trans (map_zero _)

include hf in
theorem component (b : Z) (y : Y) (hs : SimpleSpec.torsion f.toFun y 0) :
    ∃ (ω : ∀ n, DiskOrientation.{0} n)
      (l : Choices (p.comp f.toFun) b (emptySubcomplex X))
      (k : Choices p b (emptySubcomplex Y))
      (_ : CWStructure (DeckSpec.Space (p.comp f.toFun) b)) (_ : CWStructure (DeckSpec.Space p b))
      (P : Frame (p.comp f.toFun) b (emptySubcomplex X) ω l)
      (Q : Frame p b (emptySubcomplex Y) ω k)
      (U V : Chains (Pi1 Z b)) (e : Enumeration P U) (d : Enumeration Q V)
      (a : Map U V) (F : CellularMap (DeckSpec.Space (p.comp f.toFun) b) (DeckSpec.Space p b))
      (m : Set.MapsTo F.map P.B.carrier Q.B.carrier),
      torsion a 0 ∧ Realizes e d a F m ∧ ∀ x, (F.map x).val = (f.toFun x.val.1,x.val.2) := by
  have cover := ((Covering.cw Z).2.2.2 b).2.1.1
  obtain ⟨ω,cone⟩ := DeckChains.coneCoordinates.{0}
  obtain ⟨W,l,⟨P⟩⟩ := frameExists (p.comp f.toFun) b (emptySubcomplex X) cover ω
  obtain ⟨T,k,⟨Q⟩⟩ := frameExists p b (emptySubcomplex Y) cover ω
  obtain ⟨U,⟨e⟩⟩ := enumerate P
  obtain ⟨V,⟨d⟩⟩ := enumerate Q
  obtain ⟨_,_,J,t,r,m,E₀,E,ind,_,_,_,_,ht,ht',hr,hz,hd⟩ :=
    cone f.toFun hf p b _ _ cover emptySubcomplex_carrier emptySubcomplex_carrier l k P Q
  obtain ⟨a,ha⟩ := enumerateMap e d m ind.2
  have equiv : Equivalence a := by
    obtain ⟨K,dim⟩ := Kernel.existsFiberProof a
    exact Kernel.ambientEquivalence f p b a ⟨dim,ω,l,k,W,T,P,Q,e,d,m,ind,ha⟩ hf
  obtain ⟨w,hw,_⟩ := chainExistenceProof a equiv
  have zero : w = 0 := by
    obtain ⟨C,c,L,H,h⟩ := hw
    let := Cells.cwStructure f.toFun hf
    apply vanishes f hf p b y hs
    exact ⟨C,conePresents e d J m a ha t r E₀ E ht ht' hr hz hd c,L,H,h⟩
  obtain ⟨⟨F,hF,vF,hF'⟩,_⟩ := ind
  exact ⟨ω,l,k,W,T,P,Q,U,V,e,d,a,F,hF,zero ▸ hw,realizeEntries e d a m F hF hF' ha,vF⟩
end Blocks

namespace Blocks
open Transport HCover.Spec SubgroupCover
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure Y] [ConnectedSpace Y] {f g : C(X,Y)} {b : Y}

theorem inverse (F : Over f g b b (MonoidHom.id _)) :
    ∃ D : Over g f b b (MonoidHom.id _), ∀ z, F.map (D.map z) = z := by
  let := (Covering.cw Y).2.1
  have hp := ((Covering.cw Y).2.2.2 b).2.1.1
  have bij : Function.Bijective F.map := by
    constructor
    · intro x y e
      have ex : x.val.1 = y.val.1 :=
        (F.base x).symm.trans ((congrArg (fun z => z.val.1) e).trans (F.base y))
      obtain ⟨r,hr,_⟩ := HCover.simplyTransitive x.val.2 y.val.2
        (x.property.symm.trans ((congrArg f ex).trans y.property))
      have hy : move r x = y := Subtype.ext (Prod.ext ex hr)
      have h : move r (F.map x) = F.map x := (F.equiv r x).symm.trans (hy ▸ e.symm)
      have er := (HCover.simplyTransitive (F.map x).val.2 (F.map x).val.2 rfl).unique
        (show prepend r _ = _ from congrArg (fun z => z.val.2) h) (HCover.prepend_one _)
      rw [er] at hy
      have eq : move (1 : Pi1 Y b) x = x := Subtype.ext (Prod.ext rfl (HCover.prepend_one _))
      rw [eq] at hy
      exact hy
    · intro z
      let a := PathConnectedSpace.somePath b (f z.val.1)
      let x : DeckSpec.Space f b :=
        ⟨(z.val.1,mkClass ⊥ (Path.Homotopic.Quotient.mk a)),rfl⟩
      obtain ⟨r,hr,_⟩ := HCover.simplyTransitive (F.map x).val.2 z.val.2
        ((F.map x).property.symm.trans ((congrArg g (F.base x)).trans z.property))
      exact ⟨move r x,(F.equiv _ _).trans (Subtype.ext (Prod.ext (F.base x) hr))⟩
  have localF : IsLocalHomeomorph F.map := by
    apply IsLocalHomeomorph.of_comp (g := DeckSpec.projection g b) _
      (covering_to_library (Covering.pullCovering g hp)).isLocalHomeomorph F.map.continuous
    rw [show DeckSpec.projection g b ∘ F.map = DeckSpec.projection f b from funext F.base]
    exact (covering_to_library (Covering.pullCovering f hp)).isLocalHomeomorph
  let E := Equiv.ofBijective F.map bij
  let D : C(DeckSpec.Space g b,DeckSpec.Space f b) :=
    ⟨E.symm, E.continuous_symm_iff.2 localF.isOpenMap⟩
  have right (z) : F.map (D z) = z := E.apply_symm_apply z
  refine ⟨⟨D,fun z => (F.base _).symm.trans (congrArg (fun x => x.val.1) (right z)),?_⟩,right⟩
  intro r z
  apply bij.1
  rw [right,F.equiv,right]
  rfl
end Blocks


namespace Blocks
open Transport JointTopology.CellChains JointTopology.CellComparison
open private orient from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftRealization
section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CWStructure X] [CWStructure Y] [CWStructure Z] [ConnectedSpace Z]
  {f : C(X,Z)} {g : C(Y,Z)} {b : Z}
  [CWStructure (DeckSpec.Space f b)] [CWStructure (DeckSpec.Space g b)]
  {ω η : ∀ n, DiskOrientation.{0} n}
  {l : Choices f b (emptySubcomplex X)} {k : Choices g b (emptySubcomplex Y)}
  {P : Frame f b (emptySubcomplex X) ω l} {Q : Frame g b (emptySubcomplex Y) η k}
  {U V : Chains (Pi1 Z b)} (e : Enumeration P U) (d : Enumeration Q V)
  {F : CellularMap (DeckSpec.Space f b) (DeckSpec.Space g b)}
  {h : Set.MapsTo F.map P.B.carrier Q.B.carrier} {a : Map U V}

lemma diskRead (ha : Realizes e d a F h) (n : ℕ) (i : Fin (U.r n)) (j : Fin (V.r n))
    (base : ∀ z, (F.map ((l n (e.index n i)).val z)).val.1 =
      characteristic Y n (d.index n j).val z) :
    ∃ w : Weight (Pi1 Z b), a.app n (Pi.single i 1) = unit w • Pi.single j 1 := by
  let m : DeckSpec.Lift g b (d.index n j).val :=
    ⟨F.map.comp (l n (e.index n i)).val,base⟩
  obtain ⟨r,hr⟩ := (DeckChains.translate_bijective ((Covering.cw Z).2.2.2 b).2.1.1
    (k n (d.index n j))).surjective m
  obtain ⟨s,hs⟩ := orient (ω n) (η n)
  refine ⟨(s,r),?_⟩
  let A := P.idx n ⟨e.index n i,l n (e.index n i)⟩
  let B := Q.idx n ⟨d.index n j,k n (d.index n j)⟩
  let C := Q.idx n ⟨d.index n j,m⟩
  have readA : coord e n (diskClass P.B n A (ω n)) = Pi.single i 1 := by
    change readRows _ (P.coord n _) = _
    erw [P.gen,readRows_single]
  have readB : Q.coord n (diskClass Q.B n B (η n)) = Finsupp.single (d.index n j) 1 :=
    Q.gen n _
  have pushA : layerPush P.B Q.B F h n (diskClass P.B n A (ω n)) =
      diskClass Q.B n C (ω n) := by
    apply DeckChains.push_disk
    intro z
    unfold A C
    rw [P.chart,Q.chart]
    rfl
  have pushB : leftC Q.action r n (diskClass Q.B n B (η n)) =
      diskClass Q.B n C (η n) := by
    apply DeckChains.push_disk
    intro z
    unfold B C
    rw [Q.chart,Q.chart,Q.acts]
    exact congrArg (fun L : DeckSpec.Lift g b (d.index n j).val => L.val z) hr
  have swap : diskClass Q.B n C (ω n) = (s:ℤ) • diskClass Q.B n C (η n) := by
    unfold diskClass
    rw [hs,map_zsmul]
  rw [← readA,ha,pushA,swap,← pushB]
  change readRows _ (Q.coord n _) = _
  rw [map_zsmul,Q.equivariant,readB,map_zsmul,map_smul,readRows_single,← smul_assoc]
  simp [unit,MonoidAlgebra.smul_single]
end
end Blocks

namespace Blocks
open Transport
variable {X Y : TopCat.{0}} [CWStructure X] {f : C(X,Y)} {b : Y} {S : Subcomplex X}
  {ω : ∀ n, DiskOrientation.{0} n} [CWStructure (DeckSpec.Space f b)]
  (P : RowsPair S f b ω) {L : Chains (Pi1 Y b)} (s : Seq L P.full P.part)
  (hs : ∀ (n : ℕ) x j, ((s.e n).symm x).2 j = x (P.row n j))

def incl {G : Type} [Group G] {A B C : Chains G} (s : Seq A B C) : Map A B :=
  ⟨fun i => (s.e i).toLinearMap ∘ₗ LinearMap.inl _ _ _,s.inc⟩

lemma incl_inj {G : Type} [Group G] {A B C : Chains G} (s : Seq A B C) (i : ℤ) :
    Function.Injective ((incl s).app i) := by
  intro x y e
  exact congrArg Prod.fst ((s.e i).injective e)

lemma neg (i : ℤ) (hi : i < 0) (j : Fin (L.r i)) (S' : Seq L P.full P.part) : False := by
  obtain ⟨e,_⟩ := S'.basis i
  have := (e (.inl j)).isLt
  have := P.allRows.negative i hi
  omega

include hs in
theorem indexing (n : ℕ) :
    ∃ e : Fin (L.r n) ≃ ↥(S.cells n), ∀ j, (incl s).app n (Pi.single j 1) =
      Pi.single ((P.allRows.index n).symm ⟨(e j).val,by simp [emptySubcomplex]⟩) 1 := by
  obtain ⟨σ,left,right⟩ := s.basis n
  have skip (j) : σ (.inr j) = P.row n j := by
    have e := hs n (s.e n (0,Pi.single j 1)) j
    rw [LinearEquiv.symm_apply_apply,right] at e
    by_contra h
    simp [Ne.symm h] at e
  let a (j) := (P.allRows.index n (σ (.inl j))).val
  have mem (j) : a j ∈ S.cells n := by
    by_contra h
    let k := (P.relRows.index n).symm ⟨a j,h⟩
    have e : σ (.inr k) = σ (.inl j) := by
      rw [skip,RowsPair.row,Equiv.symm_apply_eq]
      apply Subtype.ext
      unfold k
      rw [Equiv.apply_symm_apply]
    cases σ.injective e
  let u := fun j => (⟨a j,mem j⟩ : S.cells n)
  have bij : Function.Bijective u := by
    constructor
    · intro j k e
      exact Sum.inl.inj (σ.injective ((P.allRows.index n).injective
        (Subtype.ext (congrArg (fun z : S.cells n => z.val) e))))
    · intro z
      obtain ⟨i,hi⟩ := (P.allRows.index n).surjective ⟨z.val,by simp [emptySubcomplex]⟩
      obtain ⟨j,rfl⟩ := σ.surjective i
      cases j with
      | inl j => exact ⟨j,Subtype.ext (congrArg (fun x : RelCell (emptySubcomplex X) n => x.val) hi)⟩
      | inr j =>
        rw [skip,RowsPair.row,Equiv.apply_symm_apply] at hi
        exact False.elim ((P.relRows.index n j).property
          ((show (P.relRows.index n j).val = z.val from congrArg Subtype.val hi).symm ▸ z.property))
  refine ⟨Equiv.ofBijective u bij,fun j => ?_⟩
  change s.e n _ = Pi.single ((P.allRows.index n).symm (P.allRows.index n (σ (.inl j)))) 1
  rw [Equiv.symm_apply_apply]
  exact left j
end Blocks

namespace Blocks
open KernelBlockSum Transport
variable {G I : Type} [Group G] {A L B : Chains G} {C : I → Chains G}

lemma factor (s : Seq L A B) (F : ∀ i, Map (C i) A)
    (e : ∀ n, (Σ i, Fin ((C i).r n)) ≃ Fin (L.r n))
    (h : ∀ n i j, ∃ w : Weight G, (F i).app n (Pi.single j 1) =
      (incl s).app n (unit w • Pi.single (e n ⟨i,j⟩) 1)) :
    ∃ p : ∀ i, Map (C i) L, Nonempty (Partition p) ∧
      ∀ i n x, (incl s).app n ((p i).app n x) = (F i).app n x := by
  choose w hw using h
  let q (i : I) (n : ℤ) : (C i).V n →ₗ[ℤ[G]] L.V n :=
    LinearMap.fst _ _ _ ∘ₗ (s.e n).symm.toLinearMap ∘ₗ (F i).app n
  have basis (n i j) : q i n (Pi.single j 1) = unit (w n i j) • Pi.single (e n ⟨i,j⟩) 1 := by
    simp [q,hw,incl]
  have eq (i n x) : (incl s).app n (q i n x) = (F i).app n x := by
    suffices ((incl s).app n).comp (q i n) = (F i).app n by exact DFunLike.congr_fun this x
    apply (Pi.basisFun ℤ[G] _).ext
    intro j
    rw [Pi.basisFun_apply,LinearMap.comp_apply,basis,hw]
  refine ⟨fun i => ⟨q i,?_⟩,⟨⟨e,w,basis⟩⟩,eq⟩
  intro n x
  apply incl_inj s
  rw [← (incl s).comm,eq,eq,(F i).comm]

variable {X Y : TopCat.{0}} [CWStructure X] {f : C(X,Y)} {b : Y} {S : Subcomplex X}
  {ω : ∀ n, DiskOrientation.{0} n} [CWStructure (DeckSpec.Space f b)]
  (P : RowsPair S f b ω) {U : Chains (Pi1 Y b)} (s : Seq U P.full P.part)
  (hs : ∀ (n : ℕ) x j, ((s.e n).symm x).2 j = x (P.row n j))

include hs in
lemma splitBlocks {D : I → Chains (Pi1 Y b)} (F : ∀ i, Map (D i) P.full)
    (negD : ∀ i n, n < 0 → (D i).r n = 0)
    (δ : ∀ n : ℕ, (Σ i, Fin ((D i).r n)) ≃ ↥(S.cells n))
    (h : ∀ (n : ℕ) i j, ∃ w : Weight (Pi1 Y b), (F i).app n (Pi.single j 1) =
      unit w • Pi.single ((P.allRows.index n).symm ⟨(δ n ⟨i,j⟩).val,by simp [emptySubcomplex]⟩) 1) :
    ∃ p : ∀ i, Map (D i) U, Nonempty (Partition p) ∧
      ∀ i n x, (incl s).app n ((p i).app n x) = (F i).app n x := by
  choose idx hidx using indexing P s hs
  have none (n : ℕ) (i : I) (j : Fin ((D i).r (.negSucc n))) : False := by
    have := negD i (.negSucc n) (by omega)
    have := j.isLt
    omega
  let e : ∀ n : ℤ, (Σ i, Fin ((D i).r n)) ≃ Fin (U.r n)
    | .ofNat n => (δ n).trans (idx n).symm
    | .negSucc n => ⟨fun z => (none n z.1 z.2).elim,fun j => (neg P _ (by omega) j s).elim,
        fun z => (none n z.1 z.2).elim,fun j => (neg P _ (by omega) j s).elim⟩
  apply factor s F e
  rintro (n|n) i j
  · obtain ⟨w,hw⟩ := h n i j
    refine ⟨w,?_⟩
    change (F i).app (↑n) _ = (incl s).app (↑n) (unit w • Pi.single ((idx n).symm (δ n ⟨i,j⟩)) 1)
    rw [hw,map_smul,hidx,Equiv.apply_symm_apply]
  · exact (none n i j).elim
end Blocks

namespace Blocks
open Transport
section
variable {X Y Z : TopCat.{0}} [CWStructure X] [CWStructure Y]

structure Table (f : C(X,Z)) (b : Z) where
  ω : ∀ n, DiskOrientation.{0} n
  l : Choices f b (emptySubcomplex X)
  W : CWStructure (DeckSpec.Space f b)
  P : letI := W; Frame f b (emptySubcomplex X) ω l
  U : Chains (Pi1 Z b)
  e : letI := W; Enumeration P U

def chart (u : C(X,Y)) (p : C(Y,Z)) (b : Z) :=
  ∃ (C : Table (X := X) (Z := Z) (p.comp u) b) (D : Table (X := Y) (Z := Z) p b),
    letI := C.W
    letI := D.W
    ∃ (a : Map C.U D.U)
      (F : CellularMap (DeckSpec.Space (p.comp u) b) (DeckSpec.Space p b))
      (m : Set.MapsTo F.map C.P.B.carrier D.P.B.carrier),
      torsion a 0 ∧ Realizes C.e D.e a F m ∧ ∀ x, (F.map x).val = (u x.val.1,x.val.2)

open P202Specs.Topology.HomotopyExtension
variable [CWStructure Z] [ConnectedSpace Z]
open scoped unitInterval
lemma pieces (p : C(Y,Z)) (b : Z) (a u : C(X,Y)) (sa : SimpleSpec.simple a)
    (hu : IsCellular u) (H : a.Homotopic u) :
    ∃ (J : Type) (_ : Fintype J) (A : J → Subcomplex X) (B : J → Subcomplex Y),
      (∀ x : X, ∃! i, x ∈ (A i).carrier) ∧ (∀ y : Y, ∃! i, y ∈ (B i).carrier) ∧
      ∀ i, letI := subcomplexCWStructure (A i)
           letI := subcomplexCWStructure (B i)
           ∃ v : C(A i,B i), (∀ x, (v x).val = u x.val) ∧
             chart (X := TopCat.of (A i)) (Y := TopCat.of (B i)) (Z := Z)
               v (p.comp (subcomplexInclusion (B i))) b := by
  obtain ⟨J,fin,y,hy⟩ := KernelDuality.Faces.representatives sa.2.1
  choose A B hb ha r using fun i => sa.2.2.2 (y i)
  refine ⟨J,fin,A,B,?_,?_,?_⟩
  · intro x; simp only [ha,hb,Set.mem_preimage]; exact hy _
  · intro z; simp only [hb]; exact hy _
  intro i
  let := subcomplexCWStructure (A i)
  let := subcomplexCWStructure (B i)
  obtain ⟨w,d,hw,tw⟩ := r i
  obtain ⟨K⟩ := H
  have mem (t : I) (x : A i) : K (t,x.val) ∈ (B i).carrier := by
    let path : C(I,Y) := ⟨fun s => K (s,x.val),by fun_prop⟩
    have h := path.continuous.mapsTo_connectedComponent 0
      (show t ∈ connectedComponent (0 : I) by simp [PreconnectedSpace.connectedComponent_eq_univ])
    rw [show path 0 = a x.val from K.apply_zero _] at h
    have hx : a x.val ∈ (B i).carrier := (hw x) ▸ (w x).property
    rw [hb] at hx
    rw [hb,connectedComponent_eq hx]
    exact h
  let v : C(A i,B i) := ⟨fun x => ⟨u x.val,K.apply_one x.val ▸ mem 1 x⟩,by fun_prop⟩
  have wv : w.Homotopic v :=
    ⟨⟨⟨fun z => ⟨K (z.1,z.2.val),mem _ _⟩,by fun_prop⟩,
      fun x => Subtype.ext ((K.apply_zero _).trans (hw x).symm),fun x => Subtype.ext (K.apply_one _)⟩⟩
  have tv := (invarianceProof w v wv d 0).mp tw
  have hv : IsCellular v := by
    intro n x hx
    exact (Change.sk (X := Y) (B i) _ _).mpr (hu n ((Change.sk (X := X) (A i) _ _).mp hx))
  refine ⟨v,fun _ => rfl,?_⟩
  let := tv.1
  let := tv.2.1
  let := tv.2.2.1
  let := tv.2.2.2.1
  obtain ⟨e,he⟩ := tv.2.2.2.2.1
  let e' := Transport.replace e (show e.toFun.Homotopic v by rw [he])
  obtain ⟨ω,l,k,W,T,P,Q,U,V,m,n,c,F,h,t,j,z⟩ :=
    component e' hv (p.comp (subcomplexInclusion (B i))) b d tv
  exact ⟨⟨ω,l,W,P,U,m⟩,⟨ω,k,T,Q,V,n⟩,c,F,h,t,j,z⟩
end
end Blocks

theorem lowerOfSquare {X Y : TopCat.{0}} [CWStructure X] [CWStructure Y] [ConnectedSpace Y]
    [Finite (Σ n, Cell X n)] [Finite (Σ n, Cell Y n)]
    {f : C(X,Y)} {b : Y} {k : ℕ} (hk : 3 ≤ k)
    (hc : HRel.Spec.relativeConnected k (Set.range (bottom f)))
    (sq : ReplacementSquare X Y f b) : Lower k f b := by
  obtain ⟨g,hg,H,C,D,K,a,ha,⟨u⟩,lo⟩ := cellularReplacement f b k hk hc
  intro ω _ _ S W P Q r R l lr
  obtain ⟨s,t,hs,ht,h⟩ := sq P Q r lr g hg H a ha
  exact belowSquare l u s t (rowBijective hs) (rowBijective ht) h lo

private theorem degreeCast {X Y : TopCat.{0}} {A B : Set X} {W : Set Y} {n : ℕ}
    {f : C(X,Y)} {z : PDSpec.H A n} {w : PDSpec.H W n} (h : A = B)
    (hf : PDSpec.pairDegreeOne (TopCat.ofHom f) z w) :
    PDSpec.pairDegreeOne (B := W) (A := B) (TopCat.ofHom f) (h ▸ z) w := by
  subst B
  exact hf

theorem fromGeometricComparisons {Y : TopCat.{0}} [CWStructure Y] [ConnectedSpace Y]
    (W : Subcomplex Y) (k : ℕ) (hk : 3 ≤ k) (w : PDSpec.H W.carrier (2*k))
    (p : NormalMapSpec.PairMap W.carrier (2*k) w) (hW : simplePair W (2*k) w)
    (hc : HRel.Spec.relativeConnected k (Set.range (bottom p.rep.f)))
    (P : SimpleSpec.SmoothPair p.rep.M (bd p.rep.M)) (b : Y)
    (hb : letI := P.cw
          BoundarySimple (X := space p.rep.M) (Y := Y) P.sub W p.rep.f)
    (tri : letI := P.cw
           Change.BoundaryTorsion (X := space p.rep.M) (Y := Y) P.sub W p.rep.f b) :
    letI := P.cw
    ModelResult (X := space p.rep.M) (Y := Y) P.sub k (P.carrier.symm ▸ p.rep.z) W p.rep.f b := by
  let := P.cw
  have hS := sourceSimple p.rep (localSimplex _ (by omega)) P
  let := hS.1.1
  let := hW.1.1
  exact assemble k _ w hS hW (degreeCast P.carrier.symm p.degree)
    (Change.triangles (X := space p.rep.M) (Y := Y) P.sub W p.rep.f b hb
      (Change.cellular (X := space p.rep.M) (Y := Y) P.sub W p.rep.f b tri))
    (lowerOfSquare hk hc (Change.replacementSquare (space p.rep.M) Y p.rep.f b)) KernelDuality.geometric KernelDuality.kernelCap
    (SmoothPD.Adjoint.dualExists _)


namespace Blocks
open Transport KernelBlockSum CylinderTracks
open private skeletal from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks
attribute [local instance] subcomplexCWStructure
section
variable {X Y : TopCat.{0}} [CWStructure X] [CWStructure Y] [ConnectedSpace Y]
  {S : Subcomplex X} {f g : C(X,Y)} {b : Y} {J : Type}
  {ω : ∀ n, DiskOrientation.{0} n} [CWStructure (DeckSpec.Space f b)]
  (P : RowsPair S f b ω) {L : Chains (Pi1 Y b)} (s : Seq L P.full P.part)
  (hs : ∀ (n : ℕ) x j, ((s.e n).symm x).2 j = x (P.row n j))
  (A : J → Subcomplex S) (ha : ∀ x : S, ∃! i, x ∈ (A i).carrier)
  (p : ∀ i, C(A i,Y)) (hp : ∀ i (x : A i), p i x = g x.val.val)
  (C : ∀ i, Table (X := TopCat.of (A i)) (Z := Y) (p i) b)

include ha in
omit [CWStructure Y] [ConnectedSpace Y] in
lemma indices (n : ℕ) :
    ∃ δ : (Σ i, Fin ((C i).U.r n)) ≃ ↥(S.cells n),
    ∀ i j, letI := (C i).W
           (δ ⟨i,j⟩).val = (((C i).e.index n j).val.val).val := by
  let z : OpenDisk n := ⟨0,Metric.mem_ball_self zero_lt_one⟩
  have part (c : Cell S n) : ∃! i, c ∈ (A i).cells n := by
    simp only [DeckChains.cell_mem _ _ z]
    exact ha _
  let l (i) : Fin ((C i).U.r n) ≃ ↥((A i).cells n) := by
    let := (C i).W
    exact ((C i).e.index n).trans
      ⟨fun c => c.val,fun c => ⟨c,by simp [emptySubcomplex]⟩,fun _ => rfl,fun _ => rfl⟩
  let u : (Σ i, ↥((A i).cells n)) → Cell S n := fun t => t.2.val
  have bij : Function.Bijective u := by
    constructor
    · rintro ⟨i,v⟩ ⟨j,w⟩ e
      change v.val = w.val at e
      have eq := (part w.val).unique (show w.val ∈ (A i).cells n from e ▸ v.property) w.property
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext e)
    · intro c
      obtain ⟨i,hi,_⟩ := part c
      exact ⟨⟨i,⟨c,hi⟩⟩,rfl⟩
  exact ⟨(Equiv.sigmaCongrRight l).trans (Equiv.ofBijective u bij),fun _ _ => rfl⟩

include hs ha hp in
lemma family (D : Over g f b b (MonoidHom.id _)) :
    ∃ j : ∀ i, Map (C i).U L, Nonempty (Partition j) ∧
    ∀ i, letI := (C i).W
         ∃ (E : CellularMap (DeckSpec.Space (p i) b) (DeckSpec.Space f b))
           (h : Set.MapsTo E.map (C i).P.B.carrier P.abs.B.carrier),
           Realizes (C i).e P.allRows (comp (incl s) (j i)) E h ∧
           ∀ x, E.map x = D.map ⟨(x.val.1.val.val,x.val.2),(hp i _).symm.trans x.property⟩ := by
  let (i : J) : CWStructure (DeckSpec.Space (p i) b) := (C i).W
  let K (i : J) : C(DeckSpec.Space (p i) b,DeckSpec.Space g b) :=
    ⟨fun x => ⟨(x.val.1.val.val,x.val.2),(hp i _).symm.trans x.property⟩,by fun_prop⟩
  let E (i) : CellularMap (DeckSpec.Space (p i) b) (DeckSpec.Space f b) :=
    ⟨D.map.comp (K i),by
      intro n x hx
      apply (skeletal P.abs n _).mpr
      rw [ContinuousMap.comp_apply,D.base]
      have h := (skeletal (C i).P n _).mp hx
      obtain ⟨m,hm,hc⟩ := Set.mem_iUnion₂.mp h
      obtain ⟨c,z,hz⟩ := Set.mem_iUnion.mp hc
      exact Set.mem_iUnion₂.mpr ⟨m,hm,Set.mem_iUnion.mpr ⟨c.val.val,z,
        congrArg (fun a : A i => a.val.val) hz⟩⟩⟩
  have hE (i) : Set.MapsTo (E i).map (C i).P.B.carrier P.abs.B.carrier := by
    rw [(C i).P.carrier]
    intro _ h; simp at h
  choose F hF using fun i => realize (C i).e P.allRows (E i) (hE i) (fun r x => D.equiv r (K i x))
  choose δ hδ using fun n => indices A ha p C n
  have w (n : ℕ) i j : ∃ w : Weight (Pi1 Y b), (F i).app n (Pi.single j 1) =
      unit w • Pi.single ((P.allRows.index n).symm ⟨(δ n ⟨i,j⟩).val,by simp [emptySubcomplex]⟩) 1 := by
    apply diskRead (C i).e P.allRows (hF i)
    intro z
    rw [Equiv.apply_symm_apply]
    change (D.map (K i _)).val.1 = _
    rw [D.base]
    change ((DeckSpec.projection (p i) b (((C i).l n ((C i).e.index n j)).val z)).val.val) =
      characteristic X n (δ n ⟨i,j⟩).val z
    rw [((C i).l n _).property,hδ]
    rfl
  obtain ⟨j,bj,hj⟩ := splitBlocks P s hs F (fun i => (C i).e.negative) δ w
  refine ⟨j,bj,fun i => ⟨E i,hE i,?_,fun x => rfl⟩⟩
  intro n z
  exact (hj i n _).trans (hF i n z)
end
end Blocks

namespace Blocks
open Transport
open P202Specs.Topology.HomotopyExtension
attribute [local instance] subcomplexCWStructure

theorem boundary {X Y : TopCat.{0}} [CWStructure X] [CWStructure Y] [ConnectedSpace Y]
    (S : Subcomplex X) (W : Subcomplex Y) (f : C(X,Y)) (b : Y) :
    Change.BoundaryTorsion (X := X) (Y := Y) S W f b := by
  intro g hg a u hu sa au ug ω _ _ P Q G ha above equiv r hr L M s t c es et inc
  let R : Over f g b b (MonoidHom.id _) :=
    ⟨⟨fun x => ⟨(x.val.1,(G.map x).val.2),(above x).symm.trans (G.map x).property⟩,
      by fun_prop⟩,fun _ => rfl,fun v x => Subtype.ext
        (Prod.ext rfl (congrArg (fun y : IdSpace b => y.val.2) (equiv v x)))⟩
  obtain ⟨D,hd⟩ := inverse R
  let T : Over (ContinuousMap.id Y) (ContinuousMap.id Y) b b (MonoidHom.id _) :=
    ⟨ContinuousMap.id _,fun _ => rfl,fun _ _ => rfl⟩
  obtain ⟨J,fin,A,B,hA,hB,pieces'⟩ := pieces (X := TopCat.of S) (Y := TopCat.of W)
    (Z := Y) (subcomplexInclusion W) b a u sa hu au
  choose v hv data using pieces'
  unfold chart at data
  choose U V rest using data
  let q (i : J) := (subcomplexInclusion W).comp (subcomplexInclusion (B i))
  let p (i : J) := (q i).comp (v i)
  have hp (i) (x : A i) : p i x = g x.val.val :=
    (congrArg Subtype.val (hv i x)).trans (ug x.val)
  obtain ⟨j,⟨bj⟩,hj⟩ := family (X := X) (Y := Y) P s es A hA p hp U D
  obtain ⟨l,⟨bl⟩,hl⟩ := family (X := Y) (Y := Y) Q t et B hB q (fun _ _ => rfl) V T
  let (i : J) : CWStructure (DeckSpec.Space (p i) b) := (U i).W
  let (i : J) : CWStructure (DeckSpec.Space (q i) b) := (V i).W
  choose m F hF hm real val using rest
  apply sumSimple bj bl m hm c
  intro i n x
  apply incl_inj t
  change t.e n (c.app n ((j i).app n x),0) = _
  rw [← inc]
  obtain ⟨E,e,he,eVal⟩ := hj i
  obtain ⟨K,k,hk,kVal⟩ := hl i
  have same (z) : G.map (E.map z) = K.map ((F i).map z) := by
    rw [eVal,kVal]
    let w : DeckSpec.Space g b := ⟨(z.val.1.val.val,z.val.2),(hp i _).symm.trans z.property⟩
    apply Subtype.ext
    change (G.map (D.map w)).val =
      (((F i).map z).val.1.val.val,((F i).map z).val.2)
    rw [val]
    exact Prod.ext ((above _).trans ((congrArg g (D.base w)).trans (hp i _).symm))
      (congrArg (fun x => x.val.2) (hd w))
  have eq : G.comp E = K.comp (F i) := by
    have ext {A B : CellularMap (DeckSpec.Space (p i) b) (IdSpace b)}
        (he : A.map = B.map) : A = B := by cases A; cases B; cases he; rfl
    exact ext (ContinuousMap.ext same)
  cases n with
  | negSucc n =>
    funext z
    have := Q.allRows.negative (Int.negSucc n) (by omega)
    have := z.isLt
    omega
  | ofNat n =>
    obtain ⟨z,rfl⟩ := (coord (U i).e n).surjective x
    have left := realizeComp (U i).e P.allRows Q.allRows he hr n z
    have right := realizeComp (U i).e (V i).e Q.allRows (real i) hk n z
    refine left.trans (Eq.trans ?_ right.symm)
    congr 4
end Blocks

theorem simpleBasedMiddle : Statement := by
  intro Y _ _ W k hk w p hW hc P h b
  exact fromGeometricComparisons W k hk w p hW hc P b h
    (by
      let := P.cw
      exact Blocks.boundary (X := NormalMapSpec.space p.rep.M) (Y := Y) P.sub W p.rep.f b)

end IndexGeometry.TOP08.EvenKernel
