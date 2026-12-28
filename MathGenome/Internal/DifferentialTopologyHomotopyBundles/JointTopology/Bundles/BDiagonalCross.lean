import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BDiagonalCross
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalCompare
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
noncomputable section
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.SingularChains
  P202Specs.CompactOrientation P202Specs.LocalOrientation
  P202Specs.AlexanderWhitney P202Specs.ShuffleModel
open scoped Simplicial TensorProduct
namespace JointTopology.BDiagonalCross
open BDiagonalSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open AlgebraicTopology.DoldKan
open P202Specs.CupProduct (delta cup pullback castCochain)
abbrev Cc (X : TopCat.{0}) := P202Specs.CupProduct.Cochain ℚ X
variable {X Y : TopCat.{0}} {n : ℕ}
/-- The Dold–Kan projection on the singular chains in the frozen shuffle model. -/
abbrev normMap (X : TopCat.{0}) (n : ℕ) : Chains ℚ X n →ₗ[ℚ] Chains ℚ X n :=
  (PInfty (X := simplicialChains ℚ ℚ X) |>.f n).hom

lemma norm_eq (a : Cc X (n+1)) (ha : delta ℚ X _ a = 0) :
    ∃ c : Cc X n, a.comp (normMap X _) = delta ℚ X n c + a := by
  let H : Homotopy (PInfty (X := simplicialChains ℚ ℚ X)) (𝟙 _) :=
    homotopyPInftyToId _
  refine ⟨a.comp (H.hom n (n+1)).hom, ?_⟩
  have e := H.comm (n+1)
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n from rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+2) (n+1) from rfl)] at e
  apply LinearMap.ext
  intro z
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) z
  let l : Chains ℚ X (n+1) := H.hom n (n+1) (P202Specs.SingularChains.boundary ℚ ℚ X n z)
  let r : Chains ℚ X (n+1) := P202Specs.SingularChains.boundary ℚ ℚ X (n+1) (H.hom (n+1) (n+2) z)
  change normMap X _ z = l + r + z at h
  change a (normMap X _ z) = a ((H.hom n (n+1)) (P202Specs.SingularChains.boundary ℚ ℚ X n z)) + a z
  rw [h, map_add, map_add, show a r = 0 from DFunLike.congr_fun ha (H.hom (n+1) (n+2) z), add_zero]

lemma norm_zero (θ : ⦋n+1⦌ ⟶ ⦋n+1⦌) (h : ¬Function.Injective θ.toOrderHom)
    (s : Simplex X (n+1)) :
    normMap X _ (Finsupp.single ((TopCat.toSSet.obj X).map θ.op s) 1) = 0 := by
  obtain ⟨i,g,rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective θ h
  rw [op_comp, Functor.map_comp]
  let t := (TopCat.toSSet.obj X).map g.op s
  have e := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (σ_comp_PInfty (simplicialChains ℚ ℚ X) i)) (Finsupp.single t 1)
  change normMap X _ (Finsupp.mapDomain ((TopCat.toSSet.obj X).σ i) (Finsupp.single t 1)) = 0 at e
  rw [Finsupp.mapDomain_single] at e
  exact e

lemma delta_apply (c : Cc X n) (z : Chains ℚ X (n+1)) :
    delta ℚ X n c z = c (P202Specs.SingularChains.boundary ℚ ℚ X n z) := rfl

lemma pull_delta (f : Y ⟶ X) (c : Cc X n) :
    pullback ℚ f _ (delta ℚ X n c) = delta ℚ Y n (pullback ℚ f _ c) := by
  apply LinearMap.ext
  intro z
  exact congrArg c (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((chainMap ℚ ℚ f).comm (n+1) n)) z)

lemma cast_eval {m : ℕ} (h : n=m) (a : Cc X n) (z : Chains ℚ X n) :
    castCochain ℚ h a (castChains ℚ h z) = a z := by subst m; rfl

/-- Normalizing the first cochain changes both integrands by coboundaries. -/
lemma invariance (a : Cc X (n+1)) (ha : delta ℚ X _ a = 0)
    (b : Cc (productSpace X X) (n+1)) (hb : delta ℚ _ _ b = 0)
    (z : Chains ℚ X (n+1)) (hz : P202Specs.SingularChains.boundary ℚ ℚ X n z = 0) :
    let F := fun c : Cc X (n+1) => cup ℚ _ _ _ (pullback ℚ (firstProjection X X) _ c) b
      (shuffleComponent ℚ X X _ _ (z ⊗ₜ[ℚ] z))
    F (a.comp (normMap X _)) = F a ∧ a.comp (normMap X _) z = a z := by
  obtain ⟨c,hc⟩ := norm_eq a ha
  dsimp only
  rw [hc, map_add, pull_delta, map_add, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.add_apply, delta_apply, hz, map_zero, zero_add]
  refine ⟨?_,rfl⟩
  rw [add_eq_right]
  rw [← cast_eval (show n+1+(n+1)=n+(n+1)+1 by omega),
      P202.CupProduct.cup_boundary_left _ _ _ _ _ _ hb, delta_apply]
  have e := P202.EilenbergZilber.boundary_shuffle_positive ℚ X X n n z z
  rw [hz, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, map_zero,
    map_zero, map_zero, smul_zero, add_zero] at e
  exact (congrArg _ e).trans (map_zero _)

/-- All horizontal steps precede the vertical steps. -/
def ordered (n : ℕ) : LatticePath n n :=
  ⟨(⟨fun i => ⟨min i.val n, by omega⟩, by intro i j h; exact min_le_min_right n (show i.val ≤ j.val from h)⟩,
    ⟨fun i => ⟨i.val - n, by omega⟩, by intro i j h; exact Nat.sub_le_sub_right h n⟩),
    by intro i; dsimp; omega⟩

lemma ordered_sign (n : ℕ) : (ordered n).sign = 1 := by
  have h : (ordered n).permutation = 1 := by
    ext i
    change (LatticePath.stepLabel (ordered n) i).val = i.val
    unfold LatticePath.stepLabel
    split
    · rename_i h
      change min (i.val+1) n = min i.val n + 1 at h
      change min i.val n = i.val
      omega
    · rename_i h
      change ¬ min (i.val+1) n = min i.val n + 1 at h
      change n + (i.val - n) = i.val
      omega
  simp [LatticePath.sign,h]

def front (s : LatticePath n n) : ⦋n⦌ ⟶ ⦋n⦌ :=
  intervalInclusion 0 n (n+n) (by omega) ≫ SimplexCategory.Hom.mk s.horizontal

lemma ordered_of_inj (s : LatticePath n n) (h : Function.Injective (front s).toOrderHom) :
    s = ordered n := by
  obtain ⟨i,hi⟩ := ((Finite.injective_iff_surjective).mp h) (Fin.last n)
  change Fin (n+1) at i
  replace hi := congrArg Fin.val hi
  let j : Fin (n+n+1) := ⟨i.val, by omega⟩
  have hj : (s.horizontal j).val = n := by
    change (s.horizontal ⟨0+i.val, by omega⟩).val = n at hi
    simpa [j] using hi
  have h0 := s.rank j
  have hij : j.val ≤ n := Nat.le_of_lt_succ i.isLt
  have aux (k : Fin (n+n+1)) :
      (s.horizontal k).val = min k.val n ∧ (s.vertical k).val = k.val - n := by
    have := s.rank k
    rcases le_total k j with hk|hk
    · have hv := s.vertical.monotone hk
      simp only [Fin.le_def] at hk hv
      omega
    · have hv := s.horizontal.monotone hk
      simp only [Fin.le_def] at hk hv
      omega
  exact Subtype.ext (Prod.ext (DFunLike.ext _ _ fun k => Fin.ext (aux k).1)
    (DFunLike.ext _ _ fun k => Fin.ext (aux k).2))

def vert (x : X) : X ⟶ productSpace X X :=
  TopCat.ofHom ⟨fun y => (x,y), continuous_const.prodMk continuous_id⟩

lemma front_eq (s : LatticePath n n) (σ τ : Simplex X n) :
    postSimplex (firstProjection X X) n (interval (shuffleSimplex s σ τ) 0 n (by omega)) =
    (TopCat.toSSet.obj X).map (front s).op σ := by
  apply (simplexEquiv X n).injective
  ext z
  change (simplexEquiv (productSpace X X) (n+n) (shuffleSimplex s σ τ)
    (z.map (intervalInclusion 0 n (n+n) (by omega)).toOrderHom)).1 =
    simplexEquiv X n σ (z.map (front s).toOrderHom)
  rw [P202.ShuffleModel.simplex_formula, ← Convexity.StdSimplex.map_comp]
  rfl

lemma back_eq (σ τ : Simplex X n) :
    interval (shuffleSimplex (ordered n) σ τ) n n le_rfl =
      postSimplex (vert (X := X) (simplexEquiv X n σ (.single (Fin.last n)))) n τ := by
  let α := (intervalInclusion n n (n+n) le_rfl).toOrderHom
  have hx : (ordered n).horizontal ∘ α = fun _ => Fin.last n := by
    funext j
    apply Fin.ext
    change min (n+j.val) n = n
    omega
  have hy : (ordered n).vertical ∘ α = id := by
    funext j
    apply Fin.ext
    change n+j.val-n = j.val
    omega
  apply (simplexEquiv _ n).injective
  ext z
  change simplexEquiv (productSpace X X) (n+n) (shuffleSimplex (ordered n) σ τ)
    (z.map α) = (simplexEquiv X n σ (.single (Fin.last n)), simplexEquiv X n τ z)
  rw [P202.ShuffleModel.simplex_formula]
  simp only [← Convexity.StdSimplex.map_comp, hx, hy, Convexity.StdSimplex.map_const,
    Convexity.StdSimplex.map_id]

lemma pull_single (f : X ⟶ Y) (a : Cc Y n) (σ : Simplex X n) :
    pullback ℚ f n a (Finsupp.single σ 1) = a (Finsupp.single (postSimplex f n σ) 1) := by
  change a (((chainMap ℚ ℚ f).f n).hom _) = _
  rw [P202.SingularChains.chainMap_single]
  rfl

def integrate (a : Cc X n) (b : Cc (productSpace X X) n) :=
  (cup ℚ _ _ _ (pullback ℚ (firstProjection X X) _ a) b).comp
    (shuffleComponent ℚ X X n n)

/-- Only the ordered path survives, leaving a vertical slice at the last vertex. -/
lemma on_basis (a : Cc X (n+1)) (b : Cc (productSpace X X) (n+1))
    (σ τ : Simplex X (n+1)) :
    integrate (a.comp (normMap X _)) b (Finsupp.single σ 1 ⊗ₜ[ℚ] Finsupp.single τ 1) =
    a (normMap X _ (Finsupp.single σ 1)) *
      pullback ℚ (vert (X := X) (simplexEquiv X _ σ (.single (Fin.last _)))) _ b
        (Finsupp.single τ 1) := by
  unfold integrate
  rw [LinearMap.comp_apply, P202.ShuffleChains.component_formula, one_mul, one_smul, map_sum,
    Finset.sum_eq_single (ordered (n+1))]
  · have h : front (ordered (n+1)) = 𝟙 _ := by
      ext j
      change min (0+j.val) (n+1) = j.val
      have hj : j.val < n+1+1 := j.isLt
      omega
    rw [ordered_sign, one_smul, P202.CupProduct.cup_single, one_mul, pull_single,
      front_eq, h, op_id, CategoryTheory.Functor.map_id, back_eq, pull_single]
    rfl
  · intro s _ hs
    rw [map_zsmul, P202.CupProduct.cup_single, pull_single, front_eq, LinearMap.comp_apply,
      norm_zero _ (fun h => hs (ordered_of_inj s h)), map_zero, zero_mul, mul_zero, smul_zero]
  · simp

lemma on_chain (a : Cc X (n+1)) (b : Cc (productSpace X X) (n+1))
    (z : Chains ℚ X (n+1)) (hv : ∀ x : X, pullback ℚ (vert (X := X) x) _ b z = 1) :
    integrate (a.comp (normMap X _)) b (z ⊗ₜ[ℚ] z) = a (normMap X _ z) := by
  let A := a.comp (normMap X _)
  let L := integrate A b
  let T := TensorProduct.mk ℚ (Chains ℚ X (n+1)) (Chains ℚ X (n+1))
  suffices L.comp (T.flip z) = A from DFunLike.congr_fun this z
  apply (Finsupp.basisSingleOne : Module.Basis _ ℚ (Chains ℚ X (n+1))).ext
  intro σ
  let v := vert (X := X) (simplexEquiv X _ σ (.single (Fin.last _)))
  have e : L.comp (T (Finsupp.single σ 1)) =
      A (Finsupp.single σ 1) • pullback ℚ v _ b := by
    apply (Finsupp.basisSingleOne : Module.Basis _ ℚ (Chains ℚ X (n+1))).ext
    intro τ
    exact on_basis a b σ τ
  change L.comp (T (Finsupp.single σ 1)) z = A (Finsupp.single σ 1)
  rw [e, LinearMap.smul_apply, show pullback ℚ v _ b z = 1 from hv _, smul_eq_mul, mul_one]

/-- A constant vertical integral of one removes the second factor in the pairing. -/
lemma shuffle_eval (a : Cc X (n+1)) (ha : delta ℚ X _ a = 0)
    (b : Cc (productSpace X X) (n+1)) (hb : delta ℚ _ _ b = 0)
    (z : Chains ℚ X (n+1)) (hz : P202Specs.SingularChains.boundary ℚ ℚ X n z = 0)
    (hv : ∀ x : X, pullback ℚ (vert (X := X) x) _ b z = 1) :
    integrate a b (z ⊗ₜ[ℚ] z) = a z := by
  obtain ⟨h,k⟩ := invariance a ha b hb z hz
  exact h.symm.trans ((on_chain a b z hv).trans k)

open DiskSpec HomologicalComplex
variable {M : Type} [TopologicalSpace M]

lemma at_point (z : Chains ℚ (TopCat.of M) n) (u : SupportedGroup ℚ M Set.univ n)
    (hz : Represents ℚ (supportedPair M Set.univ) z u)
    (x : M) : Represents ℚ (localPair M x) z (restrictPoint ℚ (Set.mem_univ x) n u) := by
  obtain ⟨h,rfl⟩ := hz
  let f := pointMap (Set.mem_univ x)
  let F := relativeMap (ordinaryFunctor ℚ ℚ) f
  have e : F.f (n : ℤ) (rel ℚ (supportedPair M Set.univ) z) = rel ℚ (localPair M x) z := by
    rw [DiskProduct.rel_push]
    have he : push ℚ f z = z := by
      change ((chainFunctor ℚ ℚ).map (𝟙 (TopCat.of M))).f n z = z
      rw [(chainFunctor ℚ ℚ).map_id]
      rfl
    rw [he]
  unfold Represents
  rw [← e]
  have h' : (ordinary ℚ ℚ (localPair M x)).d n ((n : ℤ)-1)
      (F.f n (rel ℚ (supportedPair M Set.univ) z)) = 0 := by
    rw [← ModuleCat.comp_apply, F.comm, ModuleCat.comp_apply, h, map_zero]
  exact ⟨h',(P202.MayerVietoris.classOf_map.{0,0} F _ _ h h').symm⟩

/-- For support on all of M the quotient projection is an isomorphism. -/
lemma cycle (z : Chains ℚ (TopCat.of M) (n+1)) (u : SupportedGroup ℚ M Set.univ (n+1))
    (hz : Represents ℚ (supportedPair M Set.univ) z u) :
    P202Specs.SingularChains.boundary ℚ ℚ (TopCat.of M) n z = 0 := by
  let P := supportedPair M Set.univ
  let : IsEmpty P.sub := ⟨fun x => x.property (Set.mem_univ _)⟩
  have hinc : inclusion (ordinaryFunctor ℚ ℚ) P = 0 := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact (P202.SingularDegreeZero.emptyOrdinaryX ℚ ℚ P.sub i).eq_of_src _ _
  have : IsIso (projection (ordinaryFunctor ℚ ℚ) P) := by
    change IsIso (Limits.cokernel.π (inclusion (ordinaryFunctor ℚ ℚ) P))
    rw [hinc]
    infer_instance
  obtain ⟨h,_⟩ := hz
  rw [show ((n+1 : ℕ) : ℤ)-1 = (n : ℤ) by omega, DiskProduct.rel_boundary] at h
  apply (ordinaryNonnegativeIso ℚ ℚ P.space n).symm.toLinearEquiv.injective
  apply (asIso ((projection (ordinaryFunctor ℚ ℚ) P).f (n : ℤ))).toLinearEquiv.injective
  rw [map_zero, map_zero]
  exact h

open LocalSystems ThomSpec BundleOrientationSpec EmbeddingSpec

def dual (a : Simplex X n → ℚ) : Cc X n := Finsupp.llift ℚ ℚ ℚ _ a

lemma dual_single (a : Simplex X n → ℚ) (σ : Simplex X n) :
    dual a (Finsupp.single σ 1) = a σ := by
  simp [dual, Finsupp.lift_apply]

lemma closed {P : Pair.{0}} (a : cycles ℚ P (constLine ℚ P.space) n) :
    delta ℚ P.space _ (dual (X := P.space) a.val.val) = 0 := by
  have h : coboundary (constant P.space (ModuleCat.of ℚ ℚ)) n a.val.val = 0 :=
    congrArg Subtype.val (show relativeCoboundary P _ n a.val = 0 from a.property)
  apply LinearMap.ext
  intro z
  have e := ((Compare.constants (ModuleCat.of ℚ ℚ) n).1 P.space).2.2.2 a.val.val z
  rw [h, map_zero, LinearMap.zero_apply] at e
  exact e.symm

lemma vertical_dual (x : X) (a : Simplex X n → ℚ) (b : Simplex (productSpace X X) n → ℚ)
    (h : ∀ σ, a σ = b (postSimplex (vert (X := X) x) n σ)) :
    P202Specs.CupProduct.pullback ℚ (vert (X := X) x) n (dual b) = dual a := by
  apply (Finsupp.basisSingleOne : Module.Basis _ ℚ (Chains ℚ X n)).ext
  intro σ
  simp only [Finsupp.coe_basisSingleOne, pull_single, dual_single, h]

lemma left_dual (a : Simplex X n → ℚ) (b : Simplex (productSpace X X) n → ℚ) :
    dual (X := productSpace X X)
      (left (X := productSpace X X) (constLine ℚ (productSpace X X)) rfl
        (CupCapSpec.restrictAlong (firstProjection X X) (A := constLine ℚ X) a) b) =
    cup ℚ _ n n (P202Specs.CupProduct.pullback ℚ (firstProjection X X) n (dual a)) (dual b) := by
  apply (Finsupp.basisSingleOne : Module.Basis _ ℚ (Chains ℚ (productSpace X X) (n+n))).ext
  intro σ
  simp only [Finsupp.coe_basisSingleOne, P202.CupProduct.cup_single, one_mul,
    pull_single, dual_single]
  rfl

/-- Normalization in the first equality of BDiagonalSpec.pairings (paper.tex 11936–11945). -/
theorem evaluation : BDiagonalCrossSpec.crossType := by
  intro d M _ _ _ S o hd he s q hs hq b hb test family x p hp z u hz hu
  obtain _ | n := d
  · omega
  have point (y : M) : Represents ℚ (localPair M y) z (q.val y) := by
    rw [← hu y (Set.mem_univ y)]
    exact at_point z u hz y
  let X := TopCat.of M
  let B := dual (X := productSpace X X) (n := n+1) b.val.val
  let A := dual (X := X) (n := n+1) p.val.val
  have hv : ∀ y : X, P202Specs.CupProduct.pullback ℚ (vert (X := X) y) _ B z = 1 := by
    intro y
    obtain ⟨r,hr⟩ := family y
    unfold B
    rw [vertical_dual (X := X) y r.val.val _ hr.1]
    exact hr.2 z (point y)
  have h : integrate A B (z ⊗ₜ[ℚ] z) = 1 :=
    (shuffle_eval A (closed p) B (closed b) z (cycle z u hz) hv).trans (hp.2 z (point x))
  unfold integrate A B at h
  rw [← left_dual] at h
  exact h

end JointTopology.BDiagonalCross
