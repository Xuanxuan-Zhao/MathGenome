import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Orientation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.ComplexProjectiveRing
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.RelativeFundamentalClass
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.Collar
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SurgeryFundamental
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LocalCoefficients
import Mathlib.Algebra.Homology.ConcreteCategory

noncomputable section
namespace IndexGeometry.TOP08.Surgery.Fundamental
open CategoryTheory P202Specs.SingularChains P202Specs.RelativeSingularChains
open PDSpec LocalSpec.Singular LocalCoefficients.Singular
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
variable {X : TopCat.{0}} {A : Set X} {n : ℕ}

abbrev complexOf (X : TopCat.{0}) (A : Set X) := ordinary ℤ ℤ ⟨X,A⟩
abbrev coords (X : TopCat.{0}) (A : Set X) (n : ℕ) :=
  (ordinaryDegreeIso ℤ ℤ ⟨X,A⟩ n).toLinearEquiv

lemma coords_d (z : (complexOf X A).X ((n+1 : ℕ) : ℤ)) :
    coords X A n ((complexOf X A).d ((n+1 : ℕ) : ℤ) n z) =
      diff X A n (coords X A (n+1) z) := by
  have h := congrArg (fun f => f (coords X A (n+1) z))
    (P202.RelativeSingularChains.ordinary_boundary ℤ ℤ ⟨X,A⟩ n)
  simp only [ModuleCat.comp_apply] at h
  change coords X A n ((complexOf X A).d _ _
    ((coords X A (n+1)).symm (coords X A (n+1) z))) = _ at h
  rw [LinearEquiv.symm_apply_apply] at h
  exact h

lemma nextDown (n : ℕ) : (ComplexShape.down ℤ).next ((n+1 : ℕ) : ℤ) = n :=
  (ComplexShape.down ℤ).next_eq' (by simp [ComplexShape.down_Rel])

abbrev projected (c : cycles A (n+1)) :=
  (coords X A (n+1)).symm (π X A (n+1) c.val)

lemma closed_projected (c : cycles A (n+1)) :
    (complexOf X A).d ((n+1 : ℕ) : ℤ) n (projected c) = 0 := by
  apply (coords X A n).injective
  rw [coords_d, projected, LinearEquiv.apply_symm_apply, diff_π, map_zero]
  exact c.property

def ordinaryCycle (c : cycles A (n+1)) : (complexOf X A).cycles ((n+1 : ℕ) : ℤ) :=
  (complexOf X A).cyclesMk (projected c) n (nextDown n) (closed_projected c)

lemma ordinaryCycle_val (c : cycles A (n+1)) :
    (complexOf X A).iCycles ((n+1 : ℕ) : ℤ) (ordinaryCycle c) = projected c :=
  (complexOf X A).i_cyclesMk (projected c) n (nextDown n) (closed_projected c)


def ordinaryCyclesAdd (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    cycles A (n+1) →+ (complexOf X A).cycles ((n+1 : ℕ) : ℤ) where
  toFun := ordinaryCycle
  map_add' c b := by
    apply (ModuleCat.mono_iff_injective ((complexOf X A).iCycles ((n+1 : ℕ) : ℤ))).mp inferInstance
    rw [map_add, ordinaryCycle_val, ordinaryCycle_val, ordinaryCycle_val]
    simp only [projected, Submodule.coe_add, map_add]
  map_zero' := by
    apply (ModuleCat.mono_iff_injective ((complexOf X A).iCycles ((n+1 : ℕ) : ℤ))).mp inferInstance
    rw [ordinaryCycle_val, map_zero]
    simp [projected]

def ordinaryCycles (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    cycles A (n+1) →ₗ[ℤ] (complexOf X A).cycles ((n+1 : ℕ) : ℤ) :=
  { toFun := ordinaryCycle
    map_add' := (ordinaryCyclesAdd X A n).map_add
    map_smul' := fun k c => by
      exact (map_zsmul (ordinaryCyclesAdd X A n) k c).trans
        (int_smul_eq_zsmul ((complexOf X A).cycles ((n+1 : ℕ) : ℤ)).isModule k (ordinaryCycle c)).symm }

lemma ordinaryCycles_surjective : Function.Surjective (ordinaryCycles X A n) := by
  intro z
  let K := complexOf X A
  let i : ℤ := (n+1 : ℕ)
  obtain ⟨c,hc⟩ := π_surj X A (n+1) (coords X A (n+1) (K.iCycles i z))
  have h : c ∈ cycles A (n+1) := by
    change π X A n (boundary ℤ ℤ X n c) = 0
    rw [← diff_π, hc, ← coords_d]
    have hz : K.d i n (K.iCycles i z) = 0 := congrArg (fun f => f z) (K.iCycles_d i n)
    rw [hz, map_zero]
  refine ⟨⟨c,h⟩, ?_⟩
  apply (ModuleCat.mono_iff_injective (K.iCycles i)).mp inferInstance
  change (complexOf X A).iCycles ((n+1 : ℕ) : ℤ) (ordinaryCycle ⟨c,h⟩) = _
  rw [ordinaryCycle_val]
  exact (coords X A (n+1)).symm_apply_eq.mpr hc

def ordinaryClass (X : TopCat.{0}) (A : Set X) (n : ℕ) :=
  ((complexOf X A).homologyπ ((n+1 : ℕ) : ℤ)).hom.comp (ordinaryCycles X A n)

lemma homology_zero_iff (K : ChainComplex (ModuleCat.{0} ℤ) ℤ) (j : ℕ)
    (z : K.cycles (j : ℤ)) :
    K.homologyπ (j : ℤ) z = 0 ↔
      ∃ b : K.X ((j+1 : ℕ) : ℤ), K.d _ (j : ℤ) b = K.iCycles (j : ℤ) z := by
  change (K.sc (j : ℤ)).homologyπ z = 0 ↔ _
  rw [P202.CupProduct.shortComplex_homologyπ_eq_zero_iff]
  change (∃ b : K.X ((ComplexShape.down ℤ).prev (j : ℤ)),
    K.d _ (j : ℤ) b = K.iCycles (j : ℤ) z) ↔ _
  rw [show (ComplexShape.down ℤ).prev (j : ℤ) = ((j+1 : ℕ) : ℤ) from
    (ComplexShape.down ℤ).prev_eq' (by simp [ComplexShape.down_Rel])]

lemma ordinaryClass_ker : LinearMap.ker (ordinaryClass X A n) = nullCycles A (n+1) := by
  ext c
  rw [LinearMap.mem_ker]
  change (complexOf X A).homologyπ ((n+1 : ℕ) : ℤ) (ordinaryCycle c) = 0 ↔
    ∃ b, diff X A (n+1) b = π X A (n+1) c.val
  rw [homology_zero_iff, ordinaryCycle_val]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨coords X A (n+2) b, ?_⟩
    rw [← coords_d, hb, projected, LinearEquiv.apply_symm_apply]
  · rintro ⟨b,hb⟩
    refine ⟨(coords X A (n+2)).symm b, (coords X A (n+1)).injective ?_⟩
    rw [coords_d, LinearEquiv.apply_symm_apply, hb, projected, LinearEquiv.apply_symm_apply]

/-- Positive-degree comparison with the integer-indexed relative homology functor. -/
def relativeEquiv (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    H A (n+1) ≃ₗ[ℤ] relativeHomology ℤ ℤ ⟨X,A⟩ ((n+1 : ℕ) : ℤ) :=
  (Submodule.quotEquivOfEq _ _ ordinaryClass_ker.symm).trans
    ((ordinaryClass X A n).quotKerEquivOfSurjective
      (((ModuleCat.epi_iff_surjective ((complexOf X A).homologyπ ((n+1 : ℕ) : ℤ))).mp
        inferInstance).comp ordinaryCycles_surjective))

lemma relativeEquiv_cls (c : cycles A (n+1)) :
    relativeEquiv X A n (cls c) = ordinaryClass X A n c := rfl

open IndexGeometry.GEO12 IndexGeometry.TOP05.BordismSpec NormalMapSpec NormalSpec
open scoped Manifold ContDiff Topology
variable {d : ℕ}
abbrev Delta (n : ℕ) := Convexity.StdSimplex ℝ (Fin (n+1))

def centered (r : ℝ) (t : Delta n) : V n :=
  fun i => r * (t.weights i.succ - 1 / ((n : ℝ) + 1))

lemma centered_zero (r : ℝ) :
    centered r (Convexity.StdSimplex.barycenter : Delta n) = 0 := by
  ext i
  simp [centered, Convexity.StdSimplex.weights_barycenter_apply, one_div]

lemma weights_of_zero {r : ℝ} (hr : 0 < r) (t : Delta n) (h : centered r t = 0)
    (j : Fin (n+1)) : t.weights j = 1 / ((n : ℝ) + 1) := by
  have hs (i : Fin n) : t.weights i.succ = 1 / ((n : ℝ) + 1) :=
    sub_eq_zero.mp ((mul_eq_zero.mp (show r * (t.weights i.succ - 1 / ((n : ℝ) + 1)) = 0
      from congrFun h i)).resolve_left hr.ne')
  refine Fin.cases ?_ hs j
  have ht := t.total_of_fintype
  rw [Fin.sum_univ_succ] at ht
  simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  have he : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1 := by field_simp
  linarith

lemma centered_cycle (x : X) (s : Simplex X (n+1)) (k : ℤ)
    (F : X → V (n+1)) (hx : F x = 0) {r : ℝ} (hr : 0 < r)
    (hs : ∀ t, F (simplexEquiv X (n+1) s t) = centered r t) :
    Finsupp.single s k ∈ cycles (X := X) ({x}ᶜ) (n+1) := by
  change π X ({x}ᶜ) n (boundary ℤ ℤ X n (Finsupp.single s k)) = 0
  rw [P202.SingularChains.boundary_single, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_zsmul]
  suffices π X ({x}ᶜ) n (Finsupp.single (face i s) k) = 0 by rw [this]; exact zsmul_zero _
  have hi : InSubspace ⟨X, {x}ᶜ⟩ n (face i s) := by
    intro t
    change simplexEquiv X n (face i s) t ≠ x
    rw [P202.SingularChains.simplexEquiv_face, ContinuousMap.comp_apply]
    intro he
    have hw := weights_of_zero hr (faceInclusion i t) (by rw [← hs, he, hx]) i
    rw [P202.SingularChains.faceInclusion_weights, Finsupp.mapDomain_of_notMem_range] at hw
    · exact (ne_of_gt (by positivity : 0 < 1 / (((n+1 : ℕ) : ℝ) + 1))) hw.symm
    · rintro ⟨j,hj⟩
      exact Fin.succAbove_ne i j hj
  obtain ⟨a,ha⟩ := (P202.RelativeSingularChains.simplex_image ⟨X,{x}ᶜ⟩ n _).mpr hi
  apply LinearMap.mem_ker.mp
  rw [π_ker]
  exact ⟨Finsupp.single a k, (P202.SingularChains.chainMap_single ℤ ℤ _ n a k).trans
    (congrArg (fun b => Finsupp.single b k) ha)⟩

open SmoothManifolds.ModelData Filter

/-- Invert the projected embedding on an interior chart. Isolation of the center
is also needed for the map of punctured pairs. -/
lemma local_section (M : Manifold) (x : M) (hx : x ∉ bd M)
    (g : M → V M.dim) (hg : ContMDiffAt M.model 𝓘(ℝ,V M.dim) ∞ g x)
    (hi : Function.Injective (mfderiv M.model 𝓘(ℝ,V M.dim) g x)) :
    ∃ a : V M.dim → M, a (g x) = x ∧ (∀ᶠ y in 𝓝 x, g y = g x → y = x) ∧
      ∀ᶠ y in 𝓝 (g x), ContinuousAt a y ∧ g (a y) = y := by
  let e := extChartAt M.model x
  have hin : M.model.IsInteriorPoint x :=
    by rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]; exact hx
  have hn : e.target ∈ 𝓝 (e x) :=
    mem_interior_iff_mem_nhds.mp (ModelWithCorners.isInteriorPoint_iff.mp hin)
  have he : ContMDiffAt 𝓘(ℝ,Euclidean M.dim) M.model ∞ e.symm (e x) :=
    (contMDiffWithinAt_extChartAt_symm_target_self x).contMDiffAt hn
  have hleft : e.symm (e x) = x := e.left_inv (mem_extChartAt_source x)
  let f := g ∘ e.symm
  have hf : ContDiffAt ℝ ∞ f (e x) := (hg.comp_of_eq he hleft).contDiffAt
  have inj : Function.Injective (fderiv ℝ f (e x)) := by
    have h : Function.Injective (mfderiv 𝓘(ℝ,Euclidean M.dim) 𝓘(ℝ,V M.dim) f (e x)) := by
      unfold f
      rw [mfderiv_comp_of_eq (hg.mdifferentiableAt (by simp))
        (he.mdifferentiableAt (by simp)) hleft]
      have hgi : Function.Injective (mfderiv M.model 𝓘(ℝ,V M.dim) g (e.symm (e x))) := by
        rw [hleft]
        exact hi
      apply hgi.comp
      rw [← mfderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hin),
        mfderivWithin_range_extChartAt_symm]
      exact Function.injective_id
    rw [mfderiv_eq_fderiv] at h
    exact h
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ f (e x)).toLinearMap) (by simp [Euclidean,V])).mp inj
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ f (e x))
    (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr sur)
  have hL : HasFDerivAt f L.toContinuousLinearMap (e x) :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let b := hf.toOpenPartialHomeomorph f hL h0
  have hb : e x ∈ b.source := hf.mem_toOpenPartialHomeomorph_source hL h0
  have hbx : b (e x) = g x := congrArg g hleft
  refine ⟨e.symm ∘ b.symm, ?_⟩
  rw [← hbx, Function.comp_apply, b.left_inv hb, hleft]
  refine ⟨rfl, ?_, ?_⟩
  · filter_upwards [extChartAt_source_mem_nhds (I := M.model) x,
      (continuousAt_extChartAt (I := M.model) x).preimage_mem_nhds (b.open_source.mem_nhds hb)]
      with y hy hyb heq
    have hey : b (e y) = g y := congrArg g (e.left_inv hy)
    exact e.injOn hy (mem_extChartAt_source x) (b.injOn hyb hb (hey.trans heq))
  have hc := b.continuousAt_symm (b.map_source hb)
  filter_upwards [b.open_target.mem_nhds (b.map_source hb),
    hc.preimage_mem_nhds (show e.target ∈ 𝓝 (b.symm (b (e x))) by rw [b.left_inv hb]; exact hn)]
    with y hy hy'
  exact ⟨(continuousAt_extChartAt_symm'' (I := M.model) (x := x) hy').comp
    (b.continuousAt_symm hy), b.right_inv hy⟩

lemma continuous_centered : Continuous (fun p : ℝ × Delta n => centered p.1 p.2) := by
  apply continuous_pi
  intro i
  exact continuous_fst.mul (((Convexity.StdSimplex.continuous_weights_apply ℝ i.succ).comp
    continuous_snd).sub continuous_const)

lemma section_simplex (M : Manifold) (x : M) (g : M → V n) (a : V n → M)
    (ha : a (g x) = x) (h : ∀ᶠ y in 𝓝 (g x), ContinuousAt a y ∧ g (a y) = y) :
    ∃ (r : ℝ) (s : Simplex (space M) n), 0 < r ∧
      x ∈ Set.range (simplexEquiv (space M) n s) ∧
      ∀ t, g (simplexEquiv (space M) n s t) - g x = centered r t := by
  let f := fun p : ℝ × Delta n => g x + centered p.1 p.2
  have hf : Continuous f := continuous_const.add continuous_centered
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ (Set.univ : Set (Delta n)),
      ContinuousAt a (f (r,t)) ∧ g (a (f (r,t))) = f (r,t) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _
    have h0 : f (0,t) = g x := by
      ext i
      simp [f, centered]
    have ht : Tendsto f (𝓝 (0,t)) (𝓝 (g x)) := h0 ▸ hf.continuousAt (x := (0,t))
    exact ht.eventually h
  obtain ⟨r,hr,hr'⟩ := ((eventually_mem_nhdsWithin.and (he.filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ _)))).exists
  let s : C(Delta n, M.carrier) := ⟨fun t => a (f (r,t)), continuous_iff_continuousAt.mpr
    fun t => ContinuousAt.comp (f := fun t => f (r,t)) (hr' t (Set.mem_univ t)).1
      (hf.comp (continuous_const.prodMk continuous_id)).continuousAt⟩
  refine ⟨r,(simplexEquiv (space M) n).symm s,hr,?_⟩
  rw [Equiv.apply_symm_apply]
  constructor
  · refine ⟨Convexity.StdSimplex.barycenter, ?_⟩
    change a (g x + centered r (Convexity.StdSimplex.barycenter : Delta n)) = x
    rw [centered_zero, add_zero, ha]
  · intro t
    change g (a (f (r,t))) - g x = _
    rw [(hr' t (Set.mem_univ t)).2]
    exact add_sub_cancel_left _ _

lemma projected_simplex (M : Manifold) (x : M) (hx : x ∉ bd M)
    (u : M → V d) (hu : Embedded M u) (b : Frame M x) (hn : M.dim = n) :
    ∃ (P : V d →ₗ[ℝ] V n) (r : ℝ) (s : Simplex (space M) n),
      0 < r ∧ (∀ i, P (derivative M u x (b i)) = Pi.single (Fin.cast hn i) 1) ∧
      (∀ᶠ y in 𝓝 x, P (u y - u x) = 0 → y = x) ∧
      x ∈ Set.range (simplexEquiv (space M) n s) ∧
      ∀ t, P (u (simplexEquiv (space M) n s t) - u x) = centered r t := by
  subst n
  obtain ⟨Q,hQ⟩ := (derivative M u x).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (hu.2.2 x))
  let P := b.equivFun.toLinearMap.comp Q
  have hP (v : Tangent M x) : P (derivative M u x v) = b.equivFun v := by
    change b.equivFun ((Q.comp (derivative M u x)) v) = _
    rw [hQ]
    rfl
  let L := P.toContinuousLinearMap
  have hi : Function.Injective (mfderiv M.model 𝓘(ℝ,V M.dim) (L ∘ u) x) := by
    rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt
      (hu.1.mdifferentiable (by simp) x), L.mfderiv_eq]
    intro v w h
    apply b.equivFun.injective
    rw [← hP, ← hP]
    exact h
  obtain ⟨a,ha,hiso,h⟩ := local_section M x hx (L ∘ u)
    (L.contDiff.contDiffAt.contMDiffAt.comp x (hu.1 x)) hi
  obtain ⟨r,s,hr,hx',hs⟩ := section_simplex M x (L ∘ u) a ha h
  refine ⟨P,r,s,hr,?_,?_,hx',?_⟩
  · intro i
    rw [hP]
    ext j
    simp [Pi.single_apply, eq_comm]
  · filter_upwards [hiso] with y hy he
    rw [map_sub,sub_eq_zero] at he
    exact hy he
  · intro t
    rw [map_sub]
    exact hs t

/-- A frame, signed coefficient and projected simplex at a single point. -/
structure LocalData (M : Manifold) (o : GEO12.Orientation M) (u : M → V d)
    (hn : M.dim = n) (x : M) where
  b : Frame M x
  P : V d →ₗ[ℝ] V n
  r : ℝ
  s : Simplex (space M) n
  k : ℤ
  pos : 0 < r
  sign : (k : ℝ) = o.sign x b
  frame : ∀ i, P (derivative M u x (b i)) = Pi.single (Fin.cast hn i) 1
  isolated : ∀ᶠ y in 𝓝 x, P (u y - u x) = 0 → y = x
  center : x ∈ Set.range (simplexEquiv (space M) n s)
  formula : ∀ t, P (u (simplexEquiv (space M) n s t) - u x) = centered r t

def localData (M : Manifold) (o : GEO12.Orientation M) (u : M → V d)
    (hu : Embedded M u) (hn : M.dim = n) (x : M) (hx : x ∉ bd M) :
    LocalData M o u hn x := by
  classical
  apply Classical.choice
  let b : Frame M x := Pi.basisFun ℝ _
  obtain ⟨P,r,s,hr,hb,hiso,hm,hs⟩ := projected_simplex M x hx u hu b hn
  rcases eq_or_eq_neg_of_abs_eq (o.unit x b) with h | h
  · exact ⟨⟨b,P,r,s,1,hr,by simp [h],hb,hiso,hm,hs⟩⟩
  · exact ⟨⟨b,P,r,s,-1,hr,by simp [h],hb,hiso,hm,hs⟩⟩

variable {M : Manifold} {o : GEO12.Orientation M} {u : M → V d} {x : M}

def LocalData.cycle {hn : M.dim = n+1} (D : LocalData M o u hn x) :
    cycles (X := space M) ({x}ᶜ) (n+1) :=
  ⟨Finsupp.single D.s D.k, centered_cycle (X := space M) (n := n) x D.s D.k (fun y => D.P (u y - u x))
    (by simp) D.pos D.formula⟩

lemma enlarge_mem {B : Set X} (h : A ⊆ B) (c : cycles A (n+1)) :
    c.val ∈ cycles B (n+1) := by
  have hc : boundary ℤ ℤ X n c.val ∈ (π X A n).ker := c.property
  rw [π_ker] at hc
  obtain ⟨b,hb⟩ := hc
  change π X B n (boundary ℤ ℤ X n c.val) = 0
  rw [← hb]
  exact π_inclusion h b

def enlarge {B : Set X} (h : A ⊆ B) (c : cycles A (n+1)) : cycles B (n+1) :=
  ⟨c.val,enlarge_mem h c⟩

def enlargePair {B : Set X} (h : A ⊆ B) :
    (⟨X,A⟩ : Pair) ⟶ (⟨X,B⟩ : Pair) := ⟨𝟙 X,h⟩

lemma projected_eq (c : cycles A (n+1)) :
    projected c = (projection (ordinaryFunctor ℤ ℤ) ⟨X,A⟩).f ((n+1 : ℕ) : ℤ)
      ((ordinaryNonnegativeIso ℤ ℤ X (n+1)).inv c.val) := by
  apply (coords X A (n+1)).injective
  rw [projected, LinearEquiv.apply_symm_apply]
  let e := ordinaryNonnegativeIso ℤ ℤ X (n+1)
  have h := congrArg (fun f => f (e.inv c.val))
    (P202.RelativeSingularChains.ordinary_degree ℤ ℤ ⟨X,A⟩ (n+1))
  simp only [ModuleCat.comp_apply] at h
  have he : e.hom (e.inv c.val) = c.val := e.toLinearEquiv.apply_symm_apply _
  change _ = (projection (chainFunctor ℤ ℤ) ⟨X,A⟩).f (n+1) (e.hom (e.inv c.val)) at h
  rw [he] at h
  exact h.symm

lemma ordinaryClass_enlarge {B : Set X} (h : A ⊆ B) (c : cycles A (n+1)) :
    (relativeHomologyFunctor ℤ ℤ ((n+1 : ℕ) : ℤ)).map (enlargePair h)
      (ordinaryClass X A n c) = ordinaryClass X B n (enlarge h c) := by
  let t := relativeMap (ordinaryFunctor ℤ ℤ) (enlargePair h)
  let i : ℤ := (n+1 : ℕ)
  have hcy : HomologicalComplex.cyclesMap t i (ordinaryCycle c) =
      ordinaryCycle (enlarge h c) := by
    apply (ModuleCat.mono_iff_injective ((complexOf X B).iCycles i)).mp inferInstance
    have hc := congrArg (fun f => f (ordinaryCycle c)) (HomologicalComplex.cyclesMap_i t i)
    simp only [ModuleCat.comp_apply] at hc
    rw [hc]
    unfold i
    rw [ordinaryCycle_val, ordinaryCycle_val, projected_eq, projected_eq]
    have hp := projection_map (ordinaryFunctor ℤ ℤ) (enlargePair h)
    rw [show (enlargePair h).map = 𝟙 X from rfl, CategoryTheory.Functor.map_id, Category.id_comp] at hp
    exact congrArg (fun f => f.f i ((ordinaryNonnegativeIso ℤ ℤ X (n+1)).inv c.val)) hp
  have hn := congrArg (fun f => f (ordinaryCycle c)) (HomologicalComplex.homologyπ_naturality t i)
  simp only [ModuleCat.comp_apply] at hn
  rw [hcy] at hn
  exact hn

lemma off_boundary (hx : x ∉ bd M) : bd M ⊆ ({x}ᶜ : Set (space M)) := by
  intro y hy he
  exact hx ((show y = x from he) ▸ hy)

theorem fundamental_of_local_values (hn : M.dim = n+1)
    (D : ∀ x : M, x ∉ bd M → LocalData M o u hn x)
    (w : relativeHomology ℤ ℤ ⟨space M, bd M⟩ ((n+1 : ℕ) : ℤ))
    (hw : ∀ (x : M) (hx : x ∉ bd M),
      (relativeHomologyFunctor ℤ ℤ ((n+1 : ℕ) : ℤ)).map (enlargePair (off_boundary hx)) w =
        ordinaryClass (space M) ({x}ᶜ) n (D x hx).cycle) :
    NormalMapSpec.Fundamental M o u hn ((relativeEquiv (space M) (bd M) n).symm w) := by
  obtain ⟨c,hc⟩ := (nullCycles (X := space M) (bd M) (n+1)).mkQ_surjective
    ((relativeEquiv (space M) (bd M) n).symm w)
  change cls c = _ at hc
  have he := (relativeEquiv (space M) (bd M) n).eq_symm_apply.mp hc
  rw [relativeEquiv_cls] at he
  intro x hx
  let a := D x hx
  refine ⟨a.b,a.P,a.r,a.s,c,a.k,a.pos,a.sign,a.frame,a.center,
    fun t i => congrFun (a.formula t) i,hc,enlarge (off_boundary hx) c,a.cycle,rfl,rfl,?_⟩
  apply (relativeEquiv (space M) ({x}ᶜ) n).injective
  rw [relativeEquiv_cls, relativeEquiv_cls, ← ordinaryClass_enlarge, he]
  exact hw x hx

theorem fundamental_empty (M : Manifold) [IsEmpty M] (o : GEO12.Orientation M)
    (u : M → V d) (hn : M.dim = n) : NormalMapSpec.Fundamental M o u hn 0 := by
  intro x
  exact isEmptyElim x


open SmoothManifolds.BoundaryData P202Specs.RelativeFundamentalClass
open P202.RelativeFundamentalClass.Geometry

lemma model_frontier (n : ℕ) (k : SmoothManifolds.ModelKind) :
    frontier (modelSet n k) = modelFace n k := by
  cases k with
  | euclidean => simp [modelSet, modelFace]
  | halfSpace =>
    cases n with
    | zero => simp [modelSet, modelFace, halfSpaceSet, halfSpaceFace]
    | succ n =>
      let f : Euclidean (n+1) → ℝ := fun x => x (Fin.last n)
      have hop : IsOpenMap f := isOpenMap_eval (Fin.last n)
      change frontier (f ⁻¹' Set.Ici 0) = _
      rw [← hop.preimage_frontier_eq_frontier_preimage (continuous_apply _) _, frontier_Ici]
      rfl

lemma bd_eq (M : Manifold) : bd M = intrinsicBoundary M.presentation := by
  have hr : Set.range M.model = modelSet M.dim M.kind := by
    ext v
    constructor
    · rintro ⟨z,rfl⟩
      rw [M.inclusion]
      exact z.property
    · intro h
      exact ⟨⟨v,h⟩,M.inclusion _⟩
  ext x
  change M.model.IsBoundaryPoint x ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, hr, model_frontier, extChartAt_coe,
    Function.comp_apply, M.inclusion]
  exact (SmoothManifolds.intrinsicBoundary_iff_chart M.presentation _
    (M.compatible (chart_mem_atlas _ x)) x (mem_chart_source _ x)).symm

lemma closed_bd (M : Manifold) : IsClosed (bd M) := by
  rw [bd_eq]
  exact SmoothManifolds.isClosed_intrinsicBoundary M.presentation

def collar (M : Manifold) : Collar (bd M) := by
  rw [bd_eq]
  let c := Classical.choice (SmoothManifolds.Collars.collar_exists M.presentation)
  exact ⟨c.neighborhood,c.isOpen_neighborhood,c.toHomeomorph,c.zero_section⟩

lemma inside_model (n : ℕ) (k : SmoothManifolds.ModelKind) (p : ModelSpace n k)
    (hp : p.val ∉ modelFace n k) :
    ∃ c : ModelChart n .euclidean (ModelSpace n k), p ∈ c.source := by
  cases k with
  | euclidean => exact ⟨(Homeomorph.refl _).toOpenPartialHomeomorph,Set.mem_univ p⟩
  | halfSpace => exact ⟨halfSpaceInteriorChart n,(halfSpaceInteriorChart_source n p).mpr hp⟩

def interiorManifold (M : Manifold) : P202Specs.LocalOrientation.Manifold M.dim (Interior (bd M)) where
  hausdorff := inferInstance
  secondCountable := by
    exact inferInstanceAs (SecondCountableTopology ↥((bd M)ᶜ : Set M))
  atlas := Set.univ
  covers p := by
    let U : TopologicalSpace.Opens M := ⟨(bd M)ᶜ,(closed_bd M).isOpen_compl⟩
    let c := chartAt (ModelSpace M.dim M.kind) p.val
    have hp : p.val ∈ c.source := mem_chart_source _ _
    have h : (c p.val).val ∉ modelFace M.dim M.kind := by
      intro h
      apply p.property
      apply (Set.ext_iff.mp (bd_eq M) p.val).mpr
      exact (SmoothManifolds.intrinsicBoundary_iff_chart M.presentation c
        (M.compatible (chart_mem_atlas _ _)) p.val hp).mpr h
    obtain ⟨a,ha⟩ := inside_model _ _ (c p.val) h
    refine ⟨(c.subtypeRestr (s := U) ⟨p⟩).trans a, Set.mem_univ _, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    constructor
    · simpa only [OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage] using hp
    · rw [OpenPartialHomeomorph.subtypeRestr_coe]
      exact ha

def interiorAtlas (hn : M.dim = n) :
    P202Specs.LocalOrientation.Manifold n (Interior (bd M)) :=
  hn ▸ interiorManifold M

theorem exists_of_orientation [CompactSpace M] (hn : M.dim = n+1)
    (D : ∀ x : M, x ∉ bd M → LocalData M o u hn x)
    (O : P202Specs.LocalOrientation.Orientation ℤ (interiorAtlas hn))
    (hO : ∀ p : Interior (bd M),
      (relativeHomologyFunctor ℤ ℤ ((n+1 : ℕ) : ℤ)).map (interiorLocalInclusion (bd M) p)
        (O.val p) = ordinaryClass (space M) ({p.val}ᶜ) n (D p.val p.property).cycle) :
    ∃ z : H (X := space M) (bd M) (n+1), NormalMapSpec.Fundamental M o u hn z := by
  obtain ⟨w,hw,_⟩ := (P202.RelativeFundamentalClass.interiorClass ℤ (n+1)
    M (bd M) (closed_bd M) (collar M) (interiorAtlas hn) O isCompact_univ).1
  refine ⟨_,fundamental_of_local_values hn D w ?_⟩
  intro x hx
  exact (hw ⟨x,hx⟩).trans (hO ⟨x,hx⟩)


def excisionAt (M : Manifold) (p : Interior (bd M)) (j : ℕ) :
    P202Specs.LocalOrientation.LocalGroup ℤ (Interior (bd M)) p j ≃ₗ[ℤ]
      P202Specs.LocalOrientation.LocalGroup ℤ M p.val j := by
  letI := P202.RelativeFundamentalClass.interiorLocalInclusion_isIso ℤ
    (M := M.carrier) (bd M) (closed_bd M) p j
  exact (asIso ((relativeHomologyFunctor ℤ ℤ (j : ℤ)).map
    (interiorLocalInclusion (bd M) p))).toLinearEquiv

/-- Pull the signed simplex class back to the punctured interior by excision. -/
def localChoice {hn : M.dim = n+1} (D : ∀ x : M, x ∉ bd M → LocalData M o u hn x) :
    P202Specs.LocalOrientation.LocalChoice ℤ (n+1) (Interior (bd M)) :=
  fun p => (excisionAt M p (n+1)).symm
    (ordinaryClass (space M) ({p.val}ᶜ) n (D p.val p.property).cycle)

lemma localChoice_value {hn : M.dim = n+1}
    (D : ∀ x : M, x ∉ bd M → LocalData M o u hn x) (p : Interior (bd M)) :
    (relativeHomologyFunctor ℤ ℤ ((n+1 : ℕ) : ℤ)).map (interiorLocalInclusion (bd M) p)
      (localChoice D p) = ordinaryClass (space M) ({p.val}ᶜ) n (D p.val p.property).cycle :=
  (excisionAt M p (n+1)).apply_symm_apply _

theorem exists_of_compatible [CompactSpace M] (hn : M.dim = n+1)
    (D : ∀ x : M, x ∉ bd M → LocalData M o u hn x)
    (h : P202Specs.LocalOrientation.IsOrientation ℤ (interiorAtlas hn) (localChoice D)) :
    ∃ z : H (X := space M) (bd M) (n+1), NormalMapSpec.Fundamental M o u hn z :=
  exists_of_orientation hn D ⟨localChoice D,h⟩ (localChoice_value D)


open P202Specs.LocalOrientation P202Specs.SpheresDisks
open P202.ComplexProjectiveRing P202Specs.ComplexProjectiveRing

/-- Convert scaled barycentric deviations to differences from the zeroth weight. -/
def uncenter (n : ℕ) (r : ℝ) : V n →ₗ[ℝ] V n where
  toFun v i := (v i + ∑ j, v j) / r
  map_add' v w := by
    ext i
    simp only [Pi.add_apply,Finset.sum_add_distrib]
    ring
  map_smul' k v := by
    ext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← Finset.mul_sum]
    ring

lemma uncenter_injective {r : ℝ} (hr : 0 < r) : Function.Injective (uncenter n r) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have h (i : Fin n) : v i = -(∑ j, v j) := by
    apply eq_neg_of_add_eq_zero_left
    exact (div_eq_zero_iff.mp (show (v i + ∑ j, v j) / r = 0 from congrFun hv i)).resolve_right hr.ne'
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  have h0 : ((n : ℝ)+1) * (∑ j, v j) = 0 := by linarith
  ext i
  rw [h, (mul_eq_zero.mp h0).resolve_left (by positivity), neg_zero]
  rfl

lemma uncenter_centered {r : ℝ} (hr : 0 < r) (t : Delta n) :
    uncenter n r (centered r t) = positiveSimplexCoordinates n t := by
  have h := t.total_of_fintype
  rw [Fin.sum_univ_succ] at h
  ext i
  change (centered r t i + ∑ j, centered r t j) / r = t.weights i.succ - t.weights 0
  simp only [centered, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_add, mul_div_cancel_left₀ _ hr.ne']
  have he : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1 := by field_simp
  linarith

def uncenterIso (n : ℕ) {r : ℝ} (hr : 0 < r) :
    localPair (V n) 0 ≅ localPair (V n) 0 :=
  let e := (LinearEquiv.ofBijective (uncenter n r)
    ⟨uncenter_injective hr,LinearMap.injective_iff_surjective.mp (uncenter_injective hr)⟩).toContinuousLinearEquiv
  { hom := ⟨TopCat.ofHom ⟨e,e.continuous⟩,fun _ h he => h (e.injective (he.trans e.map_zero.symm))⟩
    inv := ⟨TopCat.ofHom ⟨e.symm,e.symm.continuous⟩,fun _ h he =>
      h (e.symm.injective (he.trans e.symm.map_zero.symm))⟩
    hom_inv_id := PairMap.ext _ _ (by ext y; exact e.symm_apply_apply y)
    inv_hom_id := PairMap.ext _ _ (by ext y; exact e.apply_symm_apply y) }

def centeredPair (n : ℕ) {r : ℝ} (hr : 0 < r) : simplexPair n ⟶ localPair (V n) 0 :=
  positiveRealLocalSimplex n ≫ (uncenterIso n hr).inv

lemma centeredPair_apply {r : ℝ} (hr : 0 < r) (t : Delta n) :
    (centeredPair n hr).map t = centered r t := by
  have h := congrArg (fun f : simplexPair n ⟶ localPair (V n) 0 => f.map t)
    (show centeredPair n hr ≫ (uncenterIso n hr).hom = positiveRealLocalSimplex n by
      simp [centeredPair])
  exact uncenter_injective hr (h.trans (uncenter_centered hr t).symm)

lemma centeredPair_isIso {r : ℝ} (hr : 0 < r) (j : ℤ) :
    IsIso ((relativeHomologyFunctor ℤ ℤ j).map (centeredPair n hr)) := by
  rw [centeredPair, CategoryTheory.Functor.map_comp]
  have := positiveRealLocalSimplex_isIso n j
  infer_instance

open P202.SpheresDisks
lemma affine_generator (n : ℕ) {k : ℤ} (hk : IsUnit k) :
    IsGenerator ℤ (affineClassLinear ℤ ℤ n k) := by
  let e := LinearEquiv.ofBijective (affineClassLinear ℤ ℤ n)
    (SimplexOrientation.affineClassLinear_ring_bijective ℤ n)
  exact (P202.LocalOrientation.generator_map_iff ℤ e k).mpr
    ((P202.LocalOrientation.generator_iff_isUnit ℤ k).mpr hk)

lemma affine_push (s : Simplex X (n+1)) (k : ℤ) (c : cycles A (n+1))
    (hc : c.val = Finsupp.single s k) (f : simplexPair (n+1) ⟶ (⟨X,A⟩ : Pair))
    (hf : f.map.hom = simplexEquiv X (n+1) s) :
    (relativeHomologyFunctor ℤ ℤ ((n+1 : ℕ) : ℤ)).map f
      (affineClassLinear ℤ ℤ (n+1) k) = ordinaryClass X A n c := by
  let i : ℤ := (n+1 : ℕ)
  let t := relativeMap (ordinaryFunctor ℤ ℤ) f
  let a := affineCycleMap ℤ ℤ (n+1) k
  have hchain : ((chainMap ℤ ℤ f.map).f (n+1)).hom (affineChain ℤ (n+1) k) = c.val := by
    rw [hc, affineChain,P202.SingularChains.chainMap_single]
    congr 1
    apply (simplexEquiv X (n+1)).injective
    rw [P202.SingularChains.simplexEquiv_postcomp, affineSimplex,hf]
    erw [Equiv.apply_symm_apply]
    rfl
  have hcy : HomologicalComplex.cyclesMap t i a = ordinaryCycle c := by
    apply (ModuleCat.mono_iff_injective ((complexOf X A).iCycles i)).mp inferInstance
    have h := congrArg (fun g => g a) (HomologicalComplex.cyclesMap_i t i)
    simp only [ModuleCat.comp_apply] at h
    rw [h]
    have hv : (ordinary ℤ ℤ (simplexPair (n+1))).iCycles i a =
        relativeAffineChain ℤ ℤ (n+1) k := by
      change (affineCycleMap ℤ ℤ (n+1) ≫
        (ordinary ℤ ℤ (simplexPair (n+1))).iCycles i) k = _
      simp only [i, affineCycleMap, HomologicalComplex.liftCycles_i]
      rfl
    change t.f i ((ordinary ℤ ℤ (simplexPair (n+1))).iCycles i a) = _
    rw [hv]
    unfold i
    rw [ordinaryCycle_val,projected_eq]
    have he := relativeChainProjection_map f (n+1) (affineChain ℤ (n+1) k)
    rw [hchain] at he
    exact he
  have hn := congrArg (fun g => g a) (HomologicalComplex.homologyπ_naturality t i)
  simp only [ModuleCat.comp_apply] at hn
  rw [hcy] at hn
  exact hn

lemma rank_one_generator {R : Type} [CommRing R] {G T : Type} [AddCommGroup G] [Module R G]
    [AddCommGroup T] [Module R T] (e : G ≃ₗ[R] R) (f : G →ₗ[R] T)
    (a : G) (ha : IsGenerator R (f a)) : IsGenerator R a := by
  obtain ⟨b,hb⟩ := ha.2 (f (e.symm 1))
  change b • f a = _ at hb
  have h : (e a * b) • f a = (1 : R) • f a := by
    rw [mul_smul,hb,← f.map_smul,one_smul]
    congr 1
    apply e.injective
    rw [e.map_smul,e.apply_symm_apply,smul_eq_mul,mul_one]
  exact (P202.LocalOrientation.generator_map_iff R e a).mp
    ((P202.LocalOrientation.generator_iff_isUnit R _).mpr
      ⟨⟨e a,b,ha.1 h,(mul_comm _ _).trans (ha.1 h)⟩,rfl⟩)

section Generator
variable {hn : M.dim = n+1} (D : LocalData M o u hn x)

def LocalData.coord (y : M) := D.P (u y - u x)
def LocalData.patch := interior {y : M | D.coord y = 0 → y = x}

lemma LocalData.mem_patch : x ∈ D.patch :=
  mem_interior_iff_mem_nhds.mpr D.isolated

lemma LocalData.maps_patch (hu : Embedded M u) (t : Delta (n+1)) :
    simplexEquiv (space M) (n+1) D.s t ∈ D.patch := by
  have hc : Continuous D.coord :=
    D.P.continuous_of_finiteDimensional.comp (hu.2.1.continuous.sub continuous_const)
  by_cases h : centered D.r t = 0
  · obtain ⟨w,hw⟩ := D.center
    have hw' : centered D.r w = 0 := by rw [← D.formula,hw,sub_self,map_zero]
    have he : t = w := by
      ext j
      exact (weights_of_zero D.pos t h j).trans (weights_of_zero D.pos w hw' j).symm
    rw [he,hw]
    exact D.mem_patch
  · have ht : D.coord (simplexEquiv (space M) (n+1) D.s t) ≠ 0 := fun he => h ((D.formula t).symm.trans he)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(isOpen_ne_fun hc continuous_const).mem_nhds ht] with y hy
    exact fun he => (hy he).elim

abbrev LocalData.base : D.patch := ⟨x,D.mem_patch⟩

def LocalData.onPatch (hu : Embedded M u) :
    localPair D.patch D.base ⟶ localPair (V (n+1)) 0 where
  map := TopCat.ofHom ⟨fun y => D.coord y.val,
    (D.P.continuous_of_finiteDimensional.comp
      (hu.2.1.continuous.sub continuous_const)).comp continuous_subtype_val⟩
  mapsTo := fun y hy he => hy (Subtype.ext ((show D.coord y.val = 0 → y.val = x
    from interior_subset y.property) he))

def LocalData.intoPatch (hu : Embedded M u) :
    simplexPair (n+1) ⟶ localPair D.patch D.base where
  map := TopCat.ofHom ⟨fun t => ⟨simplexEquiv (space M) (n+1) D.s t,D.maps_patch hu t⟩,
    (simplexEquiv (space M) (n+1) D.s).continuous.subtype_mk _⟩
  mapsTo := by
    intro t ht he
    have h : simplexEquiv (space M) (n+1) D.s t = x := congrArg Subtype.val he
    apply (centeredPair (n+1) D.pos).mapsTo ht
    rw [centeredPair_apply,← D.formula,h,sub_self,map_zero]

lemma LocalData.k_unit : IsUnit D.k := by
  have h := o.unit x D.b
  rw [← D.sign] at h
  rcases eq_or_eq_neg_of_abs_eq h with he|he
  · have : D.k = 1 := by exact_mod_cast he
    rw [this]; exact isUnit_one
  · have : D.k = -1 := by exact_mod_cast he
    rw [this]; exact isUnit_one.neg

/-- Factor the Euclidean generator through the punctured chart. The source
local group has rank one, so a class mapping to a generator is primitive. -/
lemma LocalData.generator (hu : Embedded M u) (hx : x ∉ bd M) :
    IsGenerator ℤ (ordinaryClass (space M) ({x}ᶜ) n D.cycle) := by
  let F := relativeHomologyFunctor ℤ ℤ ((n+1 : ℕ) : ℤ)
  let inc := openLocalInclusion D.patch D.base
  have hi : IsIso (F.map inc) := P202.LocalOrientation.openLocalInclusion_isIso ℤ
    D.patch isOpen_interior D.base (n+1)
  let i := (asIso (F.map inc)).toLinearEquiv
  let a := affineClassLinear ℤ ℤ (n+1) D.k
  have hf : (D.intoPatch hu ≫ inc).map.hom = simplexEquiv (space M) (n+1) D.s := rfl
  rw [← affine_push D.s D.k D.cycle rfl (D.intoPatch hu ≫ inc) hf,
    CategoryTheory.Functor.map_comp,ModuleCat.comp_apply]
  apply (P202.LocalOrientation.generator_map_iff ℤ i _).mpr
  obtain ⟨e⟩ := (P202.LocalOrientation.localHomology ℤ (n+1) (Interior (bd M))
    (interiorAtlas hn) ⟨x,hx⟩ (n+1)).1 rfl
  let j := (excisionAt M ⟨x,hx⟩ (n+1)).symm
  apply rank_one_generator ((i.trans j).trans e) (F.map (D.onPatch hu)).hom
  have hcomp : D.intoPatch hu ≫ D.onPatch hu = centeredPair (n+1) D.pos := by
    apply PairMap.ext
    ext t
    exact (D.formula t).trans (centeredPair_apply D.pos t).symm
  have he : F.map (D.onPatch hu) (F.map (D.intoPatch hu) a) =
      F.map (centeredPair (n+1) D.pos) a := by
    rw [← hcomp,CategoryTheory.Functor.map_comp]
    rfl
  change IsGenerator ℤ (F.map (D.onPatch hu) (F.map (D.intoPatch hu) a))
  rw [he]
  have hh : IsIso (F.map (centeredPair (n+1) D.pos)) := centeredPair_isIso D.pos _
  exact (P202.LocalOrientation.generator_map_iff ℤ
    (asIso (F.map (centeredPair (n+1) D.pos))).toLinearEquiv a).mpr
      (affine_generator _ D.k_unit)

end Generator

lemma localChoice_generator {hn : M.dim = n+1} (hu : Embedded M u)
    (D : ∀ x : M, x ∉ bd M → LocalData M o u hn x) (p : Interior (bd M)) :
    IsGenerator ℤ (localChoice D p) :=
  (P202.LocalOrientation.generator_map_iff ℤ (excisionAt M p (n+1)).symm _).mpr
    ((D p.val p.property).generator hu p.property)

theorem exists_of_ball_values [CompactSpace M] (hn : M.dim = n+1) (hu : Embedded M u)
    (D : ∀ x : M, x ∉ bd M → LocalData M o u hn x)
    (h : ∀ p : Interior (bd M), ∃ B : CoordinateBall (interiorAtlas hn), p ∈ B.interior ∧
      ∃ g : SupportedGroup ℤ (Interior (bd M)) B.closed (n+1),
        ∀ (q : Interior (bd M)) (hq : q ∈ B.interior),
          restrictPoint ℤ (B.interior_subset_closed hq) (n+1) g = localChoice D q) :
    ∃ z : H (X := space M) (bd M) (n+1), NormalMapSpec.Fundamental M o u hn z := by
  apply exists_of_compatible hn D
  refine ⟨localChoice_generator hu D, ?_⟩
  intro p
  obtain ⟨B,hp,g,hg⟩ := h p
  refine ⟨B,hp,g,?_,hg⟩
  apply (P202.LocalOrientation.generator_map_iff ℤ
    (P202.LocalOrientation.ballPointEquiv P202.LocalOrientation.ballRestriction ℤ B hp) g).mp
  change IsGenerator ℤ (restrictPoint ℤ (B.interior_subset_closed hp) (n+1) g)
  rw [hg p hp]
  exact localChoice_generator hu D p


section ChartValues
open P202.LocalOrientation JointTopology.Orientation
variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  {A : P202Specs.LocalOrientation.Manifold n Y}

abbrev FH (n : ℕ) := relativeHomologyFunctor ℤ ℤ (n : ℤ)

/-- Express a local class in coordinates translated to send the marked point to zero. -/
def chartValue (A : P202Specs.LocalOrientation.Manifold n Y)
    (c : Chart n Y) (p : c.source) :
    LocalGroup ℤ Y p.val n ≃ₗ[ℤ] LocalGroup ℤ (V n) 0 n := by
  have : IsIso ((FH n).map (chartInclusion c p)) := chartExcision ℤ n Y A c p n
  have : IsIso ((FH n).map (JointTopology.OrientationSpec.centered c p)) := centered_iso c p ℤ
  exact (asIso ((FH n).map (chartInclusion c p))).toLinearEquiv.symm.trans
    (asIso ((FH n).map (JointTopology.OrientationSpec.centered c p))).toLinearEquiv

omit [T2Space Y] in
lemma chartValue_apply (A : P202Specs.LocalOrientation.Manifold n Y)
    (c : Chart n Y) (p : c.source) (z : relativeHomology ℤ ℤ (chartLocalPair c p) n) :
    chartValue A c p ((FH n).map (chartInclusion c p) z) =
      (FH n).map (JointTopology.OrientationSpec.centered c p) z := by
  have : IsIso ((FH n).map (chartInclusion c p)) := chartExcision ℤ n Y A c p n
  let e := (asIso ((FH n).map (chartInclusion c p))).toLinearEquiv
  exact congrArg ((FH n).map (JointTopology.OrientationSpec.centered c p)) (e.symm_apply_apply z)

lemma chartValue_ball (B : CoordinateBall A) (g : SupportedGroup ℤ Y B.closed n)
    (y z : Y) (hy : y ∈ B.interior) (hz : z ∈ B.interior) :
    chartValue A B.chart ⟨y,hy.1⟩ (restrictPoint ℤ (B.interior_subset_closed hy) n g) =
    chartValue A B.chart ⟨z,hz.1⟩ (restrictPoint ℤ (B.interior_subset_closed hz) n g) := by
  let j := openSupportInclusion B.chart.source B.closed
  have : IsIso ((FH n).map j) := openSupportInclusion_isIso ℤ B.chart.source
    B.chart.open_source B.closed (ball_closed_closed B) (fun _ h => h.1) n
  obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective ((FH n).map j)).mp inferInstance g
  have eval (w : Y) (hw : w ∈ B.interior) :
      chartValue A B.chart ⟨w,hw.1⟩
        (restrictPoint ℤ (B.interior_subset_closed hw) n ((FH n).map j a)) =
      (FH n).map (onBall B w hw ≫ JointTopology.OrientationSpec.centered B.chart ⟨w,hw.1⟩) a := by
    have sq : j ≫ pointMap (B.interior_subset_closed hw) =
        onBall B w hw ≫ chartInclusion B.chart ⟨w,hw.1⟩ := PairMap.ext _ _ rfl
    change chartValue A B.chart ⟨w,hw.1⟩
      ((FH n).map (pointMap _) ((FH n).map j a)) = _
    rw [← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp,sq,
      CategoryTheory.Functor.map_comp,ModuleCat.comp_apply,chartValue_apply,
      CategoryTheory.Functor.map_comp,ModuleCat.comp_apply]
  rw [eval y hy,eval z hz]
  exact congrArg (fun f => f a)
    (P202.PrismHomotopy.relativeHomology ℤ ℤ (ballHomotopy B y z hy hz) n).1

lemma orientation_of_chartValues (l : LocalChoice ℤ n Y)
    (gen : ∀ p, IsGenerator ℤ (l p))
    (h : ∀ p : Y, ∃ (c : Chart n Y) (_ : c ∈ A.atlas) (hp : p ∈ c.source),
      ∀ᶠ q in 𝓝 p, ∀ hq : q ∈ c.source,
        chartValue A c ⟨q,hq⟩ (l q) = chartValue A c ⟨p,hp⟩ (l p)) :
    IsOrientation ℤ A l := by
  refine ⟨gen,?_⟩
  intro p
  obtain ⟨c,hc,hp,hl⟩ := h p
  obtain ⟨U,hU,ho,hpU⟩ := mem_nhds_iff.mp hl
  obtain ⟨B,rfl,_,hb,hsub⟩ :=
    P202.CompactOrientation.fixedChart_ball_basis A c hc p hp ho hpU
  let e := ballPointEquiv ballRestriction ℤ B hb
  let g := e.symm (l p)
  have hg : restrictPoint ℤ (B.interior_subset_closed hb) n g = l p := e.apply_symm_apply _
  refine ⟨B,hb,g,(generator_map_iff ℤ e.symm _).mpr (gen p),?_⟩
  intro q hq
  apply (chartValue A B.chart ⟨q,hq.1⟩).injective
  rw [chartValue_ball B g q p hq hb,hg]
  exact (hU (hsub (B.interior_subset_closed hq)) hq.1).symm

end ChartValues

end IndexGeometry.TOP08.Surgery.Fundamental
end

noncomputable section
namespace IndexGeometry.TOP08.Surgery.Fundamental
open CategoryTheory P202Specs.SingularChains P202Specs.RelativeSingularChains
open PDSpec LocalSpec.Singular LocalCoefficients.Singular
open IndexGeometry.GEO12 IndexGeometry.TOP05.BordismSpec NormalMapSpec NormalSpec
open scoped Manifold ContDiff Topology
open SmoothManifolds.ModelData Filter
open P202Specs.RelativeFundamentalClass P202Specs.LocalOrientation P202Specs.SpheresDisks
open P202.SpheresDisks
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
variable {n d : ℕ} {M : Manifold} {o : GEO12.Orientation M} {u : M → V d}

open JointTopology.Orientation JointTopology.LinearSignSpec
open private smaller smallerIso from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DChartSign
open JointTopology.DChartSign
section
variable {hn : M.dim = n+1} {p : Interior (bd M)}
   (D : LocalData M o u hn p.val) (c : Chart (n+1) (Interior (bd M))) (hp : p ∈ c.source)

def transition {m : ℕ} {hn : M.dim = m} {p : Interior (bd M)}
    (D : LocalData M o u hn p.val) (c : Chart m (Interior (bd M))) (hp : p ∈ c.source)
    (v : V m) := D.P (u (c.symm (shift c ⟨p,hp⟩ v)).val - u p.val)

def coordGen (n : ℕ) {r : ℝ} (hr : 0 < r) (k : ℤ) :=
  (FH n).map (centeredPair n hr) (affineClassLinear ℤ ℤ n k)

/-- On a common neighborhood of the center the projected coordinates and
their derivative induce the same local homology map. -/
lemma transition_value (hu : Embedded M u) (L : V (n+1) ≃L[ℝ] V (n+1))
    (hL : JointTopology.ChartSignSpec.Germ (transition (p := p) D c hp) L)
    (Dall : ∀ y : M, y ∉ bd M → LocalData M o u hn y)
    (hD : Dall p.val p.property = D) :
    (FH (n+1)).map (induced L)
      (chartValue (interiorAtlas hn) c ⟨p,hp⟩ (localChoice Dall p)) = coordGen _ D.pos D.k := by
  let a : c.source := ⟨p,hp⟩
  let U := domain c a
  let g := fun v : V (n+1) => (c.symm (shift c a v)).val
  have h0 : shift c a 0 = c p := Subtype.ext (zero_add _)
  have hc : ContinuousAt g 0 :=
    continuous_subtype_val.continuousAt.comp
      ((c.continuousAt_symm (h0.symm ▸ c.map_source hp)).comp
        (((continuous_id.add continuous_const).subtype_mk _).continuousAt))
  have hg : g 0 = p.val := by unfold g; rw [h0,c.left_inv hp]
  obtain ⟨W,hW,ho,hw⟩ := mem_nhds_iff.mp (hc.preimage_mem_nhds
    (show D.patch ∈ 𝓝 (g 0) by rw [hg]; exact isOpen_interior.mem_nhds D.mem_patch))
  let B : JointTopology.ChartSignSpec.Patch (V (n+1)) :=
    ⟨W ∩ U.carrier,ho.inter U.isOpen,hw,U.origin⟩
  have hs : B.carrier ⊆ U.carrier := Set.inter_subset_right
  let t := smaller (B := B) (U := U) hs ≫ (chartIso c a).inv
  let j := t ≫ chartInclusion c a
  let q : B.cut.excised ⟶ localPair D.patch D.base :=
    ⟨TopCat.ofHom ⟨fun v => ⟨(j.map v).val,hW (show v.val ∈ W from
        (show v.val ∈ B.carrier from not_not.mp v.property).1)⟩,
      (continuous_subtype_val.comp j.map.hom.continuous).subtype_mk _⟩,
      fun v hv he => j.mapsTo hv (Subtype.ext (congrArg (fun y : D.patch => y.val) he))⟩
  let F := FH (n+1)
  have hi : IsIso (F.map (smaller (B := B) (U := U) hs)) :=
    smallerIso ℤ (B := B) (U := U) hs _
  have hj : IsIso (F.map j) := by
    have : IsIso (F.map (chartInclusion c a)) :=
      P202.LocalOrientation.chartExcision ℤ _ _ (interiorAtlas hn) c a _
    unfold j t
    rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]
    infer_instance
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective (F.map j)).mp inferInstance (localChoice Dall p)
  have hval : chartValue (interiorAtlas hn) c a (localChoice Dall p) =
      F.map B.cut.inclusion z := by
    rw [← hz]
    unfold j
    rw [CategoryTheory.Functor.map_comp,ModuleCat.comp_apply,chartValue_apply,
      ← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp]
    have eq : t ≫ JointTopology.OrientationSpec.centered c a = B.cut.inclusion := by
      have he : JointTopology.OrientationSpec.centered c a =
          (chartIso c a).hom ≫ U.cut.inclusion := PairMap.ext _ _ rfl
      rw [he]
      unfold t
      rw [Category.assoc,Iso.inv_hom_id_assoc]
      exact PairMap.ext _ _ rfl
    rw [eq]
    rfl
  let inc := openLocalInclusion D.patch D.base
  have he : F.map q z = F.map (D.intoPatch hu) (affineClassLinear ℤ ℤ (n+1) D.k) := by
    have hi' : IsIso (F.map inc) := P202.LocalOrientation.openLocalInclusion_isIso ℤ
      D.patch isOpen_interior D.base (n+1)
    apply (ModuleCat.mono_iff_injective (F.map inc)).mp inferInstance
    have sq : q ≫ inc = j ≫ interiorLocalInclusion (bd M) p := PairMap.ext _ _ rfl
    rw [← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp,sq,
      CategoryTheory.Functor.map_comp,ModuleCat.comp_apply,hz,
      ← ModuleCat.comp_apply (F.map (D.intoPatch hu)),← CategoryTheory.Functor.map_comp]
    exact ((localChoice_value Dall p).trans (congrArg (fun d : LocalData M o u hn p.val =>
      ordinaryClass (space M) ({p.val}ᶜ) n d.cycle) hD)).trans
      (affine_push D.s D.k D.cycle rfl (D.intoPatch hu ≫ inc) rfl).symm
  have hlin := (linearization ℤ _ _ _ L hL B (q ≫ D.onPatch hu) (fun _ => rfl)
    ((n+1 : ℕ) : ℤ)).2
  have hcomp : D.intoPatch hu ≫ D.onPatch hu = centeredPair (n+1) D.pos := by
    apply PairMap.ext
    ext t
    exact (D.formula t).trans (centeredPair_apply D.pos t).symm
  change F.map (induced L) (chartValue (interiorAtlas hn) c a _) = _
  rw [hval]
  erw [← ModuleCat.comp_apply]
  change F.map (q ≫ D.onPatch hu) = F.map B.cut.inclusion ≫ F.map (induced L) at hlin
  rw [← hlin,CategoryTheory.Functor.map_comp,ModuleCat.comp_apply,he,
    ← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp,hcomp]
  rfl
end

def detSign (L : V n ≃L[ℝ] V n) : ℤ :=
  if 0 < (LinearEquiv.det L.toLinearEquiv).val then 1 else -1

lemma linear_sign (L : V n ≃L[ℝ] V n) (z : LocalGroup ℤ (V n) 0 n) :
    (FH n).map (induced L) z = detSign L • z := by
  let b := JointTopology.OrientationSpec.frame n
  obtain ⟨g,⟨hg,hgen⟩,_⟩ := JointTopology.DLinearSign.generators ℤ n (V n) b 1
  have h := JointTopology.DLinearSign.action ℤ n _ _ b b L 1 1 g g hg hg
  have hs : sign ((b.trans L).trans b.symm) = detSign L := by
    unfold sign detSign
    rw [show LinearEquiv.det ((b.trans L).trans b.symm).toLinearEquiv =
      LinearEquiv.det L.toLinearEquiv from LinearEquiv.det_conj _ b.toLinearEquiv.symm]
  rw [hs,Units.val_one,one_mul,one_mul] at h
  obtain ⟨k,hk⟩ := hgen.2 z
  have hk' : k • g = z := (int_smul_eq_zsmul _ k g).symm.trans hk
  rw [← hk',map_zsmul,h,smul_comm]

lemma coordGen_scale {r : ℝ} (hr : 0 < r) (k : ℤ) :
    coordGen n hr k = k • coordGen n zero_lt_one 1 := by
  let e : V n ≃L[ℝ] V n :=
    (LinearEquiv.smulOfUnit (M := V n) (Units.mk0 r hr.ne')).toContinuousLinearEquiv
  have he : centeredPair n hr = centeredPair n zero_lt_one ≫ induced e := by
    apply PairMap.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro t
    change (centeredPair n hr).map t = e ((centeredPair n zero_lt_one).map t)
    rw [centeredPair_apply,centeredPair_apply]
    change centered r t = r • centered 1 t
    ext i
    simp [centered]
  have hsign : detSign e = 1 := by
    apply ite_eq_left
    rw [LinearEquiv.coe_det]
    change 0 < LinearMap.det (r • (LinearMap.id : V n →ₗ[ℝ] V n))
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
    positivity
  unfold coordGen
  rw [he,CategoryTheory.Functor.map_comp,ModuleCat.comp_apply,linear_sign,hsign,one_smul]
  have hk : affineClassLinear ℤ ℤ n k = k • affineClassLinear ℤ ℤ n 1 := by
    rw [← map_zsmul]
    simp
  rw [hk,map_zsmul]

lemma chart_eq_of_transition {hn : M.dim = n+1} (hu : Embedded M u)
    (D : ∀ y : M, y ∉ bd M → LocalData M o u hn y)
    (c : Chart (n+1) (Interior (bd M))) (p : Interior (bd M)) (hp : p ∈ c.source)
    (L : V (n+1) ≃L[ℝ] V (n+1))
    (hL : JointTopology.ChartSignSpec.Germ (transition (p := p) (D p.val p.property) c hp) L) :
    chartValue (interiorAtlas hn) c ⟨p,hp⟩ (localChoice D p) =
      (detSign L * (D p.val p.property).k) • coordGen (n+1) zero_lt_one 1 := by
  have h := transition_value (p := p) (D p.val p.property) c hp hu L hL D rfl
  rw [linear_sign,coordGen_scale] at h
  have he : detSign L * detSign L = 1 := by unfold detSign; split <;> norm_num
  rw [mul_smul,← h,← mul_smul,he,one_smul]

open P202.RelativeFundamentalClass.Geometry SmoothManifolds.BoundaryData
lemma inside_chart (n : ℕ) (k : SmoothManifolds.ModelKind) (p : ModelSpace n k)
    (hp : p.val ∉ modelFace n k) :
    ∃ c : ModelChart n .euclidean (ModelSpace n k), p ∈ c.source ∧
      ∀ q ∈ c.source, (c q).val = q.val := by
  cases k with
  | euclidean => exact ⟨(Homeomorph.refl _).toOpenPartialHomeomorph,Set.mem_univ p,fun _ _ => rfl⟩
  | halfSpace =>
    refine ⟨halfSpaceInteriorChart n,(halfSpaceInteriorChart_source n p).mpr hp,?_⟩
    cases n with
    | zero => exact fun _ _ => rfl
    | succ n =>
      intro q hq
      simp only [halfSpaceInteriorChart,halfSpacePositiveChart,OpenPartialHomeomorph.trans_source,
        Set.mem_inter_iff,Set.mem_preimage] at hq ⊢
      simp only [OpenPartialHomeomorph.trans_apply]
      have hh {U : TopologicalSpace.Opens (HalfSpace (n+1))} {hu : Nonempty U}
          (h : q ∈ (U.openPartialHomeomorphSubtypeCoe hu).symm.source) :
          ((U.openPartialHomeomorphSubtypeCoe hu).symm q).val = q :=
        (U.openPartialHomeomorphSubtypeCoe hu).right_inv h
      exact congrArg Subtype.val (hh hq.1)

abbrev modelChart (M : Manifold) (x : M) := chartAt (ModelSpace M.dim M.kind) x
def Adapted (M : Manifold) (x : M) (c : Chart M.dim (Interior (bd M))) :=
  ∀ y ∈ c.source, y.val ∈ (modelChart M x).source ∧
    (c y).val = extChartAt M.model x y.val

lemma adapted_exists (M : Manifold) (p : Interior (bd M)) :
    ∃ c : Chart M.dim (Interior (bd M)), p ∈ c.source ∧ Adapted M p.val c := by
  let U : TopologicalSpace.Opens M := ⟨(bd M)ᶜ,(closed_bd M).isOpen_compl⟩
  let c := modelChart M p.val
  have hp : p.val ∈ c.source := mem_chart_source _ _
  have h : (c p.val).val ∉ modelFace M.dim M.kind := by
    intro h
    apply p.property
    apply (Set.ext_iff.mp (bd_eq M) p.val).mpr
    exact (SmoothManifolds.intrinsicBoundary_iff_chart M.presentation c
      (M.compatible (chart_mem_atlas _ _)) p.val hp).mpr h
  obtain ⟨a,ha,he⟩ := inside_chart _ _ (c p.val) h
  refine ⟨(c.subtypeRestr (s := U) ⟨p⟩).trans a,?_,?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    constructor
    · simpa only [OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage] using hp
    · rw [OpenPartialHomeomorph.subtypeRestr_coe]
      exact ha
  · intro y hy
    rw [OpenPartialHomeomorph.trans_source] at hy
    refine ⟨?_,?_⟩
    · simpa only [OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage] using hy.1
    · rw [OpenPartialHomeomorph.trans_apply, he _ hy.2, OpenPartialHomeomorph.subtypeRestr_coe,
        extChartAt_coe, Function.comp_apply,M.inclusion]
      rfl

open scoped Classical

abbrev triv (M : Manifold) (x : M) := trivializationAt (V M.dim) (TangentSpace M.model) x

def chartFrame (M : Manifold) (x y : M) : Frame M y :=
  if h : y ∈ (triv M x).baseSet then (triv M x).basisAt (Pi.basisFun ℝ _) h
  else Pi.basisFun ℝ _

lemma chartFrame_on (M : Manifold) (x : M) :
    FrameOn M (triv M x).baseSet (chartFrame M x) := by
  intro i
  apply ((triv M x).contMDiffOn_localFrame_baseSet (I := M.model) ∞ (Pi.basisFun ℝ _) i).congr
  intro y hy
  apply congrArg (fun v : Tangent M y => (⟨y,v⟩ : TangentBundle M.model M))
  change chartFrame M x y i = (triv M x).localFrame (Pi.basisFun ℝ _) i y
  simp only [chartFrame,Bundle.Trivialization.localFrame,dite_eq_left hy]

lemma chartFrame_val (M : Manifold) (x y : M) (hy : y ∈ (modelChart M x).source)
    (i : Fin M.dim) :
    chartFrame M x y i = (triv M x).symmL ℝ y (Pi.single i 1) := by
  have hb : y ∈ (triv M x).baseSet := hy
  rw [chartFrame,dite_eq_left hb,Bundle.Trivialization.basisAt,Module.Basis.map_apply,Pi.basisFun_apply]
  rw [Bundle.Trivialization.linearEquivAt_symm_apply,Bundle.Trivialization.symmL_apply _ hb]


def frameChange {y : M} (a b : Frame M y) : (V M.dim) ≃L[ℝ] (V M.dim) :=
  (a.equivFun.symm.trans b.equivFun).toContinuousLinearEquiv

lemma frameChange_single {y : M} (a b : Frame M y) (i : Fin M.dim) :
    frameChange a b (Pi.single i 1) = b.equivFun (a i) := by
  change b.equivFun (a.equivFun.symm (Pi.single i 1)) = _
  rw [Module.Basis.equivFun_symm_apply]
  simp [Pi.single_apply]

lemma frameChange_det {y : M} (a b : Frame M y) :
    (LinearEquiv.det (frameChange a b).toLinearEquiv).val = (b.toMatrix a).det := by
  rw [LinearEquiv.coe_det,← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin M.dim))]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, Pi.basisFun_apply]
  exact congrFun (frameChange_single a b j) i

lemma frame_orientation {p : M} (D : LocalData M o u (show M.dim = M.dim from rfl) p)
    (a : Frame M p) :
    ((detSign (frameChange a D.b) * D.k : ℤ) : ℝ) = o.sign p a := by
  rw [Int.cast_mul,D.sign,o.change p D.b a]
  simp only [detSign,frameChange_det]
  split <;> simp

lemma projected_derivative {p : M} (D : LocalData M o u (show M.dim = M.dim from rfl) p) :
    D.P.comp (derivative M u p) = D.b.equivFun.toLinearMap := by
  apply D.b.ext
  intro i
  rw [LinearMap.comp_apply,D.frame]
  ext j
  simp [Pi.single_apply,eq_comm]

lemma chart_deriv (hu : Embedded M u) (x y : M) (hy : y ∈ (modelChart M x).source)
    (hi : y ∉ bd M) (D : LocalData M o u (show M.dim = M.dim from rfl) y) :
    let e := extChartAt M.model x
    let f := fun v => D.P (u (e.symm v))
    ContDiffAt ℝ ∞ f (e y) ∧
    HasFDerivAt f (frameChange (chartFrame M x y) D.b).toContinuousLinearMap (e y) := by
  intro e f
  have hin : M.model.IsInteriorPoint y := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]; exact hi
  have hs : y ∈ e.source := by rw [show e = extChartAt M.model x from rfl,extChartAt_source]; exact hy
  have hn : e.target ∈ 𝓝 (e y) := mem_interior_iff_mem_nhds.mp
    ((ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := M.model) (n := ∞)
      (by simp) (chart_mem_atlas _ x) hy).mp hin)
  have he : ContMDiffAt 𝓘(ℝ,V M.dim) M.model ∞ e.symm (e y) :=
    (contMDiffWithinAt_extChartAt_symm_target x (e.map_source hs)).contMDiffAt hn
  let g := u ∘ e.symm
  have hg : ContDiffAt ℝ ∞ g (e y) := ((hu.1 _).comp (e y) he).contDiffAt
  let P := D.P.toContinuousLinearMap
  have hf : ContDiffAt ℝ ∞ f (e y) := P.contDiff.contDiffAt.comp _ hg
  refine ⟨hf,?_⟩
  have hd := P.hasFDerivAt.comp (e y) (hg.differentiableAt (by simp)).hasFDerivAt
  have hL : P.comp (fderiv ℝ g (e y)) = (frameChange (chartFrame M x y) D.b).toContinuousLinearMap := by
    apply ContinuousLinearMap.coe_injective
    apply (Pi.basisFun ℝ (Fin M.dim)).ext
    intro i
    rw [Pi.basisFun_apply]
    change D.P (fderiv ℝ g (e y) (Pi.single i 1)) = frameChange _ _ _
    rw [frameChange_single,chartFrame_val M x y hy]
    have hr : Set.range M.model ∈ 𝓝 (e y) :=
      Filter.mem_of_superset hn (extChartAt_target_subset_range x)
    have hm : (mfderiv 𝓘(ℝ,V M.dim) 𝓘(ℝ,V d) g (e y) (Pi.single i 1 : V M.dim) : V d) =
        fderiv ℝ g (e y) (Pi.single i 1) := by rw [mfderiv_eq_fderiv]; rfl
    rw [← hm]
    unfold g
    rw [mfderiv_comp (e y) (hu.1.mdifferentiable (by simp) _) (he.mdifferentiableAt (by simp)),
      ← mfderivWithin_of_mem_nhds hr]
    have ht := TangentBundle.symmL_trivializationAt (I := M.model) hy
    have hv := DFunLike.congr_fun (projected_derivative D) ((triv M x).symmL ℝ y (Pi.single i 1))
    rw [← ht]
    change D.P (derivative M u (e.symm (e y)) _) = _
    rw [e.left_inv hs]
    exact hv
  rw [hL] at hd
  exact hd

lemma transition_germ (hu : Embedded M u) (x : M) (c : Chart M.dim (Interior (bd M)))
    (hc : Adapted M x c) (q : Interior (bd M)) (hq : q ∈ c.source)
    (D : LocalData M o u (show M.dim = M.dim from rfl) q.val) :
    JointTopology.ChartSignSpec.Germ (transition (p := q) D c hq)
      (frameChange (chartFrame M x q.val) D.b) := by
  let e := extChartAt M.model x
  let f := fun v => D.P (u (e.symm v))
  let a : c.source := ⟨q,hq⟩
  let t := fun v : V M.dim => v + e q.val
  have ht : t 0 = e q.val := zero_add _
  have h0 : shift c a 0 = c q := Subtype.ext (zero_add _)
  have hshift : Continuous (shift c a) :=
    (continuous_id.add continuous_const).subtype_mk _
  have hagree : transition (p := q) D c hq =ᶠ[𝓝 0] fun v => f (t v) - D.P (u q.val) := by
    filter_upwards [hshift.continuousAt.preimage_mem_nhds
      (show c.target ∈ 𝓝 (shift c a 0) by rw [h0]; exact c.open_target.mem_nhds (c.map_source hq))]
      with v hv
    let y := c.symm (shift c a v)
    have hy : y ∈ c.source := c.map_target hv
    have hye : e y.val = t v := by
      rw [show e y.val = (c y).val from (hc y hy).2.symm,show c y = _ from c.right_inv hv]
      change v + (c q).val = v + e q.val
      rw [(hc q hq).2]
    have hys : y.val ∈ e.source := by
      rw [show e = extChartAt M.model x from rfl,extChartAt_source]
      exact (hc y hy).1
    change D.P (u y.val - u q.val) = D.P (u (e.symm (t v))) - _
    rw [← hye,e.left_inv hys,map_sub]
  have hd := chart_deriv hu x q.val (hc q hq).1 q.property D
  have hft : ContDiffAt ℝ ∞ f (t 0) := ht.symm ▸ hd.1
  have hfd : HasFDerivAt f (frameChange (chartFrame M x q.val) D.b).toContinuousLinearMap
      (t 0) := by rw [ht]; exact hd.2
  have ht' : HasFDerivAt t (ContinuousLinearMap.id ℝ _) 0 :=
    (hasFDerivAt_id _).add_const _
  refine ⟨?_,?_,?_⟩
  · change D.P (u (c.symm (shift c a 0)).val - u q.val) = 0
    rw [h0,c.left_inv hq,sub_self,map_zero]
  · exact (((hft.comp 0 (contDiffAt_id.add contDiffAt_const)).sub contDiffAt_const).of_le
      (by simp)).congr_of_eventuallyEq hagree
  · exact ((hfd.comp 0 ht').sub_const _).congr_of_eventuallyEq hagree

lemma frame_sign_near (o : GEO12.Orientation M) (x : M) :
    ∀ᶠ y in 𝓝 x, o.sign y (chartFrame M x y) = o.sign x (chartFrame M x x) := by
  have hx : x ∈ (triv M x).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have h := (o.continuous _ (triv M x).open_baseSet _ (chartFrame_on M x)).continuousAt
    ((triv M x).open_baseSet.mem_nhds hx)
  filter_upwards [h.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with y hy
  change dist (o.sign y (chartFrame M x y)) (o.sign x (chartFrame M x x)) < 1 at hy
  rw [Real.dist_eq] at hy
  rcases eq_or_eq_neg_of_abs_eq (o.unit x (chartFrame M x x)) with h1|h1 <;>
    rcases eq_or_eq_neg_of_abs_eq (o.unit y (chartFrame M x y)) with h2|h2 <;>
    (rw [h1,h2] at hy ⊢ <;> norm_num at hy)

/-- The determinant correction converts each signed coefficient to the sign
of the fixed chart frame, which is locally constant. -/
lemma compatible_transitions (hn : M.dim = n) (hu : Embedded M u)
    (D : ∀ y : M, y ∉ bd M → LocalData M o u hn y) (p : Interior (bd M)) :
    ∃ (c : Chart n (Interior (bd M))) (_ : c ∈ (interiorAtlas hn).atlas)
      (hp : p ∈ c.source) (s : ℤ),
      ∀ᶠ q in 𝓝 p, ∀ hq : q ∈ c.source,
        ∃ L : V n ≃L[ℝ] V n,
          JointTopology.ChartSignSpec.Germ (transition (p := q) (D q.val q.property) c hq) L ∧
          detSign L * (D q.val q.property).k = s := by
  subst n
  obtain ⟨c,hp,hc⟩ := adapted_exists M p
  let L := fun q : Interior (bd M) =>
    frameChange (chartFrame M p.val q.val) (D q.val q.property).b
  refine ⟨c,Set.mem_univ _,hp,detSign (L p) * (D p.val p.property).k,?_⟩
  have h : ContinuousAt (fun q : Interior (bd M) => (q.val : M)) p :=
    continuous_subtype_val.continuousAt
  filter_upwards [h.eventually (frame_sign_near o p.val)] with q hq
  intro hy
  refine ⟨L q,transition_germ hu p.val c hc q hy (D q.val q.property),?_⟩
  apply Int.cast_injective (α := ℝ)
  exact (frame_orientation (D q.val q.property) (chartFrame M p.val q.val)).trans
    (hq.trans (frame_orientation (D p.val p.property) (chartFrame M p.val p.val)).symm)

theorem compatible_localChoice {hn : M.dim = n+1} (hu : Embedded M u)
    (D : ∀ y : M, y ∉ bd M → LocalData M o u hn y) :
    IsOrientation ℤ (interiorAtlas hn) (localChoice D) := by
  apply orientation_of_chartValues _ (localChoice_generator hu D)
  intro p
  obtain ⟨c,hc,hp,s,hs⟩ := compatible_transitions hn hu D p
  refine ⟨c,hc,hp,?_⟩
  obtain ⟨A,hA,ha⟩ := hs.self_of_nhds hp
  filter_upwards [hs] with q hq
  intro hy
  obtain ⟨B,hB,hb⟩ := hq hy
  rw [chart_eq_of_transition hu D c q hy B hB, chart_eq_of_transition hu D c p hp A hA,
    ha,hb]

/-- The relative integral fundamental class with the prescribed local simplex tests. -/
theorem exists_fundamental {n d : ℕ} (M : Manifold) (_compact : CompactSpace M)
    (o : GEO12.Orientation M) (u : M → V d) (hu : Embedded M u)
    (h : 2 ≤ n) (hn : M.dim = n) :
    ∃ z : PDSpec.H (X := space M) (bd M) n, NormalMapSpec.Fundamental M o u hn z := by
  cases n with
  | zero => omega
  | succ n =>
    let D := localData M o u hu hn
    exact exists_of_compatible hn D (compatible_localChoice hu D)

end IndexGeometry.TOP08.Surgery.Fundamental
end
