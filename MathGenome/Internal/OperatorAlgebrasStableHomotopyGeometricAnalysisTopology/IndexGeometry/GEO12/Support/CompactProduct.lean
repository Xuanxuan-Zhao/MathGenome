import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ProductOrderReduction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ProductCorners
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ProductEnergy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ProductSumApproximation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ProductHomotopy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ProductFredholm
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ProductTwistIndex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CalkinSymbol
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CompactProduct
import Mathlib.LinearAlgebra.Dual.Lemmas
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftApproximation
import Mathlib.LinearAlgebra.Trace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftLocalizationTools
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

noncomputable section
namespace IndexGeometry.GEO12.CompactProduct
open LinearMap Module
variable {E F H K : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]

namespace Block

/-- Kernel of a horizontal map on the vertical null space. -/
def joint {U : Type} [AddCommGroup U] [Module ℂ U] (a : E →ₗ[ℂ] H) (b : E →ₗ[ℂ] U) :
    (ker a ⊓ ker b : Submodule ℂ E) ≃ₗ[ℂ] ker (a.domRestrict (ker b)) where
  toFun x := ⟨⟨x.val,x.property.2⟩,x.property.1⟩
  invFun y := ⟨y.val.val,y.property,y.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def nullity {U : Type} [AddCommGroup U] [Module ℂ U] (a : E →ₗ[ℂ] H) (b : E →ₗ[ℂ] U) : ℤ :=
  finrank ℂ (ker (a.domRestrict (ker b)))

end Block

open LiftBundleGeometry Psi

variable (d : BundleData)

/-- The section condition for coefficients in the associated vertical kernel.
The rows use the frame at a on the base and the representative q over the base point. -/
def KernelRows (s : d.D.total.sections) : Prop :=
  ∀ q a k, ∃ v : ker d.B, ∀ y, v.val.val y = d.D.rows a q y (s.val _) k

theorem verticalKernel {W : Action d.D.total d.W.total}
    (lift : ∀ s q, VerticalFormula d d.B s (W s) q) (s : d.D.total.sections) :
    s ∈ ker W ↔ KernelRows d s := by
  constructor
  · intro e q a k
    obtain ⟨v,hv,hb⟩ := lift s q a k
    refine ⟨⟨v,?_⟩,hv⟩
    apply Subtype.ext
    funext y
    change (d.B v).val y = 0
    rw [hb, show W s = 0 from e]
    change d.W.rows a q y 0 k = 0
    rw [map_zero]; rfl
  · intro hr
    apply Subtype.ext
    funext m
    change (W s).val m = 0
    rw [← d.Z.onto m]
    let q := (d.Z.rep m).1
    let y := (d.Z.rep m).2
    let a := d.P.π q
    apply (d.W.rows a q y).injective
    rw [map_zero]
    funext k
    obtain ⟨v,hv,hb⟩ := lift s q a k
    obtain ⟨u,hu⟩ := hr q a k
    have e : v = u.val := Subtype.ext (funext fun z => (hv z).trans (hu z).symm)
    rw [← hb, e, show d.B u.val = 0 from u.property]
    rfl

def kernelRow {s : d.D.total.sections} (h : KernelRows d s) (q : d.P.Q)
    (a : d.X) (k : Fin d.E.rank) : ker d.B := (h q a k).choose

theorem kernelTransition {s : d.D.total.sections} (h : KernelRows d s) (q : d.P.Q)
    (g : d.K.G) (a : d.X) (k : Fin d.E.rank) :
    Translates d.L g (kernelRow d h (d.P.right q g) a k).val (kernelRow d h q a k).val := by
  intro y
  unfold kernelRow
  rw [(h q a k).choose_spec, (h (d.P.right q g) a k).choose_spec]
  exact d.D.covariance a q g y s.val k

/-- Rows are a faithful family even when one factor has rank zero. -/
theorem kernelRows_ext {s t : d.D.total.sections} (hs : KernelRows d s) (ht : KernelRows d t)
    (e : ∀ q a k, kernelRow d hs q a k = kernelRow d ht q a k) : s = t := by
  apply Subtype.ext
  funext m
  rw [← d.Z.onto m]
  let q := (d.Z.rep m).1
  let y := (d.Z.rep m).2
  let a := d.P.π q
  apply (d.D.rows a q y).injective
  funext k
  rw [← (hs q a k).choose_spec, ← (ht q a k).choose_spec]
  exact congrArg (fun v : ker d.B => v.val.val y) (e q a k)

open LiftBundleGeometry.Results (enter_smooth enter_base localDiffeo pullback_split)
open Filter
open scoped _root_.Manifold Topology ContDiff

theorem vertical_basePull (q : d.P.Q) (y : d.F) (l : Module.Dual ℝ (Model d.X)) :
    VerticalCov d.Z q y (basePull d _ l) = 0 := by
  have h : Smooth d.F d.M (d.Z.pair q) :=
    d.Z.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have e : d.Z.base ∘ d.Z.pair q = fun _ => d.P.π q := funext (d.Z.proj q)
  ext v
  change l (mfderiv d.M.model d.X.model d.Z.base (d.Z.pair q y) (mfderiv d.F.model d.M.model
    (d.Z.pair q) y v)) = 0
  rw [← mfderiv_comp_apply y (d.Z.baseSmooth.mdifferentiable (by simp) _)
    (h.mdifferentiable (by simp) y), e, mfderiv_const]
  exact map_zero l

theorem horizontal_basePull (i : Fin d.P.n) (x : d.X) (hx : x ∈ d.P.U i)
    (y : d.F) (l : Module.Dual ℝ (Model d.X)) :
    HorizontalCov d.Z i x y (basePull d _ l) = l := by
  let f := fun z => d.Z.enter i (z,y)
  have h : ContMDiffOn d.X.model d.M.model ∞ f (d.P.U i) :=
    (enter_smooth d.Z i).comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ hz => ⟨hz,trivial⟩)
  have e : d.Z.base ∘ f =ᶠ[𝓝 x] _root_.id :=
    eventuallyEq_of_mem ((d.P.opened i).mem_nhds hx) fun z hz => enter_base d.Z i z hz y
  ext v
  change l (mfderiv d.M.model d.X.model d.Z.base (f x)
    (mfderiv d.X.model d.M.model f x v)) = l v
  rw [← mfderiv_comp_apply x (d.Z.baseSmooth.mdifferentiable (by simp) _)
    ((h.contMDiffAt ((d.P.opened i).mem_nhds hx)).mdifferentiableAt (by simp)),
    e.mfderiv_eq, mfderiv_id]
  rfl

theorem axis_pullback (i : Fin d.P.n) (x : d.X) (hx : x ∈ d.P.U i)
    (y : d.F) (ξ : Cotangent d.M (d.Z.enter i (x,y)))
    (h : VerticalCov d.Z (d.P.sec i x) y ξ = 0) :
    ξ = basePull d _ (HorizontalCov d.Z i x y ξ) := by
  have sur := ((localDiffeo d.Z i (x,y) ⟨hx,trivial⟩).mfderivToContinuousLinearEquiv
    (by simp)).surjective
  ext v
  obtain ⟨⟨a,b⟩,rfl⟩ := sur v
  change ξ (mfderiv (d.X.model.prod d.F.model) d.M.model (d.Z.enter i) (x,y) (a,b)) =
    basePull d _ _ (mfderiv (d.X.model.prod d.F.model) d.M.model (d.Z.enter i) (x,y) (a,b))
  refine (pullback_split d.Z i x hx y ξ a b).trans (Eq.trans ?_
    (pullback_split d.Z i x hx y (basePull d _ (HorizontalCov d.Z i x y ξ)) a b).symm)
  erw [h, vertical_basePull, horizontal_basePull d i x hx]

theorem vertical_bijective {h w} (hl : LiftBundleGeometry.LiftedSymbol d h w) (q : d.P.Q)
    (y : d.F) (ξ : Cotangent d.M (d.Z.pair q y)) (hne : VerticalCov d.Z q y ξ ≠ 0) :
    Function.Bijective (w _ ξ) := by
  let a := d.P.π q
  let e := LinearEquiv.ofBijective _ (d.eb y _ hne)
  let f := (d.D.rows a q y).trans ((LinearEquiv.piCongrRight
    (fun _ : Fin d.E.rank => e)).trans (d.W.rows a q y).symm)
  have he : w _ ξ = f.toLinearMap := by
    apply LinearMap.ext
    intro v
    apply (d.W.rows a q y).injective
    funext k
    rw [hl.2 q y a k ξ v]
    simp [zeroAxis, hne, f, e]
  rw [he]
  exact f.bijective

def matrixEntry (x : d.X) (l : Module.Dual ℝ (Model d.X))
    (k : Fin d.E'.rank) (j : Fin d.E.rank) : ℂ :=
  d.E'.coord x x (zeroAxis d.α x l ((d.E.coord x x).symm (Pi.single j 1))) k

lemma matrix_apply (x : d.X) (l : Module.Dual ℝ (Model d.X))
    (k : Fin d.E'.rank) (v : d.E.fiber x) :
    d.E'.coord x x (zeroAxis d.α x l v) k =
      ∑ j, matrixEntry d x l k j * d.E.coord x x v j := by
  have e : v = (d.E.coord x x).symm (d.E.coord x x v) := by simp
  conv_lhs => rw [e, pi_eq_sum_univ' (d.E.coord x x v)]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma transport_rows (q : d.P.Q) (g : d.K.G) (y : d.F) (x : d.X)
    (s : ∀ m, d.D.total.fiber m) (t : ∀ m, d.H.total.fiber m)
    (k : Fin d.E'.rank) (c : ℂ) (a : Fin d.E.rank → ℂ)
    (h : d.H.rows x q (d.r.act g y) (t _) k =
      c • ∑ j, a j • d.D.rows x q (d.r.act g y) (s _) j) :
    d.H.rows x (d.P.right q g) y (t _) k =
      c • ∑ j, a j • d.D.rows x (d.P.right q g) y (s _) j := by
  apply (d.L.map g y).injective
  rw [map_smul, map_sum, ← d.H.covariance x q g y t k, h]
  simp only [map_smul, d.D.covariance x q g y s]

theorem patched_rows {h w} (hl : LiftedSymbol d h w)
    (q : d.P.Q) (y : d.F) (l : Module.Dual ℝ (Model d.X))
    (s : ∀ m, d.D.total.fiber m) (k : Fin d.E'.rank) :
    d.H.rows (d.P.π q) q y (h _ (basePull d _ l) (s _)) k =
    ∑ j, matrixEntry d (d.P.π q) l k j • d.D.rows (d.P.π q) q y (s _) j := by
  obtain ⟨⟨u,rfl,hu⟩,_⟩ := hl
  let x := d.P.π q
  let v := ∑ j, matrixEntry d x l k j • d.D.rows x q y (s _) j
  have one : ∑ i, (d.P.φ i x : ℂ)^2 = 1 := by exact_mod_cast d.P.squares x
  suffices e : ∀ i, d.H.rows x q y (u i _ (basePull d _ l) (s _)) k =
      (d.P.φ i x : ℂ)^2 • v by
    simp only [Finset.sum_apply, LinearMap.sum_apply, map_sum]
    exact (Finset.sum_congr rfl (fun i _ => e i)).trans (by rw [← Finset.sum_smul,one,one_smul])
  intro i
  by_cases hx : x ∈ d.P.U i
  · let t := fun m => u i m (basePull d m l) (s m)
    have loc (z : d.F) : d.H.rows x (d.P.sec i x) z (t _) k =
        (d.P.φ i x : ℂ)^2 • ∑ j, matrixEntry d x l k j • d.D.rows x (d.P.sec i x) z (s _) j := by
      apply (d.V.coord z z).injective
      funext b
      erw [← LiftLocalization.Results.col_coord d.H i x hx z z _ b x k]
      dsimp only [t]
      erw [(hu i).2 x hx z z b, horizontal_basePull d i x hx]
      simp only [map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        matrix_apply]
      exact congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => congrArg (_ * ·)
        (LiftLocalization.Results.col_coord d.D i x hx z z (s _) b x j))
    have e := transport_rows d (d.P.sec i x) (d.P.gauge i q) y x s t k _ _
      (loc (d.r.act (d.P.gauge i q) y))
    rw [d.P.trivial i q hx] at e
    exact e
  · have ho : d.Z.pair q y ∉ d.Z.region i := by
      change d.Z.base _ ∉ d.P.U i
      rwa [d.Z.proj]
    have hz := image_eq_zero_of_notMem_tsupport (mt (@d.P.supp i x) hx)
    rw [(hu i).1 _ ho, hz]
    simp

theorem patched_columns {h w} (hl : LiftedSymbol d h w)
    (q : d.P.Q) (y : d.F) (l : Module.Dual ℝ (Model d.X))
    (v : d.D.total.fiber (d.Z.pair q y)) (b : d.F) (j : Fin d.V.rank) :
    d.H.cols b q y (h _ (basePull d _ l) v) j =
    zeroAxis d.α (d.P.π q) l (d.D.cols b q y v j) := by
  classical
  let s : ∀ m, d.D.total.fiber m := Function.update 0 (d.Z.pair q y) v
  have es : s (d.Z.pair q y) = v := Function.update_self ..
  apply (d.E'.coord (d.P.π q) _).injective
  funext k
  have e := patched_rows d hl q y l s k
  rw [es] at e
  rw [← d.H.rectangle, e, matrix_apply]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, d.D.rectangle]

theorem horizontal_bijective {h w} (hl : LiftedSymbol d h w)
    (i : Fin d.P.n) (x : d.X) (hx : x ∈ d.P.U i) (y : d.F)
    (ξ : Cotangent d.M (d.Z.enter i (x,y))) (hne : ξ ≠ 0)
    (hz : VerticalCov d.Z (d.P.sec i x) y ξ = 0) :
    Function.Bijective (h _ ξ) := by
  let q := d.P.sec i x
  let l : Module.Dual ℝ (Model d.X) := HorizontalCov d.Z i x y ξ
  have ne : l ≠ 0 := by
    intro e
    apply hne
    rw [axis_pullback d i x hx y ξ hz]
    change basePull d _ l = 0
    rw [e]
    rfl
  let a := LinearEquiv.ofBijective _ (d.ea (d.P.π q) l ne)
  let f := (d.D.cols y q y).trans ((LinearEquiv.piCongrRight
    (fun _ : Fin d.V.rank => a)).trans (d.H.cols y q y).symm)
  have eq : h (d.Z.pair q y) (basePull d _ l) = f.toLinearMap := by
    apply LinearMap.ext
    intro v
    apply (d.H.cols y q y).injective
    funext k
    rw [patched_columns d hl q y l v y k]
    simp [zeroAxis, f, a]
    split
    · next he => exact (ne he).elim
    · rfl
  rw [axis_pullback d i x hx y ξ hz]
  change Function.Bijective (h (d.Z.pair q y) (basePull d _ l))
  rw [eq]
  exact f.bijective

lemma projection_pull (m : d.M) (l : Module.Dual ℝ (Model d.X)) :
    horizontalProjection d m (basePull d m l) = l := by
  have loc (i : Fin d.P.n) (hm : d.Z.base m ∈ d.P.U i) :
      HorizontalCov d.Z i (d.Z.base m) (d.Z.read i m) (basePull d m l) = l := by
    have e : d.Z.enter i (d.Z.base m,d.Z.read i m) = m :=
      LiftBundleGeometry.Results.enter_leave d.Z i m hm
    have aux (a b : d.M) (hab : a = b) :
        (basePull d a l : Module.Dual ℝ (Model d.M)) = basePull d b l := by
      subst b; rfl
    exact (congrArg (fun ξ : Module.Dual ℝ (Model d.M) =>
      HorizontalCov d.Z i (d.Z.base m) (d.Z.read i m) ξ) (aux _ _ e.symm)).trans
        (horizontal_basePull d i _ hm _ l)
  unfold horizontalProjection
  rw [LinearMap.sum_apply]
  calc
    _ = ∑ i, (d.P.φ i (d.Z.base m))^2 • l := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change (d.P.φ i (d.Z.base m))^2 •
        HorizontalCov d.Z i (d.Z.base m) (d.Z.read i m) (basePull d m l) = _
      by_cases hm : d.Z.base m ∈ d.P.U i
      · rw [loc i hm]; rfl
      · rw [image_eq_zero_of_notMem_tsupport (mt (@d.P.supp i _) hm)]
        simp; rfl
    _ = l := by rw [← Finset.sum_smul, d.P.squares, one_smul]

theorem axisAlternative {h w} (hl : LiftedSymbol d h w) (m : d.M)
    (ξ : Cotangent d.M m) (hne : ξ ≠ 0) :
    Function.Bijective (w m ξ) ∨
      (fixedHorizontal d h m ξ = h m ξ ∧ Function.Bijective (h m ξ)) := by
  obtain ⟨i,hi⟩ := LiftBundleGeometry.Results.covers d.P (d.Z.base m)
  obtain ⟨x,hx,y,e⟩ : ∃ x ∈ d.P.U i, ∃ y, d.Z.enter i (x,y) = m :=
    ⟨_,d.P.supp i hi,_,LiftBundleGeometry.Results.enter_leave d.Z i m (d.P.supp i hi)⟩
  subst m
  by_cases hz : VerticalCov d.Z (d.P.sec i x) y ξ = 0
  · refine .inr ⟨?_,horizontal_bijective d hl i x hx y ξ hne hz⟩
    unfold fixedHorizontal
    erw [axis_pullback d i x hx y ξ hz, projection_pull]
  · exact .inl (vertical_bijective d hl _ _ ξ hz)

/-- The two axis tests and the kernel condition for the same pair of
norm limits on the compact associated manifold. -/
theorem liftedFactors :
    ∃ H W h w Q R a b,
      SliceLift d H W ∧ LiftedSymbol d h w ∧
      Approximation H h Q a ∧ Approximation W w R b ∧
      (∀ G : ProductAction d, Average G.src G.hor H h Q a ∧ Average G.src G.ver W w R b) ∧
      (∀ s, s ∈ ker W ↔ KernelRows d s) ∧
      (∀ m ξ, ξ ≠ 0 → Function.Bijective (w m ξ) ∨
        (fixedHorizontal d h m ξ = h m ξ ∧ Function.Bijective (h m ξ))) ∧
      (∀ q y l v c j, d.H.cols c q y (fixedHorizontal d h _ (basePull d _ l) v) j =
        zeroAxis d.α (d.P.π q) l (d.D.cols c q y v j)) := by
  obtain ⟨H,W,h,w,Q,R,a,b,act,sym,ha,wa,avg,_⟩ :=
    LiftApproximation.globalLiftApproximation.2 d
  refine ⟨H,W,h,w,Q,R,a,b,act,sym,ha,wa,avg,verticalKernel d act.2,
    axisAlternative d sym,?_⟩
  intro q y l v c j
  unfold fixedHorizontal
  rw [projection_pull]
  exact patched_columns d sym q y l v c j


open Twist (sample samples_span finiteFiberKernel)

def recover [FiniteDimensional ℂ E] (φ : Module.Dual ℂ (Module.Dual ℂ E)) : E :=
  (Module.evalEquiv ℂ E).symm φ

lemma recover_eval [FiniteDimensional ℂ E] (φ : Module.Dual ℂ (Module.Dual ℂ E))
    (f : Module.Dual ℂ E) : f (recover φ) = φ f := by simp [recover]

variable {d} {s : d.D.total.sections} (hs : KernelRows d s) (i : Fin d.P.n)

open Classical in
def inputField : Module.Dual ℂ (ker d.B) →ₗ[ℂ] (∀ x, d.E.fiber x) where
  toFun f x := if x ∈ d.P.U i then
    (d.P.φ i x : ℂ) • (d.E.coord x x).symm
      (fun k => f (kernelRow d hs (d.P.sec i x) x k)) else 0
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, LinearMap.add_apply]
    split
    · rw [← Pi.add_def, map_add, smul_add]
    · rw [add_zero]
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply, LinearMap.smul_apply, RingHom.id_apply]
    split
    · rw [← Pi.smul_def, map_smul, smul_comm]
    · rw [smul_zero]

open LiftLocalization.Results (col_coord horizontal_input)

lemma input_sample (y : d.F) (j : Fin d.V.rank) (v : d.E.sections)
    (hv : ∀ x ∉ d.P.U i, v.val x = 0)
    (hi : ∀ x (hx : x ∈ d.P.U i), v.val x =
      (d.P.φ i x : ℂ) • d.D.col i x hx y y (s.val _) j) :
    inputField hs i (sample d (y,j)) = v.val := by
  funext x
  by_cases hx : x ∈ d.P.U i
  · simp only [inputField, coe_mk, AddHom.coe_mk, ite_eq_left hx, hi x hx]
    congr 1
    apply (d.E.coord x x).injective
    rw [LinearEquiv.apply_symm_apply]
    funext k
    rw [col_coord]
    change d.V.coord y y ((kernelRow d hs _ x k).val.val y) j = _
    unfold kernelRow
    rw [(hs _ x k).choose_spec]
    rfl
  · simp [inputField, hx, hv x hx]

def inputSection : Module.Dual ℂ (ker d.B) →ₗ[ℂ] d.E.sections :=
  (inputField hs i).codRestrict d.E.sections (by
    let _ := finiteFiberKernel d
    have sub : Submodule.span ℂ (Set.range (sample d)) ≤
        d.E.sections.comap (inputField hs i) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨y,j⟩,rfl⟩
      obtain ⟨v,hv,hi⟩ := horizontal_input d s i y y j
      exact Submodule.mem_comap.mpr ((input_sample hs i y j v hv hi).symm ▸ v.property)
    rw [samples_span] at sub
    exact fun f => sub (show f ∈ (⊤ : Submodule ℂ (Module.Dual ℂ (ker d.B))) from trivial))

/-- In a chosen base frame the coefficients of kernel rows are smooth
in the principal chart, for every algebraic linear functional. -/
theorem smooth_rows (a : d.X) (k : Fin d.E.rank) (f : Module.Dual ℂ (ker d.B)) :
    ScalarOn d.X (d.P.U i ∩ d.E.patch a)
      (fun x => f (kernelRow d hs (d.P.sec i x) a k)) := by
  let _ := finiteFiberKernel d
  have hf : f ∈ Submodule.span ℂ (Set.range (sample d)) := by rw [samples_span]; trivial
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨⟨y,j⟩,rfl⟩ := h
    refine (LiftLocalization.Results.horizontal_read d s i y y j a k).congr ?_
    intro x _
    change d.V.coord y y ((kernelRow d hs _ a k).val.val y) j = _
    unfold kernelRow
    rw [(hs _ a k).choose_spec]
  | zero => exact contMDiffOn_const
  | add f g _ _ h k' => exact h.add k'
  | smul c f _ h =>
    exact ContMDiffOn.clm_apply (contMDiffOn_const (c := ContinuousLinearMap.mul ℝ ℂ c)) h

def outputFunctional (x a : d.X) (k : Fin d.E'.rank) :
    Module.Dual ℂ (Module.Dual ℂ (ker d.B)) where
  toFun f := (d.P.φ i x : ℂ) * d.E'.coord a x ((d.A (inputSection hs i f)).val x) k
  map_add' f g := by
    rw [map_add,map_add]
    simp only [Submodule.coe_add,Pi.add_apply,map_add,mul_add]
  map_smul' c f := by
    rw [map_smul,map_smul]
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, map_smul, smul_eq_mul,
      RingHom.id_apply]
    ring

def outputRow (x a : d.X) (k : Fin d.E'.rank) : ker d.B :=
  let _ := finiteFiberKernel d
  recover (E := ↥(ker d.B)) (outputFunctional hs i x a k)

theorem localRestriction {t : d.H.total.sections} (ht : HorizontalFormula d d.A s t i)
    (x : d.X) (hx : x ∈ d.P.U i) (a : d.X) (k : Fin d.E'.rank) (y : d.F) :
    (outputRow hs i x a k).val.val y = d.H.rows a (d.P.sec i x) y (t.val _) k := by
  let _ := finiteFiberKernel d
  apply (d.V.coord y y).injective
  funext j
  obtain ⟨v,hv,h⟩ := ht.2 y y j
  have e : inputSection hs i (sample d (y,j)) = v :=
    Subtype.ext (input_sample hs i y j v hv (fun z hz => (h z hz).1))
  refine (recover_eval (E := ↥(ker d.B)) (outputFunctional hs i x a k)
    (sample d (y,j))).trans ?_
  change (d.P.φ i x : ℂ) * d.E'.coord a x
    ((d.A (inputSection hs i (sample d (y,j)))).val x) k = _
  rw [e]
  erw [← col_coord d.H i x hx y y (t.val _) j a k, (h x hx).2, map_smul]
  rfl

open LiftAveraging (translate translates translate_one translate_mul intertwines_iff)

/-- Representation of the structure group on the vertical null space. -/
def fiberRepresentation (d : BundleData) : Representation ℂ d.K.G (ker d.B) where
  toFun g := (translate d.L g).restrict (p := ker d.B) (q := ker d.B) (by
    intro v hv
    change d.B (translate d.L g v) = 0
    rw [(intertwines_iff d.L d.R d.B).mp d.equiv, show d.B v = 0 from hv, map_zero])
  map_one' := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (translate_one d.L v.val)
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (translate_mul d.L g h v.val)

lemma fiberTranslation (d : BundleData) (g : d.K.G) (v : ker d.B) :
    Translates d.L g v.val (fiberRepresentation d g v).val := translates d.L g v.val

def patchRow (q : d.P.Q) (a : d.X) (k : Fin d.E'.rank) : ker d.B :=
  fiberRepresentation d (d.P.gauge i q)⁻¹ (outputRow hs i (d.P.π q) a k)

lemma patchRestriction {t : d.H.total.sections} (ht : HorizontalFormula d d.A s t i)
    (q : d.P.Q) (hq : d.P.π q ∈ d.P.U i) (a : d.X) (k : Fin d.E'.rank) (y : d.F) :
    (patchRow hs i q a k).val.val y = d.H.rows a q y (t.val _) k := by
  let g := d.P.gauge i q
  let v := outputRow hs i (d.P.π q) a k
  apply (d.L.map g y).injective
  have e := fiberTranslation d g (fiberRepresentation d g⁻¹ v) y
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one] at e
  refine e.symm.trans ((localRestriction hs i ht _ hq a k (d.r.act g y)).trans ?_)
  rw [d.H.covariance a _ g y t.val k]
  unfold g
  rw [d.P.trivial i q hq]

open Classical in
def restrictedRow (q : d.P.Q) (a : d.X) (k : Fin d.E'.rank) : ker d.B :=
  ∑ j, if d.P.π q ∈ d.P.U j then patchRow hs j q a k else 0

def valueAt (d : BundleData) (y : d.F) : ker d.B →ₗ[ℂ] d.V.fiber y :=
  (LinearMap.proj y).comp (d.V.sections.subtype.comp (ker d.B).subtype)

theorem horizontalRestriction {H W} (lift : SliceLift d H W)
    (q : d.P.Q) (a : d.X) (k : Fin d.E'.rank) (y : d.F) :
    (restrictedRow hs q a k).val.val y = d.H.rows a q y ((H s).val _) k := by
  classical
  obtain ⟨u,hu,hi⟩ := lift.1 s
  let m := d.Z.pair q y
  let read : d.H.total.sections →ₗ[ℂ] d.V.fiber y :=
    (LinearMap.proj k).comp ((d.H.rows a q y).toLinearMap.comp
      ((LinearMap.proj m).comp d.H.total.sections.subtype))
  change valueAt d y (restrictedRow hs q a k) = read (H s)
  unfold restrictedRow
  rw [hu,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · next h => exact patchRestriction hs j (hi j) q h a k y
  · next h =>
      have hm : m ∉ d.Z.region j := by
        change d.Z.base (d.Z.pair q y) ∉ d.P.U j
        rwa [d.Z.proj]
      rw [map_zero]
      change 0 = d.H.rows a q y ((u j).val m) k
      rw [(hi j).1 m hm, map_zero]; rfl

theorem kernelRows_twisted :
    (fun a q k => kernelRow d hs q a k) ∈ twisted d.P d.E (fiberRepresentation d) := by
  refine ⟨?_,?_,fun i a k f => smooth_rows hs i a k f⟩
  · intro a q k
    apply Subtype.ext
    apply Subtype.ext
    funext y
    change valueAt d y _ = valueAt d y _
    rw [map_sum]
    simp only [map_smul]
    have h (a k) : valueAt d y (kernelRow d hs q a k) = d.D.rows a q y (s.val _) k :=
      (hs q a k).choose_spec y
    simp only [h]
    exact LiftLocalization.Results.rows_change d.D q a k y _
  · intro a q k g
    apply Subtype.ext
    apply Subtype.ext
    funext z
    obtain ⟨y,rfl⟩ := LiftAveraging.onto d.r g z
    exact (fiberTranslation d g (kernelRow d hs _ a k) y).trans (kernelTransition d hs q g a k y).symm

abbrev Twist (d : BundleData) (E : SmoothBundle d.X ℂ) :=
  twisted (U := ↥(ker d.B)) d.P E (fiberRepresentation d)

/-- Descend a twisted section to a pointwise total field. -/
theorem descendRows (r : Twist d d.E) :
    ∃ t : ∀ m, d.D.total.fiber m, ∀ q a k y,
      d.D.rows a q y (t _) k = (r.val a q k).val.val y := by
  obtain ⟨c,hc,gc⟩ := LiftLocalization.Results.chosen_base d
  let f := fun p : d.X × d.F => d.Z.pair (c p.1) p.2
  have inj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨z,w⟩ e
    change d.Z.pair (c x) y = d.Z.pair (c z) w at e
    have h := congrArg d.Z.base e
    rw [d.Z.proj,d.Z.proj,hc,hc] at h
    subst z
    rw [d.Z.inj _ e]
  obtain ⟨t,_,ht⟩ := LiftLocalization.Results.extend_injective (W := d.D.total.fiber) f inj
    (fun p => (d.D.rows (d.P.π (c p.1)) (c p.1) p.2).symm
      (fun k => (r.val (d.P.π (c p.1)) (c p.1) k).val.val p.2))
  have onSec (x a : d.X) (k : Fin d.E.rank) (y : d.F) :
      d.D.rows a (c x) y (t _) k = (r.val a (c x) k).val.val y := by
    have e : t (d.Z.pair (c x) y) = (d.D.rows (d.P.π (c x)) (c x) y).symm
        (fun j => (r.val (d.P.π (c x)) (c x) j).val.val y) := ht (x,y)
    change _ = valueAt d y (r.val a (c x) k)
    rw [LiftLocalization.Results.rows_change d.D,e,r.property.1 a (c x) k,map_sum]
    simp only [map_smul,LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨t,?_⟩
  intro q a k y
  obtain ⟨g,hg⟩ := gc q
  apply (d.L.map g y).injective
  have e := fiberTranslation d g (r.val a q k) y
  have he := r.property.2.1 a (c (d.P.π q)) k g
  rw [hg] at he
  rw [he] at e
  have ht' := d.D.covariance a (c (d.P.π q)) g y t k
  rw [hg,onSec] at ht'
  exact ht'.symm.trans e

attribute [local instance] LiftLocalization.Results.complexMul
lemma smooth_pair {X : Manifold} {S : Set X} {U : Type} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (r : X → U) (f : X → Module.Dual ℂ U)
    (hr : ∀ φ : Module.Dual ℂ U, ScalarOn X S fun x => φ (r x))
    (hf : ∀ u, ScalarOn X S fun x => f x u) :
    ScalarOn X S fun x => f x (r x) := by
  let b := Module.finBasis ℂ U
  refine ContMDiffOn.congr (f := fun x => ∑ j, b.coord j (r x) * f x (b j))
    (contMDiffOn_finsetSum fun j _ => (hr (b.coord j)).mul (hf (b j))) ?_
  intro x _
  conv_lhs => rw [← b.sum_repr (r x)]
  simp only [map_sum,map_smul,smul_eq_mul]
  rfl

lemma smooth_frame {X : Manifold} {S : Set X} {n m : ℕ}
    (r : X → Fin n → Fin m → ℂ)
    (f : X → Module.Dual ℂ (Fin n → Fin m → ℂ))
    (hr : ∀ j k, ScalarOn X S fun x => r x j k)
    (hf : ∀ u, ScalarOn X S fun x => f x u) :
    ScalarOn X S fun x => f x (r x) := by
  let unit := fun (j : Fin n) (k : Fin m) =>
    Pi.single (M := fun _ : Fin n => Fin m → ℂ) j (Pi.single k 1)
  refine ContMDiffOn.congr (f := fun x => ∑ j, ∑ k, r x j k * f x (unit j k))
    (contMDiffOn_finsetSum fun j _ => contMDiffOn_finsetSum fun k _ =>
      (hr j k).mul (hf (unit j k))) ?_
  intro x _
  have e : r x = ∑ j, ∑ k, r x j k • unit j k := by
    funext j k
    simp [unit,Finset.sum_apply,Pi.single_apply,ite_apply]
  conv_lhs => rw [e]
  simp only [map_sum,map_smul,smul_eq_mul]

open LiftBundleGeometry.Results (leave_smooth region_open enter_leave covers compatible)
open Set

theorem smooth_descended_chart (r : Twist d d.E) (t : ∀ m, d.D.total.fiber m)
    (ht : ∀ q a k y, d.D.rows a q y (t _) k = (r.val a q k).val.val y)
    (i : Fin d.P.n) (a : d.X) (b : d.F) (c : d.M) (j : Fin d.D.total.rank)
    (S : Set d.M) (hS : ∀ z ∈ S, z ∈ d.Z.region i ∧ d.Z.base z ∈ d.E.patch a ∧
      d.Z.read i z ∈ d.V.patch b ∧ z ∈ d.D.total.patch c) :
    ScalarOn d.M S (fun z => d.D.total.coord c z (t z) j) := by
  let _ := finiteFiberKernel d
  let read := d.Z.read i
  let x := d.Z.base
  let frame := fun z => d.D.frame a b (d.P.sec i (x z)) (read z)
  let rows := fun z k => r.val a (d.P.sec i (x z)) k
  let mat := fun z k => d.V.coord b (read z) ((rows z k).val.val (read z))
  let out := fun z => (LinearMap.proj j).comp
    ((d.D.total.coord c _).toLinearMap.comp (frame z).symm.toLinearMap)
  have hs := (leave_smooth d.Z i).mono (show S ⊆ d.Z.region i from fun z hz => (hS z hz).1)
  have hy : ContMDiffOn d.M.model d.F.model ∞ read S :=
    contMDiff_snd.comp_contMDiffOn hs
  have entries (k l) : ScalarOn d.M S fun z => mat z k l := by
    let test := fun z => (LinearMap.proj l).comp
      ((d.V.coord b (read z)).toLinearMap.comp (valueAt d (read z)))
    refine smooth_pair (U := ↥(ker d.B)) (fun z => rows z k) test ?_ ?_
    · intro φ
      exact (r.property.2.2 i a k φ).comp d.Z.baseSmooth.contMDiffOn
        (fun z hz => ⟨(hS z hz).1,(hS z hz).2.1⟩)
    · intro v
      exact (v.val.property b l).comp hy (fun z hz => ⟨trivial,(hS z hz).2.2.1⟩)
  have back (u) : ScalarOn d.M S fun z => out z u := by
    refine ((compatible d.Z d.D i a b c).2 u j).comp hs ?_
    intro z hz
    refine ⟨(hS z hz).1,(hS z hz).2.1,(hS z hz).2.2.1,?_⟩
    rw [enter_leave d.Z i z (hS z hz).1]
    exact (hS z hz).2.2.2
  refine (smooth_frame mat out entries back).congr ?_
  intro z hz
  have e : mat z = frame z (t _) := by
    funext k
    exact congrArg (d.V.coord b (read z)) (ht _ a k _).symm
  rw [e]
  change d.D.total.coord c z (t z) j =
    d.D.total.coord c _ ((frame z).symm (frame z (t _))) j
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg (fun m => d.D.total.coord c m (t m) j) (enter_leave d.Z i z (hS z hz).1).symm

theorem assembleRows (r : Twist d d.E) :
    ∃ t : d.D.total.sections, ∀ q a k y,
      d.D.rows a q y (t.val _) k = (r.val a q k).val.val y := by
  obtain ⟨t,ht⟩ := descendRows r
  refine ⟨⟨t,?_⟩,ht⟩
  intro c j
  apply contMDiffOn_of_locally_contMDiffOn
  intro z _
  obtain ⟨i,hi⟩ := covers d.P (d.Z.base z)
  have hz : z ∈ d.Z.region i := d.P.supp i hi
  let a := d.Z.base z
  let b := d.Z.read i z
  let W := d.E.patch a ×ˢ d.V.patch b
  have ho : IsOpen W := (d.E.opened a).prod (d.V.opened b)
  have op := (leave_smooth d.Z i).continuousOn.isOpen_inter_preimage (region_open d.Z i) ho
  refine ⟨_,op,⟨hz,d.E.covers a,d.V.covers b⟩,?_⟩
  exact smooth_descended_chart r t ht i a b c j _ fun _ h =>
    ⟨h.2.1,h.2.2.1,h.2.2.2,h.1.2⟩

variable {H : Action d.D.total d.H.total} {W : Action d.D.total d.W.total}
  (lift : SliceLift d H W)

def asRows (v : ker W) : Twist d d.E :=
  let h := (verticalKernel d lift.2 v.val).mp v.property
  ⟨fun a q k => kernelRow d h q a k, kernelRows_twisted h⟩

lemma asRows_eval (v : ker W) (a : d.X) (q : d.P.Q) (k : Fin d.E.rank) (y : d.F) :
    valueAt d y ((asRows lift v).val a q k) = d.D.rows a q y (v.val.val _) k :=
  (((verticalKernel d lift.2 v.val).mp v.property) q a k).choose_spec y

def rowsLinear : ker W →ₗ[ℂ] Twist d d.E where
  toFun := asRows lift
  map_add' u v := by
    apply Subtype.ext
    funext a q k
    apply Subtype.ext
    apply Subtype.ext
    funext y
    change valueAt d y ((asRows lift (u+v)).val a q k) =
      valueAt d y ((asRows lift u).val a q k + (asRows lift v).val a q k)
    rw [map_add,asRows_eval,asRows_eval,asRows_eval]
    simp only [Submodule.coe_add,Pi.add_apply,map_add]
  map_smul' c v := by
    apply Subtype.ext
    funext a q k
    apply Subtype.ext
    apply Subtype.ext
    funext y
    change valueAt d y ((asRows lift (c • v)).val a q k) =
      valueAt d y (c • (asRows lift v).val a q k)
    rw [map_smul,asRows_eval,asRows_eval]
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,map_smul]

def verticalEquiv : ker W ≃ₗ[ℂ] Twist d d.E :=
  LinearEquiv.ofBijective (rowsLinear lift) (by
    constructor
    · intro u v h
      apply Subtype.ext
      exact kernelRows_ext d ((verticalKernel d lift.2 _).mp u.property)
        ((verticalKernel d lift.2 _).mp v.property)
        (fun q a k => congrArg (fun w : Twist d d.E => w.val a q k) h)
    · intro r
      obtain ⟨t,ht⟩ := assembleRows r
      have e : t ∈ ker W := (verticalKernel d lift.2 t).mpr fun q a k =>
        ⟨r.val a q k,fun y => (ht q a k y).symm⟩
      refine ⟨⟨t,e⟩,?_⟩
      apply Subtype.ext
      funext a q k
      apply Subtype.ext
      apply Subtype.ext
      funext y
      exact (asRows_eval lift ⟨t,e⟩ a q k y).trans (ht q a k y))

lemma extractedTwist {E : SmoothBundle d.X ℂ} (C : Coeff d.Z E d.L)
    (t : C.total.sections) (r : d.X → d.P.Q → Fin E.rank → ker d.B)
    (hr : ∀ a q k y, valueAt d y (r a q k) = C.rows a q y (t.val _) k) :
    r ∈ Twist d E := by
  refine ⟨?_,?_,?_⟩
  · intro a q k
    apply Subtype.ext
    apply Subtype.ext
    funext y
    change valueAt d y _ = valueAt d y _
    rw [map_sum]
    simp only [map_smul,hr]
    exact LiftLocalization.Results.rows_change C q a k y _
  · intro a q k g
    apply Subtype.ext
    apply Subtype.ext
    funext z
    obtain ⟨y,rfl⟩ := LiftAveraging.onto d.r g z
    refine (fiberTranslation d g (r a (d.P.right q g) k) y).trans ?_
    change d.L.map g y (valueAt d y _) = valueAt d (d.r.act g y) _
    rw [hr,hr,C.covariance]
  intro i a k f
  let _ := finiteFiberKernel d
  have hf : f ∈ Submodule.span ℂ (Set.range (sample d)) := by rw [samples_span]; trivial
  induction hf using Submodule.span_induction with
  | zero => exact contMDiffOn_const
  | add f g _ _ ha hb => exact ha.add hb
  | smul c f _ h =>
    exact ContMDiffOn.clm_apply (contMDiffOn_const (c := ContinuousLinearMap.mul ℝ ℂ c)) h
  | mem f h =>
    obtain ⟨⟨y,j⟩,rfl⟩ := h
    let U := d.P.U i ∩ E.patch a
    let f := fun x => d.Z.enter i (x,y)
    have hp : ContMDiffOn d.X.model (d.P.Q.model.prod d.F.model) ∞
        (fun x : d.X => (d.P.sec i x,y)) U :=
      ((d.P.secSmooth i).mono inter_subset_left).prodMk contMDiffOn_const
    have hf : ContMDiffOn d.X.model d.M.model ∞ f U := d.Z.smooth.comp_contMDiffOn hp
    let L := fun x => (LinearMap.proj j).comp ((LinearMap.proj k).comp
      (C.frame a y (d.P.sec i x) y).toLinearMap)
    refine (LiftLocalization.Results.smooth_read f hf L ?_ t).congr ?_
    · intro c u
      refine (C.forward a y c u k j).comp (hp.mono inter_subset_left) ?_
      intro x hx
      exact ⟨(d.P.proj i x hx.1.1).symm ▸ hx.1.2,d.V.covers y,hx.2⟩
    · intro x _
      exact congrArg (fun u => d.V.coord y y u j) (hr a (d.P.sec i x) k y)

def restrictionValue (u : ker W) : Twist d d.E' :=
  let h := (verticalKernel d lift.2 _).mp u.property
  ⟨fun a q k => restrictedRow h q a k, extractedTwist d.H (H u.val) _
    (fun a q k => horizontalRestriction h lift q a k)⟩

lemma restriction_eval (u : ker W) (a : d.X) (q : d.P.Q) (k : Fin d.E'.rank) (y : d.F) :
    valueAt d y ((restrictionValue lift u).val a q k) =
      d.H.rows a q y ((H u.val).val _) k :=
  horizontalRestriction ((verticalKernel d lift.2 _).mp u.property) lift q a k y

def onKernel : ker W →ₗ[ℂ] Twist d d.E' where
  toFun := restrictionValue lift
  map_add' u v := by
    apply Subtype.ext
    funext a q k
    apply Subtype.ext
    apply Subtype.ext
    funext y
    change valueAt d y ((restrictionValue lift (u+v)).val a q k) =
      valueAt d y ((restrictionValue lift u).val a q k + (restrictionValue lift v).val a q k)
    rw [map_add,restriction_eval,restriction_eval,restriction_eval]
    simp only [Submodule.coe_add,Pi.add_apply,map_add]
  map_smul' c v := by
    apply Subtype.ext
    funext a q k
    apply Subtype.ext
    apply Subtype.ext
    funext y
    change valueAt d y ((restrictionValue lift (c • v)).val a q k) =
      valueAt d y (c • (restrictionValue lift v).val a q k)
    rw [map_smul,restriction_eval,restriction_eval]
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,map_smul]

def twistedAction : Twist d d.E →ₗ[ℂ] Twist d d.E' :=
  (onKernel lift).comp (verticalEquiv lift).symm.toLinearMap

theorem twist_apply (u : ker W) :
    twistedAction lift (verticalEquiv lift u) = onKernel lift u := by
  simp [twistedAction]

theorem twist_zero (u : ker W) :
    twistedAction lift (verticalEquiv lift u) = 0 ↔ H u.val = 0 := by
  rw [twist_apply]
  constructor
  · intro h
    apply Subtype.ext
    funext m
    change (H u.val).val m = 0
    rw [← d.Z.onto m]
    let q := (d.Z.rep m).1
    let y := (d.Z.rep m).2
    let a := d.P.π q
    apply (d.H.rows a q y).injective
    rw [map_zero]
    funext k
    have e : restrictionValue lift u = 0 := h
    rw [← restriction_eval lift u a q k y, e]
    exact map_zero (valueAt d y)
  · intro h
    apply Subtype.ext
    funext a q k
    apply Subtype.ext
    apply Subtype.ext
    funext y
    change valueAt d y ((restrictionValue lift u).val a q k) = 0
    rw [restriction_eval, h]
    change d.H.rows a q y 0 k = 0
    rw [map_zero]; rfl

def twistKernel :
    ker (H.domRestrict (ker W)) ≃ₗ[ℂ] ker (twistedAction lift) where
  toFun v := ⟨verticalEquiv lift v.val, (twist_zero lift _).mpr v.property⟩
  invFun r := ⟨(verticalEquiv lift).symm r.val,
    (twist_zero lift _).mp (by rw [LinearEquiv.apply_symm_apply]; exact r.property)⟩
  left_inv v := Subtype.ext ((verticalEquiv lift).symm_apply_apply v.val)
  right_inv r := Subtype.ext ((verticalEquiv lift).apply_symm_apply r.val)
  map_add' u v := Subtype.ext (map_add (verticalEquiv lift) u.val v.val)
  map_smul' c v := Subtype.ext (map_smul (verticalEquiv lift) c v.val)

theorem twist_nullity :
    Block.nullity H W = (finrank ℂ (ker (twistedAction lift)) : ℤ) :=
  congrArg Nat.cast (twistKernel lift).finrank_eq

section Representation
variable {G : CompactGroup} {X : Manifold}
    {P : Principal G X} {E F : SmoothBundle X ℂ}
    {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G.G U} {σ : Representation ℂ G.G V}

lemma TwistGraph.unique {A : Action E F} {r : twisted P E ρ} {t t' : twisted P F ρ}
    (h : TwistGraph A r t) (h' : TwistGraph A r t') : t = t' := by
  obtain ⟨u,hu,ho⟩ := h
  obtain ⟨v,hv,hp⟩ := h'
  have e : u = v := by
    funext i f
    apply Subtype.ext
    funext x
    rw [hu,hv]
  subst v
  apply Subtype.ext
  funext a q k
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro f
  rw [map_sub,ho,hp,sub_self]

def mapTwist (P : Principal G X) (E : SmoothBundle X ℂ)
    {ρ : Representation ℂ G.G U} {σ : Representation ℂ G.G V}
    (L : U →ₗ[ℂ] V) (e : ∀ g u, L (ρ g u) = σ g (L u)) :
    twisted P E ρ →ₗ[ℂ] twisted P E σ where
  toFun r := ⟨fun a q k => L (r.val a q k),by
    refine ⟨?_,?_,?_⟩
    · intro a q k
      dsimp only
      rw [r.property.1 a q k,map_sum]
      simp only [map_smul]
    · intro a q k g
      rw [← e,r.property.2.1]
    · intro i a k f
      exact r.property.2.2 i a k (f.comp L)⟩
  map_add' r s := Subtype.ext (funext fun _ => funext fun _ => funext fun _ => map_add L _ _)
  map_smul' c r := Subtype.ext (funext fun _ => funext fun _ => funext fun _ => map_smul L c _)

theorem TwistGraph.map {A : Action E F} {r : twisted P E ρ} {t : twisted P F ρ}
    (h : TwistGraph A r t) (L : U →ₗ[ℂ] V) (e : ∀ g u, L (ρ g u) = σ g (L u)) :
    TwistGraph A (mapTwist P E L e r) (mapTwist P F L e t) := by
  obtain ⟨u,hu,ho⟩ := h
  refine ⟨fun i f => u i (f.comp L),fun i f x => hu i _ x,?_⟩
  intro a q k f
  refine (ho a q k (f.comp L)).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : (f.comp L).comp (ρ (P.gauge i q)⁻¹) =
      (f.comp (σ (P.gauge i q)⁻¹)).comp L := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply,e]
  rw [eq]
end Representation

theorem twistedAction_formula (r : Twist d d.E) :
    TwistGraph d.A r (twistedAction lift r) := by
  obtain ⟨v,rfl⟩ := (verticalEquiv lift).surjective r
  rw [twist_apply]
  let hv := (verticalKernel d lift.2 _).mp v.property
  refine ⟨fun i => inputSection hv i,fun _ _ _ => rfl,?_⟩
  intro a q k f
  change f (restrictedRow hv q a k) = _
  unfold restrictedRow
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · let _ := finiteFiberKernel d
    exact recover_eval (E := ↥(ker d.B)) (outputFunctional hv i (d.P.π q) a k)
      (f.comp (fiberRepresentation d (d.P.gauge i q)⁻¹))
  · exact map_zero f

section Functoriality
variable {G : CompactGroup} {X : Manifold}
    (P : Principal G X) {E F : SmoothBundle X ℂ} (A : Action E F)
    {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G.G U) (σ : Representation ℂ G.G V)

def mapSolutions (L : U →ₗ[ℂ] V) (e : ∀ g u, L (ρ g u) = σ g (L u)) :
    solutions P A ρ →ₗ[ℂ] solutions P A σ :=
  (mapTwist P E L e).restrict (by
    intro r hr
    have h : TwistGraph A r (0 : twisted P F ρ) := hr
    have h' := h.map L e
    rw [map_zero] at h'
    exact h')

def isoSolutions (L : U ≃ₗ[ℂ] V) (e : ∀ g u, L (ρ g u) = σ g (L u)) :
    solutions P A ρ ≃ₗ[ℂ] solutions P A σ where
  __ := mapSolutions P A ρ σ L.toLinearMap e
  invFun := mapSolutions P A σ ρ L.symm.toLinearMap (by
    intro g v
    apply L.injective
    simp [e])
  left_inv r := Subtype.ext (Subtype.ext (funext fun _ => funext fun _ =>
    funext fun _ => L.symm_apply_apply _))
  right_inv r := Subtype.ext (Subtype.ext (funext fun _ => funext fun _ =>
    funext fun _ => L.apply_symm_apply _))

def sumSolutions : solutions P A (ρ.prod σ) ≃ₗ[ℂ] solutions P A ρ × solutions P A σ where
  __ := (mapSolutions P A _ ρ (LinearMap.fst ℂ U V) (fun _ _ => rfl)).prod
    (mapSolutions P A _ σ (LinearMap.snd ℂ U V) (fun _ _ => rfl))
  invFun r := mapSolutions P A ρ (ρ.prod σ) (LinearMap.inl ℂ U V)
      (fun g u => Prod.ext rfl (map_zero (σ g)).symm) r.1 +
    mapSolutions P A σ (ρ.prod σ) (LinearMap.inr ℂ U V)
      (fun g v => Prod.ext (map_zero (ρ g)).symm rfl) r.2
  left_inv r := by
    apply Subtype.ext
    apply Subtype.ext
    funext a q k
    let p := r.val.val a q k
    change (p.1, (0 : V)) + ((0 : U), p.2) = p
    simp
  right_inv r := by
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      funext a q k
      exact add_zero (r.1.val.val a q k)
    · apply Subtype.ext
      apply Subtype.ext
      funext a q k
      exact zero_add (r.2.val.val a q k)
end Functoriality

theorem solutions_eq :
    solutions (U := ↥(ker d.B)) d.P d.A (fiberRepresentation d) = ker (twistedAction lift) := by
  apply Submodule.ext
  intro r
  change TwistGraph d.A r (0 : Twist d d.E') ↔ twistedAction lift r = 0
  exact ⟨(twistedAction_formula lift r).unique,fun h => h ▸ twistedAction_formula lift r⟩

def solutionsEquiv :
    ker (H.domRestrict (ker W)) ≃ₗ[ℂ] solutions (U := ↥(ker d.B)) d.P d.A (fiberRepresentation d) :=
  (twistKernel lift).trans (LinearEquiv.ofEq _ _ (solutions_eq lift).symm)

include lift in
theorem solutions_count :
    Block.nullity H W = (finrank ℂ (solutions (U := ↥(ker d.B)) d.P d.A (fiberRepresentation d)) : ℤ) :=
  congrArg Nat.cast (solutionsEquiv lift).finrank_eq

section Virtual
variable {G : CompactGroup} {X : Manifold}
    (P : Principal G X) {E F : SmoothBundle X ℂ} (A : Action E F)
    {U V U' V' : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U'] [Module ℂ U'] [AddCommGroup V'] [Module ℂ V']
    (ρ : Representation ℂ G.G U) (σ : Representation ℂ G.G V)
    (ρ' : Representation ℂ G.G U') (σ' : Representation ℂ G.G V')

lemma dim_pair (J K : Type) [AddCommGroup J] [Module ℂ J] [AddCommGroup K] [Module ℂ K]
    [FiniteDimensional ℂ J] [FiniteDimensional ℂ K] :
    finrank ℂ (J × K) = finrank ℂ J + finrank ℂ K := Module.finrank_prod

theorem virtualNullity
    (L : (U × V') ≃ₗ[ℂ] (U' × V))
    (e : ∀ g u, L (ρ.prod σ' g u) = ρ'.prod σ g (L u))
    [FiniteDimensional ℂ (solutions P A ρ)] [FiniteDimensional ℂ (solutions P A σ)]
    [FiniteDimensional ℂ (solutions P A ρ')] [FiniteDimensional ℂ (solutions P A σ')] :
    (finrank ℂ (solutions P A ρ) : ℤ) - finrank ℂ (solutions P A σ) =
      (finrank ℂ (solutions P A ρ') : ℤ) - finrank ℂ (solutions P A σ') := by
  have he := ((sumSolutions P A ρ σ').symm.trans
    ((isoSolutions P A (ρ.prod σ') (ρ'.prod σ) L e).trans (sumSolutions P A ρ' σ))).finrank_eq
  have eq := (dim_pair (solutions P A ρ) (solutions P A σ')).symm.trans
    (he.trans (dim_pair (solutions P A ρ') (solutions P A σ)))
  omega
end Virtual
end IndexGeometry.GEO12.CompactProduct

namespace IndexGeometry.GEO12.CompactProduct
open LinearMap Module LiftBundleGeometry Psi
open Twist (sample samples_span finiteKernel finiteFiberKernel)
open scoped _root_.Manifold Topology ContDiff TensorProduct
open LiftAveraging (in_chart product_onto horizontal_product rows columns columns_apply pure_rows
  pure_of_rows col_zero vertical_slices)
variable {d : BundleData} (J : ProductAction d)
  {H : Action d.D.total d.H.total} {W : Action d.D.total d.W.total} (lift : SliceLift d H W)

abbrev jointSpace (H : Action d.D.total d.H.total) (W : Action d.D.total d.W.total) :=
  ker H ⊓ ker W

variable (s : jointSpace (d := d) H W)
def contractSection := inputSection ((verticalKernel d lift.2 s.val).mp s.property.2) J.i

lemma contract_sample (y : d.F) (j : Fin d.V.rank) (x : d.X) :
    (contractSection J lift s (sample d (y,j))).val x =
    columns d.D J.i x (in_chart J x) y y (s.val.val _) j ∧
    (d.A (contractSection J lift s (sample d (y,j)))).val x = 0 := by
  obtain ⟨v,hv,h⟩ := (horizontal_product J lift s.val).2 y y j
  have e : contractSection J lift s (sample d (y,j)) = v :=
    Subtype.ext (input_sample _ J.i y j v hv fun z hz => (h z hz).1)
  rw [e,columns_apply]
  obtain ⟨ha,hb⟩ := h x (in_chart J x)
  rw [J.unit,Complex.ofReal_one,one_smul] at ha hb
  refine ⟨ha,?_⟩
  rw [← hb,show H s.val = 0 from s.property.1,← columns_apply]
  change columns d.H J.i x (in_chart J x) y y 0 j = 0
  rw [map_zero]; rfl

lemma probes_ext {E : Type} [AddCommGroup E] [Module ℂ E]
    {u v : Module.Dual ℂ (ker d.B) →ₗ[ℂ] E}
    (e : ∀ y j, u (sample d (y,j)) = v (sample d (y,j))) : u = v := by
  let _ := finiteFiberKernel d
  apply LinearMap.ext
  intro f
  have hf : f ∈ Submodule.span ℂ (Set.range (sample d)) := by rw [samples_span]; trivial
  induction hf using Submodule.span_induction with
  | zero => simp
  | mem f h => obtain ⟨⟨y,j⟩,rfl⟩ := h; exact e y j
  | add _ _ _ _ h k => rw [map_add,map_add,h,k]
  | smul _ _ _ h => rw [map_smul,map_smul,h]

def contractKernel : Module.Dual ℂ (ker d.B) →ₗ[ℂ] ker d.A :=
  (contractSection J lift s).codRestrict _ (by
    have e : d.A.comp (contractSection J lift s) = 0 := by
      apply probes_ext (d := d)
      intro y j
      exact Subtype.ext (funext fun x => (contract_sample J lift s y j x).2)
    intro f
    exact LinearMap.congr_fun e f)

def contraction : jointSpace (d := d) H W →ₗ[ℂ] (Module.Dual ℂ (ker d.B) →ₗ[ℂ] ker d.A) where
  toFun := contractKernel J lift
  map_add' u v := by
    refine probes_ext (d := d) (E := ↥(ker d.A)) ?_
    intro y j
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change (contractSection J lift (u+v) (sample d (y,j))).val x =
      (contractSection J lift u (sample d (y,j))).val x + (contractSection J lift v (sample d (y,j))).val x
    rw [(contract_sample J lift (u+v) y j x).1, (contract_sample J lift u y j x).1,
      (contract_sample J lift v y j x).1]
    simp only [Submodule.coe_add,Pi.add_apply,map_add]
  map_smul' c u := by
    refine probes_ext (d := d) (E := ↥(ker d.A)) ?_
    intro y j
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change (contractSection J lift (c • u) (sample d (y,j))).val x = c • (contractSection J lift u (sample d (y,j))).val x
    rw [(contract_sample J lift (c • u) y j x).1, (contract_sample J lift u y j x).1]
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,map_smul]

theorem contraction_injective : Function.Injective (contraction J lift) := by
  intro u v e
  apply Subtype.ext
  apply Subtype.ext
  funext m
  obtain ⟨x,y,rfl⟩ := product_onto J m
  apply (columns d.D J.i x (in_chart J x) y y).injective
  funext j
  rw [← (contract_sample J lift u y j x).1,← (contract_sample J lift v y j x).1]
  exact congrArg (fun f : Module.Dual ℂ (ker d.B) →ₗ[ℂ] ker d.A =>
    (f (sample d (y,j))).val.val x) e

def Separated (t : d.D.total.sections) (u : d.E.sections) (v : d.V.sections) :=
  ∀ x y, Pure d.D J.i x (in_chart J x) y (t.val _) (u.val x) (v.val y)

attribute [local instance] LiftLocalization.Results.complexMul
open LiftBundleGeometry.Results (leave_smooth enter_leave compatible)
open Set

theorem separated_exists (u : d.E.sections) (v : d.V.sections) :
    ∃ t : d.D.total.sections, Separated J t u v := by
  obtain ⟨t,_,ht⟩ := LiftLocalization.Results.extend_product d J.i (W := d.D.total.fiber)
    (fun x _ y => (rows d.D J.i x y x).symm (fun k => d.E.coord x x (u.val x) k • v.val y))
  have hp (x y) : Pure d.D J.i x (in_chart J x) y (t _) (u.val x) (v.val y) := by
    apply pure_of_rows _ _ _ _ _ _ _ _ x
    intro k
    rw [ht x (in_chart J x) y,LinearEquiv.apply_symm_apply]
  refine ⟨⟨t,?_⟩,hp⟩
  intro c j
  have hr (m) : m ∈ d.Z.region J.i := in_chart J _
  have hL : ContMDiff d.M.model (d.X.model.prod d.F.model) ∞ (d.Z.leave J.i) :=
    contMDiffOn_univ.mp ((leave_smooth d.Z J.i).mono fun m _ => hr m)
  apply contMDiffOn_of_locally_contMDiffOn
  intro m _
  let a := d.Z.base m
  let b := d.Z.read J.i m
  let V := d.E.patch a ×ˢ d.V.patch b
  have ho : IsOpen V := (d.E.opened a).prod (d.V.opened b)
  refine ⟨_,ho.preimage hL.continuous,⟨d.E.covers a,d.V.covers b⟩,?_⟩
  let S := (univ ∩ d.D.total.patch c) ∩ d.Z.leave J.i ⁻¹' V
  let x := d.Z.base
  let y := d.Z.read J.i
  let frame := fun z => d.D.frame a b (d.P.sec J.i (x z)) (y z)
  let mat := fun z k l => d.E.coord a (x z) (u.val (x z)) k * d.V.coord b (y z) (v.val (y z)) l
  let out := fun z => (LinearMap.proj j).comp
    ((d.D.total.coord c _).toLinearMap.comp (frame z).symm.toLinearMap)
  have entries (k l) : ScalarOn d.M S fun z => mat z k l := by
    have hy : ContMDiff d.M.model d.F.model ∞ y := contMDiff_snd.comp hL
    exact ((u.property a k).comp d.Z.baseSmooth.contMDiffOn (fun z hz => ⟨trivial,hz.2.1⟩)).mul
      ((v.property b l).comp hy.contMDiffOn (fun z hz => ⟨trivial,hz.2.2⟩))
  have back (w) : ScalarOn d.M S fun z => out z w := by
    refine ((compatible d.Z d.D J.i a b c).2 w j).comp hL.contMDiffOn ?_
    intro z hz
    refine ⟨in_chart J _,hz.2.1,hz.2.2,?_⟩
    rw [enter_leave d.Z J.i z (hr z)]
    exact hz.1.2
  refine (smooth_frame mat out entries back).congr ?_
  intro z _
  have e : mat z = frame z (t _) := by
    funext k l
    change _ = d.V.coord b (y z) (rows d.D J.i (x z) (y z) a (t _) k) l
    erw [pure_rows _ _ _ _ _ _ _ _ (hp (x z) (y z)) a k,map_smul]
    rfl
  rw [e]
  change _ = d.D.total.coord c _ ((frame z).symm (frame z (t _))) j
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg (fun m => d.D.total.coord c m (t m) j) (enter_leave d.Z J.i z (hr z)).symm

include lift in
lemma separated_joint (u : ker d.A) (v : ker d.B) (t : d.D.total.sections)
    (h : Separated J t u.val v.val) : t ∈ jointSpace (d := d) H W := by
  constructor
  · apply Subtype.ext
    funext m
    obtain ⟨x,y,rfl⟩ := product_onto J m
    apply col_zero d.H J.i x (in_chart J x) y
    intro j
    obtain ⟨w,hw⟩ := LiftAveraging.horizontal_slices J lift t y j
    have he : w = d.V.coord y y (v.val.val y) j • u.val := by
      apply Subtype.ext
      funext z
      rw [(hw z).1, columns_apply,h z y y j]
      rfl
    rw [← columns_apply, ← (hw x).2, he, map_smul, show d.A u.val = 0 from u.property,smul_zero]
    rfl
  · apply Subtype.ext
    funext m
    obtain ⟨x,y,rfl⟩ := product_onto J m
    apply (rows d.W J.i x y x).injective
    funext k
    obtain ⟨w,hw⟩ := vertical_slices J lift t x k
    have he : w = d.E.coord x x (u.val.val x) k • v.val := by
      apply Subtype.ext
      funext z
      exact (hw z).1.trans (pure_rows _ _ _ _ _ _ _ _ (h x z) x k)
    change rows d.W J.i x y x ((W t).val _) k = rows d.W J.i x y x 0 k
    rw [← (hw y).2,he,map_smul,show d.B v.val = 0 from v.property,smul_zero,map_zero]
    rfl

def tensorHom {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] : (U ⊗[ℂ] V) ≃ₗ[ℂ] (Module.Dual ℂ V →ₗ[ℂ] U) :=
  (TensorProduct.comm ℂ U V).trans
    ((TensorProduct.congr (Module.evalEquiv ℂ V) (LinearEquiv.refl ℂ U)).trans
      (dualTensorHomEquiv ℂ (Module.Dual ℂ V) U))

lemma tensorHom_pure {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (u : U) (v : V) (f : Module.Dual ℂ V) :
    tensorHom (u ⊗ₜ[ℂ] v) f = f v • u := by
  simp [tensorHom]

def tensorRead : jointSpace (d := d) H W →ₗ[ℂ] ((ker d.A) ⊗[ℂ] (ker d.B)) :=
  let _ := finiteFiberKernel d
  (tensorHom (U := ↥(ker d.A)) (V := ↥(ker d.B))).symm.toLinearMap.comp (contraction J lift)

lemma tensorRead_pure (u : ker d.A) (v : ker d.B)
    (h : Separated J s.val u.val v.val) : tensorRead J lift s = u ⊗ₜ[ℂ] v := by
  let _ := finiteFiberKernel d
  apply (tensorHom (U := ↥(ker d.A)) (V := ↥(ker d.B))).injective
  unfold tensorRead
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  refine probes_ext (d := d) (E := ↥(ker d.A)) ?_
  intro y j
  rw [tensorHom_pure]
  apply Subtype.ext
  apply Subtype.ext
  funext x
  exact (contract_sample J lift s y j x).1.trans
    ((columns_apply _ _ _ _ _ _ _ _).trans (h x y y j))

def productKernel : jointSpace (d := d) H W ≃ₗ[ℂ] ((ker d.A) ⊗[ℂ] (ker d.B)) :=
  LinearEquiv.ofBijective (tensorRead J lift) (by
    let _ := finiteFiberKernel d
    constructor
    · exact (tensorHom (U := ↥(ker d.A)) (V := ↥(ker d.B))).symm.injective.comp
        (contraction_injective J lift)
    · intro w
      induction w using TensorProduct.inductionOn with
      | tmul u v =>
        obtain ⟨t,h⟩ := separated_exists J u.val v.val
        exact ⟨⟨t,separated_joint J lift u v t h⟩,tensorRead_pure J lift _ u v h⟩
      | add x y hx hy =>
        obtain ⟨s,hs⟩ := hx
        obtain ⟨t,ht⟩ := hy
        exact ⟨s+t,by rw [map_add,hs,ht]⟩)

open LiftAveraging (translate translates translate_one translate_mul intertwines_iff)

def actKernel {G : CompactGroup} {X : Manifold} {r : BaseAction G X}
    {D T : SmoothBundle X ℂ} {L : LinearAction r D} {R : LinearAction r T}
    {A : Action D T} (h : Intertwines L R A) : Representation ℂ G.G (ker A) where
  toFun g := (translate L g).restrict (p := ker A) (q := ker A) (by
    intro v hv
    change A (translate L g v) = 0
    rw [(intertwines_iff L R A).mp h,show A v = 0 from hv,map_zero])
  map_one' := by
    apply LinearMap.ext
    exact fun v => Subtype.ext (translate_one L v.val)
  map_mul' g h := by
    apply LinearMap.ext
    exact fun v => Subtype.ext (translate_mul L g h v.val)

def jointRep : Representation ℂ J.group.G (jointSpace (d := d) H W) where
  toFun g := (translate J.src g).restrict (p := jointSpace (d := d) H W)
    (q := jointSpace (d := d) H W) (by
      intro t ht
      constructor
      · change H (translate J.src g t) = 0
        rw [(intertwines_iff _ _ _).mp (LiftAveraging.horizontal_intertwines J lift),
          show H t = 0 from ht.1,map_zero]
      · change W (translate J.src g t) = 0
        rw [(intertwines_iff _ _ _).mp (LiftAveraging.vertical_intertwines J lift),
          show W t = 0 from ht.2,map_zero])
  map_one' := by
    apply LinearMap.ext
    exact fun v => Subtype.ext (translate_one J.src v.val)
  map_mul' g h := by
    apply LinearMap.ext
    exact fun v => Subtype.ext (translate_mul J.src g h v.val)

lemma separated_translate (g : J.group.G) (u : ker d.A) (v : ker d.B)
    (h : Separated J s.val u.val v.val) :
    Separated J (jointRep J lift g s).val (actKernel J.eqA g u).val (actKernel J.eqB g v).val := by
  intro x y
  obtain ⟨x,rfl⟩ := LiftAveraging.onto J.x g x
  obtain ⟨y,rfl⟩ := LiftAveraging.onto J.y g y
  change Pure d.D J.i _ _ _ ((translate J.src g s.val).val _)
    ((translate J.e g u.val).val _) ((translate J.f g v.val).val _)
  rw [LiftAveraging.translated_at J (translates J.src g s.val) x y,
    translates J.e g u.val x,translates J.f g v.val y,LiftAveraging.reindex_apply]
  exact J.srcLaw g x y _ _ _ (h x y)

/-- Intertwining on the full joint kernel, with the external group acting
via its given actions on the two factors. -/
theorem productKernel_equivariant (g : J.group.G) :
    (productKernel J lift).conj (jointRep J lift g) =
      TensorProduct.map (actKernel J.eqA g) (actKernel J.eqB g) := by
  apply LinearMap.ext
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    obtain ⟨t,h⟩ := separated_exists J u.val v.val
    let z : jointSpace (d := d) H W := ⟨t,separated_joint J lift u v t h⟩
    have hz : (productKernel J lift).symm (u ⊗ₜ[ℂ] v) = z :=
      (productKernel J lift).symm_apply_eq.mpr (tensorRead_pure J lift z u v h).symm
    rw [LinearEquiv.conj_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      LinearEquiv.coe_coe,LinearEquiv.coe_coe,hz,TensorProduct.map_tmul]
    exact tensorRead_pure J lift _ _ _ (separated_translate J lift z g u v h)
  | add x y hx hy => rw [map_add,map_add,hx,hy]

lemma tensorTrace {U V Z : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (e : Z ≃ₗ[ℂ] (U ⊗[ℂ] V)) (c : End ℂ Z) (a : End ℂ U) (b : End ℂ V)
    (h : e.conj c = TensorProduct.map a b) :
    trace ℂ _ c = trace ℂ _ a * trace ℂ _ b := by
  rw [← trace_conj' c e,h,trace_tensorProduct']

set_option maxHeartbeats 1000000 in
theorem productKernel_trace (g : J.group.G) :
    trace ℂ _ (jointRep J lift g) =
      trace ℂ _ (actKernel J.eqA g) * trace ℂ _ (actKernel J.eqB g) := by
  let _ := finiteKernel d.hX (P := d.A) (m := 1) ⟨d.α,d.pa,d.ea⟩
  let _ := finiteFiberKernel d
  exact tensorTrace (U := ↥(ker d.A)) (V := ↥(ker d.B)) (Z := ↥(jointSpace (d := d) H W))
    (productKernel J lift) _ _ _ (productKernel_equivariant J lift g)
end IndexGeometry.GEO12.CompactProduct

namespace IndexGeometry.GEO12.CompactProduct
open LinearMap Module LiftBundleGeometry Psi

theorem liftExists (d : BundleData) : Nonempty (Lift d) := by
  obtain ⟨H,W,h,w,Q,R,a,b,act,sym,ha,wa,_⟩ :=
    LiftApproximation.globalLiftApproximation.2 d
  exact ⟨⟨H,W,h,w,act,sym,⟨Q,a,ha⟩,⟨R,b,wa⟩⟩⟩

theorem liftGrid : Spec.liftGrid := by
  intro d c
  obtain ⟨a⟩ := liftExists d
  obtain ⟨b⟩ := liftExists c.mm
  obtain ⟨e⟩ := liftExists c.mp
  obtain ⟨f⟩ := liftExists c.pm
  exact ⟨⟨a,b,e,f⟩⟩

theorem virtual : Spec.virtual := by
  intro G X P E F A B U V U' V' _ _ _ _ _ _ _ _ ρ σ ρ' σ' i j k l hi hj hk hl L e
  obtain ⟨a,b,rfl⟩ := hi
  obtain ⟨c,d,rfl⟩ := hj
  obtain ⟨f,g,rfl⟩ := hk
  obtain ⟨h,q,rfl⟩ := hl
  have hA := virtualNullity P A ρ σ ρ' σ' L e
  have hB := virtualNullity P B ρ σ ρ' σ' L e
  omega
end IndexGeometry.GEO12.CompactProduct
noncomputable section
namespace IndexGeometry.GEO12.CompactProduct
open LinearMap Module LiftBundleGeometry Psi

section
variable {E F H K : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]

lemma Block.vanish (T : Block E F H K) (x : E) (y : F)
    (a : T.A x = 0) (b : T.B x = 0) (f : T.D y = 0) (g : T.C y = 0) :
    T.graded (x,y) = 0 := by
  change (T.A x + -T.C y, T.B x + T.D y) = (0,0)
  simp [a,b,f,g]

def splitJoint (T : (E × F) →ₗ[ℂ] (H × K))
    (a : E →ₗ[ℂ] H) (b : E →ₗ[ℂ] K) (c : F →ₗ[ℂ] K) (d : F →ₗ[ℂ] H)
    (h : ∀ x y, T (x,y) = 0 ↔ (a x = 0 ∧ b x = 0) ∧ (c y = 0 ∧ d y = 0)) :
    ker T ≃ₗ[ℂ] (↥(ker a ⊓ ker b : Submodule ℂ E) × ↥(ker c ⊓ ker d : Submodule ℂ F)) where
  toFun v := (⟨v.val.1, ((h _ _).mp v.property).1⟩, ⟨v.val.2, ((h _ _).mp v.property).2⟩)
  invFun w := ⟨(w.1.val,w.2.val),(h _ _).mpr ⟨w.1.property,w.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem splitRank {E H K : Type} [AddCommMonoid E] [Module ℂ E] [AddCommMonoid H] [Module ℂ H]
    [AddCommMonoid K] [Module ℂ K] [Module.Finite ℂ E] (e : E ≃ₗ[ℂ] (H × K)) :
    Module.Finite ℂ H ∧ Module.Finite ℂ K ∧
      finrank ℂ E = finrank ℂ H + finrank ℂ K := by
  let : AddCommGroup H := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup K := Module.addCommMonoidToAddCommGroup ℂ
  let := Module.Finite.of_surjective e.toLinearMap e.surjective
  let a := Module.Finite.of_surjective (LinearMap.fst ℂ H K) LinearMap.fst_surjective
  let b := Module.Finite.of_surjective (LinearMap.snd ℂ H K) LinearMap.snd_surjective
  exact ⟨a,b,e.finrank_eq.trans Module.finrank_prod⟩
end

def Lift.restrictEquiv {d : BundleData} (l : Lift d) :
    jointSpace (d := d) l.hor l.ver ≃ₗ[ℂ]
      solutions (U := ↥(ker d.B)) d.P d.A (fiberRepresentation d) :=
  (Block.joint _ _).trans (solutionsEquiv l.actions)

namespace Grid
variable {d : BundleData} {c : Corners d} (p : Grid c)

def negativeRep (c : Corners d) : Representation ℂ d.K.G (ker c.b.op) :=
  by exact fiberRepresentation c.pm

def plusEquiv (h : p.Split) : ker p.plus.graded ≃ₗ[ℂ]
    (solutions (U := ↥(ker d.B)) d.P d.A (fiberRepresentation d) ×
    solutions (U := ↥(ker c.b.op)) d.P c.a.op (negativeRep c)) :=
  (splitJoint p.plus.graded p.pp.hor p.pp.ver p.mm.hor p.mm.ver h.1).trans
    (p.pp.restrictEquiv.prodCongr p.mm.restrictEquiv)

def minusEquiv (h : p.Split) : ker p.minus.graded ≃ₗ[ℂ]
    (solutions (U := ↥(ker d.B)) d.P c.a.op (fiberRepresentation d) ×
    solutions (U := ↥(ker c.b.op)) d.P d.A (negativeRep c)) :=
  (splitJoint p.minus.graded p.mp.hor p.mp.ver p.pm.hor p.pm.ver h.2).trans
    (p.mp.restrictEquiv.prodCongr p.pm.restrictEquiv)

section
open MeasureTheory
open scoped ComplexConjugate
variable {M : Manifold} {δ : PositiveDensity M} {T : SmoothBundle M ℂ}
    (μ : Sobolev.DensityMeasure δ) (h : T.Metric)

lemma normSq_zero : normSq μ h 0 = 0 := by
  have hz (x : M) : h.h x 0 0 = 0 := by simpa using h.linear x 0 0 0
  simp [normSq,Sobolev.l2Pair,hz]

lemma normSq_pos (hm : Closed M) (s : T.sections) :
    0 ≤ normSq μ h s ∧ (normSq μ h s ≤ 0 → s = 0) := by
  obtain ⟨B⟩ := Sobolev.Scale.partition_exists hm T
  obtain ⟨hn,hz⟩ := C01_04.positivePair hm μ h B s
  refine ⟨hn,fun he => hz ?_⟩
  have e : conj (Sobolev.l2Pair μ h Set.univ s.val s.val) =
      Sobolev.l2Pair μ h Set.univ s.val s.val := by
    let := borel M
    unfold Sobolev.l2Pair
    rw [← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (h.hermitian x _ _).symm)
  unfold normSq at he
  rw [← Complex.conj_eq_iff_re.mp e,le_antisymm he hn,Complex.ofReal_zero]

lemma normSq_sum {U : SmoothBundle M ℂ} (k : U.Metric) (hm : Closed M)
    (a : T.sections) (b c : U.sections) (e : T.sections)
    (hz : 0 + 0 = normSq μ h a + normSq μ k b + (normSq μ k c + normSq μ h e)) :
    (a = 0 ∧ c = 0) ∧ (b = 0 ∧ e = 0) := by
  obtain ⟨ha,ha'⟩ := normSq_pos μ h hm a
  obtain ⟨hb,hb'⟩ := normSq_pos μ k hm b
  obtain ⟨hc,hc'⟩ := normSq_pos μ k hm c
  obtain ⟨he,he'⟩ := normSq_pos μ h hm e
  exact ⟨⟨ha' (by linarith),hc' (by linarith)⟩,hb' (by linarith),he' (by linarith)⟩
end

theorem split_of_energy (en : p.Energy) : p.Split := by
  obtain ⟨δ,μ,u,v,h,k,_,ep,em⟩ := en
  have hm := LiftBundleGeometry.Results.closed d.Z d.hX d.hF
  constructor
  · intro x y
    constructor
    · intro hz
      have eq := ep x y
      rw [hz,Prod.fst_zero,Prod.snd_zero,normSq_zero,normSq_zero] at eq
      exact normSq_sum μ h k hm _ _ _ _ eq
    · rintro ⟨⟨a,b⟩,f,g⟩
      exact p.plus.vanish x y a b f g
  · intro x y
    constructor
    · intro hz
      have eq := em x y
      rw [hz,Prod.fst_zero,Prod.snd_zero,normSq_zero,normSq_zero] at eq
      exact normSq_sum μ u v hm _ _ _ _ eq
    · rintro ⟨⟨a,b⟩,f,g⟩
      exact p.minus.vanish x y a ((neg_eq_zero.mpr b)) f (neg_eq_zero.mpr g)

set_option maxHeartbeats 1200000 in
theorem comparison (en : p.Energy) {n : ℤ} (hn : p.SymbolIndex n) :
    ∃ i j : ℤ, Counts (U := ↥(ker d.B)) d.P d.A (fiberRepresentation d) c.a.op i ∧
      Counts (U := ↥(ker c.b.op)) d.P d.A (negativeRep c) c.a.op j ∧ n = i-j := by
  obtain ⟨S,T,_,_,_,_,fp,fm,_,eq⟩ := hn
  have h := p.split_of_energy en
  obtain ⟨a,b,he⟩ := splitRank (p.plusEquiv h)
  obtain ⟨e,f,hf⟩ := splitRank (p.minusEquiv h)
  refine ⟨_,_,⟨a,e,rfl⟩,⟨f,b,rfl⟩,?_⟩
  rw [eq,he,hf,Nat.cast_add,Nat.cast_add]
  ring

set_option maxHeartbeats 1200000 in
theorem result_of_twists (en : p.Energy) {n : ℤ} (hn : p.SymbolIndex n)
    (hp : ∀ i, Counts (U := ↥(ker d.B)) d.P d.A (fiberRepresentation d) c.a.op i →
      TwistIndex (U := ↥(ker d.B)) d.P d.A d.α (fiberRepresentation d) i)
    (hm : ∀ i, Counts (U := ↥(ker c.b.op)) d.P d.A (negativeRep c) c.a.op i →
      TwistIndex (U := ↥(ker c.b.op)) d.P d.A d.α (negativeRep c) i) :
    p.Result := by
  have hs := p.split_of_energy en
  obtain ⟨i,j,hi,hj,rfl⟩ := p.comparison en hn
  exact ⟨en,hs,projection_pull d,Twist.finiteFiberKernel d,Twist.finiteFiberKernel c.pm,
    fiberRepresentation d,negativeRep c,i,j,fiberTranslation d,fiberTranslation c.pm,
    hp i hi,hm j hj,hi,hj,⟨p.plusEquiv hs⟩,⟨p.minusEquiv hs⟩,hn⟩
end Grid
end IndexGeometry.GEO12.CompactProduct

noncomputable section
namespace IndexGeometry.GEO12.CompactProduct
open LinearMap Module LiftBundleGeometry Psi
variable {M : Manifold} {D T : SmoothBundle M ℂ} {δ : PositiveDensity M}
    {P : Action D T} {σ : Symbol D T}

lemma dual_bijective (h : D.Metric) (k : T.Metric) (x : M)
    (a : D.fiber x →ₗ[ℂ] T.fiber x) (b : T.fiber x →ₗ[ℂ] D.fiber x)
    (e : Function.Bijective a) (ad : ∀ v w, k.h x (a v) w = h.h x v (b w)) :
    Function.Bijective b := by
  let := (D.coord x x).symm.finiteDimensional
  let := (T.coord x x).symm.finiteDimensional
  suffices hi : Function.Injective b from
    ⟨hi,(injective_iff_surjective_of_finrank_eq_finrank
    (LinearEquiv.ofBijective a e).finrank_eq.symm).mp hi⟩
  apply (injective_iff_map_eq_zero b).mpr
  intro w hw
  by_contra hn
  obtain ⟨v,hv⟩ := e.2 w
  have hz := ad v w
  have he : h.h x 0 v = 0 := by simpa using h.linear x 0 v v
  rw [hv,hw,h.hermitian x 0 v,he,star_zero] at hz
  exact (k.positive x w hn).ne' (by rw [hz]; rfl)

theorem adjointExists (hm : Closed M) (μ : Sobolev.DensityMeasure δ)
    (h : D.Metric) (k : T.Metric) (hp : PrincipalSymbol 1 P σ)
    (he : ∀ x ξ, ξ ≠ 0 → Function.Bijective (σ x ξ)) :
    ∃ a : AdjointData P σ, a.δ = δ ∧ HEq a.μ μ ∧ a.h = h ∧ a.k = k := by
  obtain ⟨g⟩ := OrderSymbolClass.metric_exists hm
  obtain ⟨U⟩ := Sobolev.Scale.partition_exists hm D
  obtain ⟨V⟩ := Sobolev.Scale.partition_exists hm T
  obtain ⟨X⟩ := Sobolev.Scale.model_exists (d := δ) hm U 0
  obtain ⟨Y⟩ := Sobolev.Scale.model_exists (d := δ) hm V 0
  obtain ⟨A,rfl,_⟩ := CalkinSymbol.levels hm μ g D h 0 U X
  obtain ⟨B,rfl,_⟩ := CalkinSymbol.levels hm μ g T k 0 V Y
  obtain ⟨Q,τ,hq,hd,ha⟩ := LocalCalculus.adjointIndependentCharts hm δ A.h B.h hp
  exact ⟨⟨δ,μ,A.h,B.h,Q,τ,hq,fun x ξ hn =>
    dual_bijective A.h B.h x _ _ (he x ξ hn) (hd x ξ hn),hd,
    CalkinSymbol.globalAdjoint hm A B P Q ha⟩,rfl,HEq.rfl,rfl,rfl⟩
end IndexGeometry.GEO12.CompactProduct

noncomputable section
namespace IndexGeometry.GEO12.CompactProduct
open LinearMap Module LiftBundleGeometry Psi
open LiftAveraging (translate translates intertwines_iff)

theorem reduction : Spec.reduction := ProductOrderReduction.reduction
theorem equivariantReduction : Spec.equivariantReduction :=
  ProductOrderReduction.equivariantReduction

theorem adjoints : ProductCorners.Adjoints := by
  intro M D T P σ δ hm μ h k hp he
  exact adjointExists hm μ h k hp he

section
variable {d : BundleData} {c : Corners d} (p : Grid c)

set_option maxHeartbeats 1200000 in
/-- Retain the smooth quotient identification for the equivariant comparison. -/
theorem Grid.index_and_quotient (hc : ProductCorners.Compatible c) :
    p.Result ∧ Function.Bijective ((range p.plus.graded).mkQ.comp (ker p.minus.graded).subtype) := by
  have hm := LiftBundleGeometry.Results.closed d.Z d.hX d.hF
  obtain ⟨S,hs⟩ := ProductSumApproximation.existsSum hm d.D.total c.fourth.total
  obtain ⟨T,ht⟩ := ProductSumApproximation.existsSum hm d.H.total d.W.total
  have path := ProductHomotopy.homotopy projection_pull
    (fun a => @axisAlternative a) (fun a => @patched_columns a) hc p S T hs ht
  have en := ProductEnergy.energy d c hc p
  obtain ⟨⟨n,hn⟩,bij⟩ := ProductFredholm.product p en S T hs ht path
    (ProductSumApproximation.approximation p S T hs ht)
  exact ⟨p.result_of_twists en hn
    (productTwistIndex d c.a (fiberRepresentation d) (fiberTranslation d))
    (productTwistIndex c.pm c.a (fiberRepresentation c.pm) (fiberTranslation c.pm)),bij⟩
end

theorem compact : Spec.compact := by
  intro d
  obtain ⟨c,hc⟩ := ProductCorners.compact adjoints d
  obtain ⟨p⟩ := liftGrid d c
  exact ⟨c,p,(p.index_and_quotient hc).1⟩

section
variable {G : CompactGroup} {M : Manifold} {r : BaseAction G M}
    {D E F H : SmoothBundle M ℂ}

lemma translate_eq {a : LinearAction r D} {g : G.G} {v w : D.sections}
    (h : Translates a g v w) : w = translate a g v := by
  apply Subtype.ext
  funext y
  obtain ⟨x,rfl⟩ := LiftAveraging.onto r g y
  exact (h x).trans (translates a g v x).symm

def translatePair (a : LinearAction r D) (b : LinearAction r E) (g : G.G) :
    End ℂ (D.sections × E.sections) :=
  (translate a g).prodMap (translate b g)

lemma translatePair_eq {a : LinearAction r D} {b : LinearAction r E} {g : G.G}
    {v w : D.sections × E.sections} (h : PairTranslates a b g v w) :
    w = translatePair a b g v :=
  Prod.ext (translate_eq h.1) (translate_eq h.2)

/-- Transport along the canonical quotient map makes the adjoint kernel
carry the induced action of the group on the cokernel. -/
lemma coker_of_bijective {U V : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V]
    (act : G.G → V → V → Prop) (T : U →ₗ[ℂ] V) (S : V →ₗ[ℂ] U)
    (π : Representation ℂ G.G (ker S))
    (a : G.G → End ℂ U) (b : G.G → End ℂ V)
    (bij : Function.Bijective ((range T).mkQ.comp (ker S).subtype))
    (ha : ∀ g v w, act g v w → w = b g v)
    (ht : ∀ g v, T (a g v) = b g (T v))
    (hs : ∀ g (v : ker S), (π g v).val = b g v.val) :
    CokerAction (G := G) act T S π := by
  let e := LinearEquiv.ofBijective _ bij
  refine ⟨e.symm,?_⟩
  intro g v w hw
  apply e.injective
  rw [LinearEquiv.apply_symm_apply,ha g v w hw]
  let u := e.symm ((range T).mkQ v)
  have hu : (range T).mkQ u.val = (range T).mkQ v := e.apply_symm_apply _
  change (range T).mkQ (b g v) = (range T).mkQ (π g u).val
  rw [hs]
  apply (Submodule.Quotient.eq (range T)).mpr
  rw [← map_sub]
  obtain ⟨z,hz⟩ := (Submodule.Quotient.eq (range T)).mp hu.symm
  exact ⟨a g z,by rw [ht,hz]⟩

lemma factor_coker (hm : Closed M) {a : LinearAction r D} {b : LinearAction r E}
    {A : Action D E} {σ : Symbol D E} (h : Intertwines a b A)
    (hp : PrincipalSymbol 1 A σ) (he : ∀ x ξ, ξ ≠ 0 → Function.Bijective (σ x ξ))
    (u : AdjointData A σ) (hu : Intertwines b a u.op) :
    CokerAction (G := G) (Translates b) A u.op (actKernel hu) :=
  coker_of_bijective (G := G) _ _ _ _ (translate a) (translate b)
    (ProductFredholm.factor hm hp ⟨σ,hp,he⟩ u)
    (fun _ _ _ => translate_eq) ((intertwines_iff _ _ _).mp h) (fun _ _ => rfl)

lemma block_commutes (a : LinearAction r D) (b : LinearAction r E)
    (h : LinearAction r F) (k : LinearAction r H)
    (T : Block D.sections E.sections F.sections H.sections)
    (ha : Intertwines a h T.A) (hb : Intertwines a k T.B)
    (hc : Intertwines b h T.C) (hd : Intertwines b k T.D)
    (g : G.G) (v : D.sections × E.sections) :
    T.graded (translatePair a b g v) = translatePair h k g (T.graded v) := by
  change (T.A (translate a g v.1) + -T.C (translate b g v.2),
    T.B (translate a g v.1) + T.D (translate b g v.2)) =
    (translate h g (T.A v.1 + -T.C v.2),translate k g (T.B v.1 + T.D v.2))
  rw [(intertwines_iff _ _ _).mp ha,(intertwines_iff _ _ _).mp hb,
    (intertwines_iff _ _ _).mp hc,(intertwines_iff _ _ _).mp hd,map_add,map_neg,map_add]
end

section
variable {G : Type} [Group G] {U V W : Type}
  [AddCommMonoid U] [Module ℂ U] [AddCommMonoid V] [Module ℂ V]
  [AddCommMonoid W] [Module ℂ W]

def splitRep (e : U ≃ₗ[ℂ] (V × W)) (a : Representation ℂ G V) (b : Representation ℂ G W) :
    Representation ℂ G U :=
  e.symm.conjRingEquiv.toMonoidHom.comp (a.prod b)

theorem splitRep_trace (e : U ≃ₗ[ℂ] (V × W)) (a : Representation ℂ G V)
    (b : Representation ℂ G W) [Module.Finite ℂ U] (g : G) :
    trace ℂ _ (splitRep e a b g) = trace ℂ _ (a g) + trace ℂ _ (b g) := by
  obtain ⟨fv,fw,_⟩ := splitRank e
  let : AddCommGroup U := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
  change trace ℂ _ (e.symm.conj ((a g).prodMap (b g))) = _
  exact (trace_conj' _ e.symm).trans (trace_prodMap' (a g) (b g))
end

/-- The missing tensor action and the two intertwining laws for adjoints. -/
structure FourthAction {d : BundleData} (J : ProductAction d) (c : Corners d) where
  z : LinearAction J.z c.fourth.total
  law : TensorAction c.fourth J.i J.globalChart J.e' J.f' z J.product
  a : Intertwines J.e' J.e c.a.op
  b : Intertwines J.f' J.f c.b.op

namespace FourthAction
variable {d : BundleData} {J : ProductAction d} {c : Corners d}
  (u : FourthAction J c) (p : Grid c)

def mp : ProductAction c.mp :=
  ⟨J.group,J.i,J.globalChart,J.unit,J.x,J.y,J.z,J.product,
   J.e',J.e,J.f,J.f',u.a,J.eqB,J.hor,J.src,u.z,J.horLaw,J.srcLaw,u.law⟩

def pm : ProductAction c.pm :=
  ⟨J.group,J.i,J.globalChart,J.unit,J.x,J.y,J.z,J.product,
   J.e,J.e',J.f',J.f,J.eqA,u.b,J.ver,u.z,J.src,J.verLaw,u.law,J.srcLaw⟩

def mm : ProductAction c.mm :=
  ⟨J.group,J.i,J.globalChart,J.unit,J.x,J.y,J.z,J.product,
   J.e',J.e,J.f',J.f,u.a,u.b,u.z,J.ver,J.hor,u.law,J.verLaw,J.horLaw⟩

include u in
theorem commutes (g : J.group.G) (s : d.D.total.sections × c.fourth.total.sections) :
    p.plus.graded (translatePair J.src u.z g s) =
      translatePair J.hor J.ver g (p.plus.graded s) :=
  block_commutes _ _ _ _ p.plus
    (LiftAveraging.horizontal_intertwines J p.pp.actions)
    (LiftAveraging.vertical_intertwines J p.pp.actions)
    (LiftAveraging.vertical_intertwines u.mm p.mm.actions)
    (LiftAveraging.horizontal_intertwines u.mm p.mm.actions) g s

theorem translated (g : J.group.G) (s t : d.D.total.sections × c.fourth.total.sections)
    (h : PairTranslates J.src u.z g s t) :
    PairTranslates J.hor J.ver g (p.plus.graded s) (p.plus.graded t) := by
  rw [translatePair_eq h,u.commutes]
  exact ⟨translates J.hor g _,translates J.ver g _⟩

variable (hs : p.Split)

def evenRep : Representation ℂ J.group.G (ker p.plus.graded) :=
  splitRep (splitJoint p.plus.graded p.pp.hor p.pp.ver p.mm.hor p.mm.ver hs.1)
    (jointRep J p.pp.actions) (jointRep u.mm p.mm.actions)

def oddRep : Representation ℂ J.group.G (ker p.minus.graded) :=
  splitRep (splitJoint p.minus.graded p.mp.hor p.mp.ver p.pm.hor p.pm.ver hs.2)
    (jointRep u.mp p.mp.actions) (jointRep u.pm p.pm.actions)

theorem even_action : PairAction (T := p.plus.graded) J.src u.z (u.evenRep p hs) := by
  intro g v
  exact ⟨translates J.src g v.val.1,translates u.z g v.val.2⟩

theorem odd_action : PairAction (T := p.minus.graded) J.hor J.ver (u.oddRep p hs) := by
  intro g v
  exact ⟨translates J.hor g v.val.1,translates J.ver g v.val.2⟩

theorem coker (bij : Function.Bijective ((range p.plus.graded).mkQ.comp
    (ker p.minus.graded).subtype)) :
    CokerAction (G := J.group) (PairTranslates J.hor J.ver)
      p.plus.graded p.minus.graded (u.oddRep p hs) :=
  coker_of_bijective (G := J.group) _ _ _ _ (translatePair J.src u.z)
    (translatePair J.hor J.ver) bij (fun _ _ _ => translatePair_eq) (u.commutes p)
    (fun _ _ => rfl)

set_option maxHeartbeats 1200000 in
theorem even_trace [FiniteDimensional ℂ (ker p.plus.graded)] (g : J.group.G) :
    trace ℂ _ (u.evenRep p hs g) =
      trace ℂ _ (actKernel J.eqA g) * trace ℂ _ (actKernel J.eqB g) +
      trace ℂ _ (actKernel u.a g) * trace ℂ _ (actKernel u.b g) := by
  refine (splitRep_trace (splitJoint p.plus.graded p.pp.hor p.pp.ver p.mm.hor p.mm.ver hs.1)
    (jointRep J p.pp.actions) (jointRep u.mm p.mm.actions) g).trans ?_
  exact congrArg₂ (· + ·) (productKernel_trace J p.pp.actions g)
    (productKernel_trace u.mm p.mm.actions g)

set_option maxHeartbeats 1200000 in
theorem odd_trace [FiniteDimensional ℂ (ker p.minus.graded)] (g : J.group.G) :
    trace ℂ _ (u.oddRep p hs g) =
      trace ℂ _ (actKernel u.a g) * trace ℂ _ (actKernel J.eqB g) +
      trace ℂ _ (actKernel J.eqA g) * trace ℂ _ (actKernel u.b g) := by
  refine (splitRep_trace (splitJoint p.minus.graded p.mp.hor p.mp.ver p.pm.hor p.pm.ver hs.2)
    (jointRep u.mp p.mp.actions) (jointRep u.pm p.pm.actions) g).trans ?_
  exact congrArg₂ (· + ·) (productKernel_trace u.mp p.mp.actions g)
    (productKernel_trace u.pm p.pm.actions g)

set_option maxHeartbeats 1200000 in
include u in
theorem formula (hr : p.Result)
    (bij : Function.Bijective ((range p.plus.graded).mkQ.comp (ker p.minus.graded).subtype)) :
    External J p := by
  obtain ⟨_,split,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hi⟩ := hr
  obtain ⟨_,_,_,_,_,_,fp,fm,_⟩ := hi
  refine ⟨u.z,u.law,u.a,u.b,u.translated p,
    Twist.finiteKernel d.hX (P := d.A) (m := 1) ⟨d.α,d.pa,d.ea⟩,
    Twist.finiteKernel d.hX (P := c.a.op) (m := 1) ⟨c.a.sym,c.a.principal,c.a.invertible⟩,
    actKernel J.eqA,actKernel u.a,actKernel J.eqB,actKernel u.b,
    u.evenRep p split,u.oddRep p split,
    fun g v => translates J.e g v.val,fun g v => translates J.e' g v.val,
    fun g v => translates J.f g v.val,fun g v => translates J.f' g v.val,
    u.even_action p split,u.odd_action p split,
    factor_coker d.hX J.eqA d.pa d.ea c.a u.a,
    factor_coker d.hF J.eqB d.pb d.eb c.b u.b,u.coker p split bij,?_⟩
  intro g
  rw [u.even_trace p split g,u.odd_trace p split g]
  ring
end FourthAction

theorem external : Spec.external := by
  intro d h J
  obtain ⟨c,Z,hc,hz,ha,hb⟩ := ProductCorners.external adjoints d J
  obtain ⟨p⟩ := liftGrid d c
  obtain ⟨hr,bij⟩ := p.index_and_quotient hc
  let u : FourthAction J c := ⟨Z,hz,ha,hb⟩
  exact ⟨c,p,hr,u.formula p hr bij⟩

end IndexGeometry.GEO12.CompactProduct
