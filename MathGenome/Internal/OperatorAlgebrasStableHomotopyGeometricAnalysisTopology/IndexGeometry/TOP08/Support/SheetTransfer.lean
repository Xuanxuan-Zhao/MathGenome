import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Covering
import Mathlib.Analysis.Convex.Contractible
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SmallChainHomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SheetTransfer
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LocalCoefficients
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.EilenbergZilber
noncomputable section
namespace IndexGeometry.TOP08.SheetTransfer
open IndexGeometry.TOP08.IntersectionSheets
open GEO12 IndexGeometry.TOP08.Geometry JointTopology.Homotopy.HCover.Spec IntersectionSpec
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open JointTopology
open scoped Manifold ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {M : Space} {p q : ℕ}
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {b : M}
open DiskProduct P202Specs.SingularChains
open DiskSpec hiding E
variable {k : ℕ}
open scoped TensorProduct
open P202Specs.ShuffleModel P202Specs.CupProduct LocalSpec.Singular
lemma backEval_pure (ψ : Cn Y q →ₗ[ℤ] ℤ) (a : Cn Y p) (b : Cn Y q) :
    backEval ψ (a ⊗ₜ[ℤ] b) = ψ b • a := by
  simp [backEval]
lemma slant_boundary {τ : Cn (X × Y) (p+q+1) →ₗ[ℤ] ℤ}
    (hτ : ∀ z, τ (boundary ℤ ℤ (TopCat.of (X × Y)) (p+q+1) z) = 0)
    (c : Cn X (p+1)) (d : Cn Y (q+1)) :
    slant (p:=p) (q:=q+1) rfl τ (boundary ℤ ℤ (TopCat.of X) p c) d +
      (-1 : ℤ)^(p+1) • slant (p:=p+1) (q:=q) (by omega) τ c
        (boundary ℤ ℤ (TopCat.of Y) q d) = 0 := by
  have eq := P202.EilenbergZilber.boundary_shuffle_positive ℤ (TopCat.of X) (TopCat.of Y) p q c d
  have he := congrArg τ eq
  rw [map_add,map_zsmul] at he
  exact he.symm.trans (hτ _)


lemma backEval_boundary (ψ : Cn Y q →ₗ[ℤ] ℤ)
    (w : Cn Y (p+1) ⊗[ℤ] Cn Y q) :
    backEval ψ (TensorProduct.map (chainBoundary ℤ (TopCat.of Y) p) LinearMap.id w) =
    chainBoundary ℤ (TopCat.of Y) p (backEval ψ w) := by
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a b => rw [TensorProduct.map_tmul,LinearMap.id_apply,backEval_pure,backEval_pure,map_zsmul]

lemma backEval_slant {τ : Cn (X × Y) (p+q+1) →ₗ[ℤ] ℤ}
    (hτ : ∀ z, τ (boundary ℤ ℤ (TopCat.of (X × Y)) (p+q+1) z) = 0)
    (c : Cn X (p+1)) (w : Cn Y p ⊗[ℤ] Cn Y (q+1)) :
    (-1 : ℤ)^p • backEval (slant (p:=p+1) (q:=q) (by omega) τ c)
      (TensorProduct.map LinearMap.id (chainBoundary ℤ (TopCat.of Y) q) w) =
      backEval (slant (p:=p) (q:=q+1) rfl τ (boundary ℤ ℤ (TopCat.of X) p c)) w := by
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,smul_add,ha,hb]
  | tmul a b =>
    rw [TensorProduct.map_tmul,LinearMap.id_apply,backEval_pure,backEval_pure,smul_smul]
    have e := slant_boundary hτ c b
    rw [pow_succ,mul_neg_one,neg_smul,← sub_eq_add_neg,sub_eq_zero] at e
    simp only [zsmul_eq_mul,Int.cast_id] at e
    exact congrArg (fun t : ℤ => t • a) e.symm

/-- The signed transfer commutes with boundary up to the contribution
of the boundary of the ambient representative. -/
theorem transfer_boundary {τ : Cn (X × Y) (p+q+1) →ₗ[ℤ] ℤ}
    (hτ : ∀ z, τ (boundary ℤ ℤ (TopCat.of (X × Y)) (p+q+1) z) = 0)
    (v : Cn Y (p+q+1)) (c : Cn X (p+1)) :
    chainBoundary ℤ (TopCat.of Y) p (transfer (p:=p+1) (q:=q) (by omega) τ v c) -
      transfer (p:=p) (q:=q+1) rfl τ v (boundary ℤ ℤ (TopCat.of X) p c) =
    (-1 : ℤ)^q • backEval (slant (p:=p+1) (q:=q) (by omega) τ c)
      (awPart (TopCat.of Y) (p:=p) (q:=q) rfl (boundary ℤ ℤ (TopCat.of Y) (p+q) v)) := by
  rw [LocalCoefficients.Singular.aw_boundary,map_add,map_zsmul,backEval_boundary,
    backEval_slant hτ,transfer,transfer,map_zsmul,pow_succ,mul_neg_one,neg_smul,
    sub_neg_eq_add,smul_add]
  rfl

open private cycle_bd from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

lemma backEval_map {Z : TopCat.{0}} (f : Z ⟶ TopCat.of Y) (ψ : Cn Y q →ₗ[ℤ] ℤ)
    (w : Chains ℤ Z p ⊗[ℤ] Chains ℤ Z q) :
    backEval ψ (TensorProduct.map ((chainMap ℤ ℤ f).f p).hom
      ((chainMap ℤ ℤ f).f q).hom w) =
    ((chainMap ℤ ℤ f).f p).hom (backEval (Y:=Z) (ψ.comp ((chainMap ℤ ℤ f).f q).hom) w) := by
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a b => rw [TensorProduct.map_tmul,backEval_pure,backEval_pure,map_zsmul]; rfl

theorem transfer_relative_boundary {τ : Cn (X × Y) (p+q+1) →ₗ[ℤ] ℤ}
    (hτ : ∀ z, τ (boundary ℤ ℤ (TopCat.of (X × Y)) (p+q+1) z) = 0)
    {K : Set Y} {v : Cn Y (p+q+1)}
    {u : SupportedGroup ℤ Y K (p+q+1)} (hv : Represents ℤ (supportedPair Y K) v u)
    (c : Cn X (p+1)) :
    ∃ w : Chains ℤ (supportedPair Y K).sub p,
      chainBoundary ℤ (TopCat.of Y) p (transfer (p:=p+1) (q:=q) (by omega) τ v c) -
        transfer (p:=p) (q:=q+1) rfl τ v (boundary ℤ ℤ (TopCat.of X) p c) =
      ((chainMap ℤ ℤ (supportedPair Y K).inclusion).f p).hom w := by
  let P := supportedPair Y K
  obtain ⟨z,hz⟩ := cycle_bd ℤ (P:=P) (a:=v) hv.choose
  change ((chainMap ℤ ℤ P.inclusion).f (p+q)).hom z =
    boundary ℤ ℤ (TopCat.of Y) (p+q) v at hz
  rw [transfer_boundary hτ,← hz]
  have eq := LocalCoefficients.Singular.aw_natural P.inclusion (p:=p) (q:=q) rfl z
  change awPart (TopCat.of Y) (p:=p) (q:=q) rfl _ = _ at eq
  rw [eq]
  let ψ := slant (p:=p+1) (q:=q) (by omega) τ c
  let t := awPart P.sub (p:=p) (q:=q) rfl z
  let w := backEval (Y:=P.sub) (ψ.comp ((chainMap ℤ ℤ P.inclusion).f q).hom) t
  refine ⟨(-1 : ℤ)^q • w,?_⟩
  rw [map_zsmul]
  exact congrArg (fun a : Cn Y p => (-1 : ℤ)^q • a)
    (backEval_map (Y:=Y) (p:=p) (q:=q) P.inclusion ψ t)


open private mod_rep mod_boundary modBd mod_support decompose from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

theorem slant_closed (h : p+q=k) {τ : Cn (X × Y) k →ₗ[ℤ] ℤ}
    (hτ : ∀ z, τ (boundary ℤ ℤ (TopCat.of (X × Y)) k z) = 0)
    {c : Cn X p} (hc : cycle c) (d : Cn Y (q+1)) :
    slant h τ c (boundary ℤ ℤ (TopCat.of Y) q d) = 0 := by
  cases p with
  | zero =>
    have he : k = q := by omega
    revert h
    subst k
    intro h
    have e := P202.EilenbergZilber.boundary_shuffle_zero_left ℤ
      (TopCat.of X) (TopCat.of Y) q c d
    exact (congrArg τ e.symm).trans (hτ _)
  | succ p =>
    have he : k = p+q+1 := by omega
    revert h
    subst k
    intro h
    have e := slant_boundary hτ c d
    have hz : boundary ℤ ℤ (TopCat.of X) p c = 0 := hc p
    rw [hz,show slant (p:=p) (q:=q+1) rfl τ 0 d = 0 by simp [slant],
      zero_add,smul_eq_zero] at e
    exact e.resolve_left (by simp)

theorem transfer_change_boundary {τ : Cn (X × Y) (p+q) →ₗ[ℤ] ℤ}
    (hτ : ∀ z, τ (boundary ℤ ℤ (TopCat.of (X × Y)) (p+q) z) = 0)
    {c : Cn X p} (hc : cycle c) (w : Cn Y (p+q+1)) :
    ∃ z, transfer (p:=p) (q:=q) rfl τ (boundary ℤ ℤ (TopCat.of Y) (p+q) w) c =
      boundary ℤ ℤ (TopCat.of Y) p z := by
  let ψ := slant (p:=p) (q:=q) rfl τ c
  have van (t : Cn Y p ⊗[ℤ] Cn Y (q+1)) :
      backEval ψ (TensorProduct.map LinearMap.id (chainBoundary ℤ (TopCat.of Y) q) t) = 0 := by
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
    | tmul a b =>
      rw [TensorProduct.map_tmul,backEval_pure,show ψ (chainBoundary ℤ (TopCat.of Y) q b) = 0 from
        slant_closed rfl hτ hc b,zero_smul]
  refine ⟨(-1 : ℤ)^q • backEval ψ (awPart (TopCat.of Y) (p:=p+1) (q:=q) (by omega) w),?_⟩
  rw [transfer,LocalCoefficients.Singular.aw_boundary,map_add,map_zsmul,van,
    smul_zero,add_zero,backEval_boundary,map_zsmul]
  rfl

theorem transfer_change_rep (h : p+q=k) {τ : Cn (X × Y) k →ₗ[ℤ] ℤ}
    (hτ : ∀ z, τ (boundary ℤ ℤ (TopCat.of (X × Y)) k z) = 0)
    {c : Cn X p} (hc : cycle c) {K : Set Y} {v v' : Cn Y k}
    (hv : Same ℤ (supportedPair Y K) v v') {u : SupportedGroup ℤ Y K p}
    (hr : Represents ℤ (supportedPair Y K) (transfer h τ v' c) u) :
    Represents ℤ (supportedPair Y K) (transfer h τ v c) u := by
  subst k
  let P := supportedPair Y K
  obtain ⟨z,w,⟨a,ha⟩,he⟩ := decompose ℤ hv
  change ((chainMap ℤ ℤ P.inclusion).f (p+q)).hom a = w at ha
  change Cn Y (p+q) at w
  change Cn Y (p+q+1) at z
  change v - v' = (show Cn Y (p+q) from boundary ℤ ℤ (TopCat.of Y) (p+q) z) + w at he
  obtain ⟨t,ht⟩ := transfer_change_boundary hτ hc z
  rw [mod_rep,(mod_rep ℤ).mp hr,eq_comm,← sub_eq_zero,← map_sub]
  have sub (x y : Cn Y (p+q)) :
      transfer (p:=p) (q:=q) rfl τ (x-y) c =
        transfer (p:=p) (q:=q) rfl τ x c - transfer (p:=p) (q:=q) rfl τ y c := by
    simp only [transfer,map_sub,smul_sub]
  rw [← sub,he,← ha]
  have add (x y : Cn Y (p+q)) :
      transfer (p:=p) (q:=q) rfl τ (x+y) c =
        transfer (p:=p) (q:=q) rfl τ x c + transfer (p:=p) (q:=q) rfl τ y c := by
    simp only [transfer,map_add,smul_add]
  rw [add,ht,map_add]
  refine (congrArg (· + _) (mod_boundary ℤ (supportedPair Y K) p t)).trans ?_
  rw [zero_add]
  apply mod_support
  have eq := LocalCoefficients.Singular.aw_natural P.inclusion (p:=p) (q:=q) rfl a
  change awPart (TopCat.of Y) (p:=p) (q:=q) rfl _ = _ at eq
  rw [transfer,eq]
  let ψ := slant (p:=p) (q:=q) rfl τ c
  let t₁ := awPart P.sub (p:=p) (q:=q) rfl a
  let w₁ := backEval (Y:=P.sub) (ψ.comp ((chainMap ℤ ℤ P.inclusion).f q).hom) t₁
  refine ⟨(-1 : ℤ)^q • w₁,?_⟩
  rw [map_zsmul]
  exact congrArg (fun b : Cn Y p => (-1 : ℤ)^q • b)
    (backEval_map (Y:=Y) (p:=p) (q:=q) P.inclusion ψ t₁).symm

def aug (Y : Type) [TopologicalSpace Y] : Cn Y 0 →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ fun _ => LinearMap.id

lemma aug_back (ψ : Cn Y q →ₗ[ℤ] ℤ) (v : Cn Y q) :
    aug Y (backEval ψ (awPart (TopCat.of Y) (Nat.zero_add q) v)) = ψ v := by
  let L := (aug Y).comp ((backEval ψ).comp (awPart (TopCat.of Y) (Nat.zero_add q)))
  suffices L = ψ from DFunLike.congr_fun this v
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Cn Y q)).ext
  intro σ
  change aug Y (backEval ψ (awPart (TopCat.of Y) (Nat.zero_add q) (Finsupp.single σ 1))) =
    ψ (Finsupp.single σ 1)
  rw [LocalCoefficients.Singular.aw_single,P202.AlexanderWhitney.interval_self,
    backEval_pure,map_zsmul]
  simp [aug]

theorem transfer_vertex (τ : Cn (X × Y) q →ₗ[ℤ] ℤ) (v : Cn Y q)
    (σ : Simplex (TopCat.of X) 0) :
    aug Y (transfer (Nat.zero_add q) τ v (Finsupp.single σ 1)) =
      (-1 : ℤ)^q • τ (imageChain
        (⟨fun y => (simplexEquiv (TopCat.of X) 0 σ (Convexity.StdSimplex.single 0),y),
          continuous_const.prodMk continuous_id⟩ : C(Y,X × Y)) v) := by
  rw [transfer,map_zsmul,aug_back]
  exact congrArg (fun a => (-1 : ℤ)^q • τ a)
    (LinearMap.congr_fun (P202.ShuffleBoundary.component_zero_left_map ℤ
      (Y:=TopCat.of Y) σ q) v)

theorem transfer_sub (h : p+q=k) (τ : Cn (X × Y) k →ₗ[ℤ] ℤ) (v : Cn Y k)
    (c d : Cn X p) :
    transfer h τ v (c-d) = transfer h τ v c - transfer h τ v d := by
  unfold transfer
  generalize awPart (TopCat.of Y) h v = w
  induction w using TensorProduct.inductionOn with
  | add a b ha hb =>
    simp only [map_add,smul_add,ha,hb]
    abel
  | tmul a b =>
    rw [backEval_pure,backEval_pure,backEval_pure]
    have eq (x : Cn X p) : slant h τ x b = τ (castChains ℤ h (shuffleComponent ℤ (TopCat.of X) (TopCat.of Y) p q (x ⊗ₜ[ℤ] b))) := rfl
    simp only [eq,TensorProduct.sub_tmul,map_sub,sub_smul,smul_sub]

theorem transfer_boundary_mod (h : p+q=k) {τ : Cn (X × Y) k →ₗ[ℤ] ℤ}
    (hτ : ∀ z, τ (boundary ℤ ℤ (TopCat.of (X × Y)) k z) = 0)
    {K : Set Y} {v : Cn Y k} {u : SupportedGroup ℤ Y K k}
    (hv : Represents ℤ (supportedPair Y K) v u) (w : Cn X (p+1)) :
    modBd ℤ (supportedPair Y K) p
      (transfer h τ v (boundary ℤ ℤ (TopCat.of X) p w)) = 0 := by
  subst k
  cases q with
  | zero =>
    have e : slant (p:=p) (q:=0) rfl τ (boundary ℤ ℤ (TopCat.of X) p w) = 0 := by
      apply LinearMap.ext
      intro d
      exact (congrArg τ (P202.EilenbergZilber.boundary_shuffle_zero_right ℤ
        (TopCat.of X) (TopCat.of Y) p w d).symm).trans (hτ _)
    rw [transfer,e]
    simp [backEval]
  | succ q =>
    obtain ⟨a,ha⟩ := transfer_relative_boundary (q:=q) hτ hv w
    have e := mod_support ℤ (supportedPair Y K) (a:=_ - _) ⟨a,ha.symm⟩
    rw [map_sub,sub_eq_zero] at e
    exact e.symm.trans (mod_boundary ℤ _ p _)

open P202.SmallChainHomology P202.SingularSubdivision P202Specs.SingularSubdivision

theorem subdivide_rep (P : Pair.{0}) {v : Chains ℤ P.space k}
    {u : relativeHomology ℤ ℤ P k} (hv : Represents ℤ P v u) (m : ℕ) :
    Represents ℤ P (iterateSubdivision ℤ P.space k m v) u := by
  induction m with
  | zero => exact hv
  | succ m ih =>
    rw [iterateSubdivision_succ]
    generalize iterateSubdivision ℤ P.space k m v = a at ih ⊢
    rw [mod_rep,(mod_rep ℤ).mp ih,eq_comm,← sub_eq_zero,← map_sub]
    cases k with
    | zero =>
      have e := iterateHomotopy_identity_zero ℤ P.space 1 a
      rw [iterateSubdivision_succ,iterateSubdivision_zero] at e
      rw [← e]
      exact mod_boundary ℤ P 0 _
    | succ k =>
      obtain ⟨b,hb⟩ := cycle_bd ℤ (P:=P) (a:=a) ih.choose
      change ((chainMap ℤ ℤ P.inclusion).f k).hom b = boundary ℤ ℤ P.space k a at hb
      rw [← homotopy_identity,← hb,homotopy_natural,map_add]
      exact (congrArg₂ (· + ·) (mod_boundary ℤ P (k+1) _)
        (mod_support ℤ P ⟨_,rfl⟩)).trans (zero_add _)

theorem subdivide_cycle {c : Cn X p} (hc : cycle c) (m : ℕ) :
    cycle (iterateSubdivision ℤ (TopCat.of X) p m c) ∧
      homologous (iterateSubdivision ℤ (TopCat.of X) p m c) c := by
  refine ⟨?_,iterateHomotopy ℤ (TopCat.of X) p m c,?_⟩
  · intro j
    by_cases hj : (ComplexShape.down ℕ).Rel p j
    · change j+1=p at hj
      subst p
      have e := iterateSubdivision_boundary ℤ (TopCat.of X) j m c
      have z : chainDifferential ℤ (TopCat.of X) j c = 0 := hc _
      rw [z,map_zero] at e
      exact e
    · rw [(complex ℤ ℤ (TopCat.of X)).shape _ _ hj]
      rfl
  · cases p with
    | zero => exact iterateHomotopy_identity_zero ℤ (TopCat.of X) m c
    | succ p =>
      have e := iterateHomotopy_identity ℤ (TopCat.of X) p m c
      have z : chainDifferential ℤ (TopCat.of X) p c = 0 := hc _
      rw [z,map_zero,add_zero] at e
      exact e

theorem image_boundary (f : C(X,Y)) (w : Cn X (p+1)) :
    imageChain f (boundary ℤ ℤ (TopCat.of X) p w) =
      boundary ℤ ℤ (TopCat.of Y) p (imageChain f w) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((chainMap ℤ ℤ (TopCat.ofHom f)).comm (p+1) p).symm) w

theorem image_rep (K : Set Y) (f : C(X,Y)) {c : Cn X p} (hc : cycle c) :
    ∃ u, Represents ℤ (supportedPair Y K) (imageChain f c) u := by
  suffices aux : ∀ (P : Pair.{0}) (n : ℕ) (a : Chains ℤ P.space n),
      (complex ℤ ℤ P.space).d n (n-1) a = 0 →
      ∃ u, Represents ℤ P a u by
    apply aux
    have e := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      ((chainMap ℤ ℤ (TopCat.ofHom f)).comm p (p-1))) c
    change _ = imageChain f (((complex ℤ ℤ (TopCat.of X)).d p (p-1)).hom c) at e
    rw [hc] at e
    unfold imageChain at e
    erw [map_zero] at e
    exact e
  intro P n a h
  suffices z : (ordinary ℤ ℤ P).d n ((n : ℤ)-1) (rel ℤ P a) = 0 from ⟨_,z,rfl⟩
  cases n with
  | zero =>
    have he := (projection (ordinaryFunctor ℤ ℤ) P).comm 0 (-1)
    erw [P202.SingularChains.ordinary_boundary_zero ℤ ℤ P.space (-1), Limits.zero_comp] at he
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he)
      ((ordinaryNonnegativeIso ℤ ℤ P.space 0).inv a)
  | succ n =>
    change boundary ℤ ℤ P.space n a = 0 at h
    rw [show ((n+1 : ℕ) : ℤ)-1 = (n : ℤ) by omega,rel_boundary,h]
    simp [rel]

open P202Specs.SmallChainHomology

theorem small_rep {ι : Type} (U : OpenCover (TopCat.of Y) ι)
    {K : Set Y} {v : Cn Y k} {u : SupportedGroup ℤ Y K k}
    (hv : Represents ℤ (supportedPair Y K) v u) :
    ∃ v' : Cn Y k, IsSmall U.sets v' ∧ Same ℤ (supportedPair Y K) v v' := by
  obtain ⟨m,hm⟩ := eventualSmall_of_generators ℤ (TopCat.of Y) U k
    (P202.SmallChainSubdivision.eventualSmall_generator ℤ _ _ U.isOpen U.covers k) v
  exact ⟨_,hm,u,hv,subdivide_rep _ hv m⟩

theorem small_cycle {ι : Type} (U : OpenCover (TopCat.of X) ι)
    {c : Cn X p} (hc : cycle c) :
    ∃ d : Cn X p, IsSmall U.sets d ∧ cycle d ∧ homologous d c := by
  obtain ⟨m,hm⟩ := eventualSmall_of_generators ℤ (TopCat.of X) U p
    (P202.SmallChainSubdivision.eventualSmall_generator ℤ _ _ U.isOpen U.covers p) c
  exact ⟨_,hm,subdivide_cycle hc m⟩

theorem compare_small (h : p+q=k) (f : C(X,Y)) {K : Set Y}
    {τ : Cn (X × Y) k →ₗ[ℤ] ℤ}
    (hτ : ∀ z, τ (boundary ℤ ℤ (TopCat.of (X × Y)) k z) = 0)
    {v v' : Cn Y k} (hv : Same ℤ (supportedPair Y K) v v')
    {ι : Type} (U : OpenCover (TopCat.of X) ι)
    (localEq : ∀ d : Cn X p, IsSmall U.sets d → cycle d →
      modBd ℤ (supportedPair Y K) p (transfer h τ v' d) =
      modBd ℤ (supportedPair Y K) p (imageChain f d))
    {c : Cn X p} (hc : cycle c) :
    Same ℤ (supportedPair Y K) (transfer h τ v c) (imageChain f c) := by
  obtain ⟨d,hd,hcy,w,hw⟩ := small_cycle U hc
  obtain ⟨u,hu⟩ := image_rep K f hc
  refine ⟨u,transfer_change_rep h hτ hc hv ?_,hu⟩
  let L := modBd ℤ (supportedPair Y K) p
  have et := transfer_boundary_mod h hτ hv.choose_spec.2 w
  rw [hw,transfer_sub,map_sub,sub_eq_zero] at et
  have ei : L (imageChain f d) = L (imageChain f c) := by
    rw [← sub_eq_zero,← map_sub]
    have sub : imageChain f d - imageChain f c = imageChain f (d-c) :=
      (map_sub ((chainMap ℤ ℤ (TopCat.ofHom f)).f p).hom d c).symm
    rw [sub,← hw,image_boundary]
    exact mod_boundary ℤ _ p _
  exact (mod_rep ℤ).mpr (((mod_rep ℤ).mp hu).trans
    (ei.symm.trans ((localEq d hd hcy).symm.trans et)))

open private cross_act support_map from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

theorem carried_iff (P : Pair.{0}) (c : Chains ℤ P.space p) :
    SupportedIn P.subspace c ↔
      ∃ z, ((chainMap ℤ ℤ P.inclusion).f p).hom z = c := by
  change SupportedIn P.subspace c ↔
    c ∈ Set.range (Finsupp.mapDomain ((TopCat.toSSet.map P.inclusion).app
      (Opposite.op (SimplexCategory.mk p))))
  rw [Finsupp.mem_range_mapDomain_iff _ (P202.RelativeSingularChains.simplex_injective P p) c]
  constructor
  · intro hc σ hσ
    by_contra hn
    exact hσ ((P202.RelativeSingularChains.simplex_image P p σ).mpr fun x =>
      hc (Set.mem_iUnion₂.mpr ⟨σ,Finsupp.mem_support_iff.mpr hn,x,rfl⟩))
  · intro h y hy
    obtain ⟨σ,hσ,x,rfl⟩ := Set.mem_iUnion₂.mp hy
    exact (P202.RelativeSingularChains.simplex_image P p σ).mp
      (Classical.byContradiction fun hn => Finsupp.mem_support_iff.mp hσ (h σ hn)) x

def GraphSupported (f : C(X,Y)) (τ : Cn (X × Y) k →ₗ[ℤ] ℤ) : Prop :=
  ∀ z, τ (((chainMap ℤ ℤ
    (supportedPair (X × Y) {w | f w.1 = w.2}).inclusion).f k).hom z) = 0

theorem slant_disjoint (h : p+q=k) {f : C(X,Y)} {τ : Cn (X × Y) k →ₗ[ℤ] ℤ}
    (hs : GraphSupported f τ) {A : Set X} {B : Set Y}
    (sep : ∀ x ∈ A, f x ∉ B) {c : Cn X p} {d : Cn Y q}
    (ha : SupportedIn A c) (hb : SupportedIn B d) : slant h τ c d = 0 := by
  subst k
  let P : Pair := ⟨TopCat.of X,A⟩
  let Q : Pair := ⟨TopCat.of Y,B⟩
  let G := supportedPair (X × Y) {w | f w.1 = w.2}
  obtain ⟨a,rfl⟩ := (carried_iff P c).mp ha
  obtain ⟨b,rfl⟩ := (carried_iff Q d).mp hb
  have e := cross_act ℤ P.inclusion Q.inclusion a b
  obtain ⟨z,hz⟩ := support_map ℤ G
    (P202Specs.AlexanderWhitney.productMap P.inclusion Q.inclusion)
    (fun w he => sep _ w.1.property (he.symm ▸ w.2.property)) (cross ℤ a b)
  exact (congrArg τ (hz.trans e).symm).trans (hs z)

theorem carried_push (P : Pair.{0}) (z : Chains ℤ P.sub p) :
    SupportedIn P.subspace (((chainMap ℤ ℤ P.inclusion).f p).hom z) :=
  (carried_iff P _).mpr ⟨z,rfl⟩

theorem transfer_carried (h : p+q=k) (τ : Cn (X × Y) k →ₗ[ℤ] ℤ)
    (c : Cn X p) {B : Set Y} {v : Cn Y k} (hb : SupportedIn B v) :
    SupportedIn B (transfer h τ v c) := by
  let P : Pair := ⟨TopCat.of Y,B⟩
  obtain ⟨a,rfl⟩ := (carried_iff P v).mp hb
  apply (carried_iff P _).mpr
  have eq := LocalCoefficients.Singular.aw_natural P.inclusion h a
  change awPart (TopCat.of Y) h _ = _ at eq
  rw [transfer,eq]
  let ψ := slant h τ c
  let t := awPart P.sub h a
  let w := backEval (Y:=P.sub) (ψ.comp ((chainMap ℤ ℤ P.inclusion).f q).hom) t
  refine ⟨(-1 : ℤ)^q • w,?_⟩
  rw [map_zsmul]
  exact congrArg (fun b : Cn Y p => (-1 : ℤ)^q • b)
    (backEval_map (Y:=Y) (p:=p) (q:=q) P.inclusion ψ t).symm

theorem back_disjoint {r n : ℕ} (e : r+q=n) (h : p+q=k) {f : C(X,Y)}
    {τ : Cn (X × Y) k →ₗ[ℤ] ℤ} (hs : GraphSupported f τ)
    {A : Set X} {B : Set Y} (sep : ∀ x ∈ A, f x ∉ B)
    {c : Cn X p} {v : Cn Y n} (ha : SupportedIn A c) (hb : SupportedIn B v) :
    backEval (slant h τ c) (awPart (TopCat.of Y) e v) = 0 := by
  let P : Pair := ⟨TopCat.of Y,B⟩
  obtain ⟨a,rfl⟩ := (carried_iff P v).mp hb
  have eq := LocalCoefficients.Singular.aw_natural P.inclusion e a
  change awPart (TopCat.of Y) e _ = _ at eq
  rw [eq]
  induction awPart P.sub e a using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | tmul x y =>
    rw [TensorProduct.map_tmul,backEval_pure,
      slant_disjoint h hs sep ha (carried_push P y),zero_smul]

theorem transfer_local (h : p+q=k) {f : C(X,Y)}
    {τ : Cn (X × Y) k →ₗ[ℤ] ℤ} (hs : GraphSupported f τ)
    {A : Set X} {B : Set Y} {c : Cn X p} {v : Cn Y k} (ha : SupportedIn A c)
    (small : ∀ σ ∈ v.support, Set.range (simplexEquiv (TopCat.of Y) k σ) ⊆ B ∨
      ∀ x ∈ A, f x ∉ Set.range (simplexEquiv (TopCat.of Y) k σ)) :
    SupportedIn B (transfer h τ v c) := by
  let L : Cn Y k →ₗ[ℤ] Cn Y p :=
    (-1 : ℤ)^q • ((backEval (slant h τ c)).comp (awPart (TopCat.of Y) h))
  change SupportedIn B (L v)
  have single (σ : Simplex (TopCat.of Y) k) (hσ : σ ∈ v.support) :
      SupportedIn B (L (Finsupp.single σ 1)) := by
    have ht : SupportedIn (Set.range (simplexEquiv (TopCat.of Y) k σ))
        (Finsupp.single σ (1 : ℤ)) := by
      intro y hy
      obtain ⟨s,hs',hy⟩ := Set.mem_iUnion₂.mp hy
      have : s = σ := by simpa using hs'
      subst s
      exact hy
    rcases small σ hσ with inside | disj
    · exact transfer_carried h τ c (Set.Subset.trans ht inside)
    · change SupportedIn B (transfer h τ (Finsupp.single σ 1) c)
      rw [transfer,back_disjoint h h hs disj ha ht,smul_zero]
      simp [SupportedIn,support]
  intro y hy
  obtain ⟨s,hs',hy⟩ := Set.mem_iUnion₂.mp hy
  have e : L v = ∑ σ ∈ v.support, v σ • L (Finsupp.single σ 1) := by
    simp only [← map_zsmul,← map_sum,Finsupp.smul_single_one]
    exact congrArg L (Finsupp.sum_single v).symm
  rw [e] at hs'
  obtain ⟨σ,hσ,hz⟩ := Finsupp.mem_support_finsetSum s hs'
  exact single σ hσ (Set.mem_iUnion₂.mpr ⟨s,Finsupp.support_smul hz,hy⟩)

theorem transfer_local_boundary {τ : Cn (X × Y) (p+q+1) →ₗ[ℤ] ℤ}
    (hτ : ∀ z, τ (boundary ℤ ℤ (TopCat.of (X × Y)) (p+q+1) z) = 0)
    {f : C(X,Y)} (hs : GraphSupported f τ) {A : Set X} {B : Set Y}
    (sep : ∀ x ∈ A, f x ∉ B) {v : Cn Y (p+q+1)} {c : Cn X (p+1)}
    (ha : SupportedIn A c) (hb : SupportedIn B (boundary ℤ ℤ (TopCat.of Y) (p+q) v)) :
    chainBoundary ℤ (TopCat.of Y) p (transfer (p:=p+1) (q:=q) (by omega) τ v c) =
      transfer (p:=p) (q:=q+1) rfl τ v (boundary ℤ ℤ (TopCat.of X) p c) := by
  apply sub_eq_zero.mp
  rw [transfer_boundary hτ,back_disjoint _ _ hs sep ha hb,smul_zero]

theorem compact_support (c : Cn X p) : IsCompact (support c) := by
  apply Set.Finite.isCompact_biUnion c.support.finite_toSet
  exact fun σ _ => isCompact_range (simplexEquiv (TopCat.of X) p σ).continuous

def vertical (x : X) : C(Y,X × Y) :=
  ⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩

theorem vertical_subdivision {f : C(X,Y)} {τ : Cn (X × Y) (k+1) →ₗ[ℤ] ℤ}
    (hτ : ∀ z, τ (boundary ℤ ℤ (TopCat.of (X × Y)) (k+1) z) = 0)
    (hs : GraphSupported f τ) (x : X) (v : Cn Y (k+1))
    (hx : f x ∉ support (boundary ℤ ℤ (TopCat.of Y) k v)) :
    τ (imageChain (vertical x) (subdivision ℤ (TopCat.of Y) (k+1) v)) =
      τ (imageChain (vertical x) v) := by
  let g := TopCat.ofHom (vertical (Y:=Y) x)
  let G := supportedPair (X × Y) {w | f w.1 = w.2}
  let d : Cn Y k := boundary ℤ ℤ (TopCat.of Y) k v
  let P : Pair := ⟨TopCat.of Y,support d⟩
  obtain ⟨a,ha⟩ := (carried_iff P (homotopy ℤ (TopCat.of Y) k d)).mp
    (homotopy_support ℤ (TopCat.of Y) k d)
  obtain ⟨z,hz⟩ := support_map ℤ G (P.inclusion ≫ g)
    (fun y e => hx ((show f x = y.val from e).symm ▸ y.property)) a
  have van : τ (imageChain (vertical x) (homotopy ℤ (TopCat.of Y) k d)) = 0 := by
    rw [← ha]
    have he : chainMap ℤ ℤ (P.inclusion ≫ g) =
        chainMap ℤ ℤ P.inclusion ≫ chainMap ℤ ℤ g := (chainFunctor ℤ ℤ).map_comp _ _
    change ((chainMap ℤ ℤ G.inclusion).f (k+1)).hom z =
      ((chainMap ℤ ℤ (P.inclusion ≫ g)).f (k+1)).hom a at hz
    rw [he] at hz
    exact (congrArg τ hz.symm).trans (hs z)
  apply sub_eq_zero.mp
  have lin (a b : Cn Y (k+1)) :
      τ (imageChain (vertical x) (a-b)) =
        τ (imageChain (vertical x) a) - τ (imageChain (vertical x) b) := by
    unfold imageChain
    rw [map_sub,map_sub]
  rw [← lin,← homotopy_identity]
  have closed := hτ (imageChain (vertical x) (homotopy ℤ (TopCat.of Y) (k+1) v))
  rw [← image_boundary] at closed
  unfold imageChain
  rw [map_add,map_add]
  exact (congrArg₂ (· + ·) closed van).trans (zero_add _)

def boundarySupport : {n : ℕ} → Cn Y n → Set Y
  | 0, _ => ∅
  | n+1, v => support (boundary ℤ ℤ (TopCat.of Y) n v)

theorem boundary_compact (v : Cn Y k) : IsCompact (boundarySupport v) := by
  cases k with
  | zero => exact isCompact_empty
  | succ n => exact compact_support (X:=Y) (p:=n) _

theorem boundary_outside {K : Set Y} {v : Cn Y k} {u : SupportedGroup ℤ Y K k}
    (hv : Represents ℤ (supportedPair Y K) v u) : boundarySupport v ⊆ Kᶜ := by
  cases k with
  | zero => exact Set.empty_subset _
  | succ n =>
    exact (carried_iff (supportedPair Y K) (p:=n) _).mpr
      (cycle_bd ℤ (P:=supportedPair Y K) (a:=v) hv.choose)

theorem subdivision_control {f : C(X,Y)} {τ : Cn (X × Y) k →ₗ[ℤ] ℤ}
    (hτ : ∀ z, τ (boundary ℤ ℤ (TopCat.of (X × Y)) k z) = 0)
    (hs : GraphSupported f τ) (v : Cn Y k) (m : ℕ) :
    let w := iterateSubdivision ℤ (TopCat.of Y) k m v
    boundarySupport w ⊆ boundarySupport v ∧
    ∀ x, f x ∉ boundarySupport v →
      τ (imageChain (vertical x) w) = τ (imageChain (vertical x) v) := by
  induction m with
  | zero => exact ⟨Set.Subset.rfl,fun _ _ => rfl⟩
  | succ m ih =>
    dsimp only at ih ⊢
    rw [iterateSubdivision_succ]
    cases k with
    | zero =>
      rw [subdivision_zero]
      exact ih
    | succ n =>
      refine ⟨Set.Subset.trans ?_ ih.1,fun x hx => ?_⟩
      · simp only [boundarySupport,subdivision_boundary]
        exact subdivision_support ℤ (TopCat.of Y) n _
      · exact (vertical_subdivision hτ hs x _ (fun h => hx (ih.1 h))).trans (ih.2 x hx)

theorem small_normalized [T2Space Y] {f : C(X,Y)} {τ : Cn (X × Y) k →ₗ[ℤ] ℤ}
    (hτ : ∀ z, τ (boundary ℤ ℤ (TopCat.of (X × Y)) k z) = 0)
    (hs : GraphSupported f τ) {K : Set Y} {v : Cn Y k} {u : SupportedGroup ℤ Y K k}
    (hv : Represents ℤ (supportedPair Y K) v u)
    (norm : ∀ x, f x ∈ K → ∀ᶠ z in 𝓝 x,
      (-1 : ℤ)^k • τ (imageChain (vertical z) v) = 1) :
    ∃ A : Set X, IsOpen A ∧ f ⁻¹' K ⊆ A ∧
      ∀ (ι : Type) (U : OpenCover (TopCat.of Y) ι),
      ∃ w : Cn Y k, IsSmall U.sets w ∧ Same ℤ (supportedPair Y K) v w ∧
        ∀ x ∈ A, f x ∉ boundarySupport w ∧
          (-1 : ℤ)^k • τ (imageChain (vertical x) w) = 1 := by
  let A := {x | f x ∉ boundarySupport v ∧
    (-1 : ℤ)^k • τ (imageChain (vertical x) v) = 1}
  refine ⟨interior A,isOpen_interior,?_,?_⟩
  · intro x hx
    have hy : f x ∈ (boundarySupport v)ᶜ := fun h => boundary_outside hv h hx
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.inter_mem (f.continuous.continuousAt
        ((boundary_compact v).isClosed.isOpen_compl.mem_nhds hy)) (norm x hx))
  · intro ι U
    obtain ⟨m,hm⟩ := eventualSmall_of_generators ℤ (TopCat.of Y) U k
      (P202.SmallChainSubdivision.eventualSmall_generator ℤ _ _ U.isOpen U.covers k) v
    refine ⟨_,hm,⟨u,hv,subdivide_rep _ hv m⟩,?_⟩
    intro x hx
    have ha : x ∈ A := interior_subset hx
    have h := subdivision_control hτ hs v m
    exact ⟨fun e => ha.1 (h.1 e),by rw [h.2 x ha.1]; exact ha.2⟩

theorem fill_positive [ContractibleSpace Y] (c : Cn Y (p+1))
    (hc : boundary ℤ ℤ (TopCat.of Y) p c = 0) :
    ∃ w, boundary ℤ ℤ (TopCat.of Y) (p+1) w = c := by
  let C := complex ℤ ℤ (TopCat.of Y)
  have hex : C.ExactAt (p+1) :=
    (C.exactAt_iff_isZero_homology (p+1)).mpr
      (P202.CupProduct.contractible_positive_homology ℤ (TopCat.of Y) (p+1) (by omega))
  have hsc := (C.exactAt_iff' (p+2) (p+1) p (by simp) (by simp)).mp hex
  exact (ShortComplex.moduleCat_exact_iff _).mp hsc c hc

theorem aug_image (f : C(X,Y)) (c : Cn X 0) : aug Y (imageChain f c) = aug X c := by
  induction c using Finsupp.induction_linear with
  | zero => simp [imageChain]
  | add a b ha hb => unfold imageChain at *; rw [map_add,map_add,ha,hb,map_add]
  | single s n => unfold imageChain; rw [P202.SingularChains.chainMap_single]; simp [aug]

theorem fill_zero [ContractibleSpace Y] (c : Cn Y 0) (hc : aug Y c = 0) :
    ∃ w, boundary ℤ ℤ (TopCat.of Y) 0 w = c := by
  obtain ⟨x,⟨H⟩⟩ := id_nullhomotopic Y
  let g := TopCat.ofHom (ContinuousMap.const Y x)
  let P := P202.PrismHomotopy.chainPrism ℤ ℤ
    (show TopCat.Homotopy g (𝟙 (TopCat.of Y)) from H.symm)
  have h := P.comm 0
  rw [Homotopy.dNext_zero_chainComplex,zero_add,Homotopy.prevD_chainComplex] at h
  have hi : chainMap ℤ ℤ (𝟙 (TopCat.of Y)) = 𝟙 _ := (chainFunctor ℤ ℤ).map_id _
  rw [congrArg (fun f => f.f 0) hi] at h
  have hz (a : Cn Y 0) : ((chainMap ℤ ℤ g).f 0).hom a =
      aug Y a • (Finsupp.single (vertex (X:=TopCat.of Y) x) 1 : Cn Y 0) := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,ha,hb,add_smul]
    | single s n =>
      rw [P202.SingularChains.chainMap_single]
      have e : (TopCat.toSSet.map g).app (Opposite.op (SimplexCategory.mk 0)) s =
          vertex (X:=TopCat.of Y) x := by
        apply (simplexEquiv (TopCat.of Y) 0).injective
        rw [P202.SingularChains.simplexEquiv_postcomp]
        simp [DiskSpec.vertex,g]
      rw [e]
      simp [aug]
  have eq := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) c
  change c = (boundary ℤ ℤ (TopCat.of Y) 0 ((P.hom 0 1).hom c) : Cn Y 0) +
    ((chainMap ℤ ℤ g).f 0).hom c at eq
  rw [hz,hc,zero_smul,add_zero] at eq
  exact ⟨_,eq.symm⟩

def reducedCycle : {n : ℕ} → Cn Y n → Prop
  | 0,c => aug Y c = 0
  | n+1,c => boundary ℤ ℤ (TopCat.of Y) n c = 0

theorem fill_carried {B : Set Y} (hb : ContractibleSpace B) {c : Cn Y p}
    (hc : SupportedIn B c) (hz : reducedCycle c) :
    ∃ w : Cn Y (p+1), SupportedIn B w ∧ boundary ℤ ℤ (TopCat.of Y) p w = c := by
  let P : Pair := ⟨TopCat.of Y,B⟩
  let i : C(B,Y) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨a,ha⟩ := (carried_iff P c).mp hc
  change Cn B p at a
  change imageChain i a = c at ha
  subst c
  suffices ∃ w, boundary ℤ ℤ (TopCat.of B) p w = a by
    obtain ⟨w,hw⟩ := this
    exact ⟨imageChain i w,carried_push P w,(image_boundary i w).symm.trans
      (congrArg (imageChain i) hw)⟩
  cases p with
  | zero => exact fill_zero a ((aug_image i a).symm.trans hz)
  | succ p =>
    apply fill_positive
    apply P202.RelativeSingularChains.inclusion_injective ℤ ℤ P p
    change imageChain i _ = imageChain i (0 : Cn B p)
    rw [image_boundary]
    exact Eq.trans hz (map_zero _).symm

structure Control (f : C(X,Y)) where
  I : Type
  fin : Finite I
  A : I → Set X
  B : I → Set Y
  closed : ∀ i, IsClosed (A i)
  opened : ∀ i, IsOpen (B i)
  maps : ∀ i, Set.MapsTo f (A i) (B i)

structure Neighborhoods (X : Type) [TopologicalSpace X] where
  U : X → Set X
  op : ∀ x, IsOpen (U x)
  mem : ∀ x, x ∈ U x

def Neighborhoods.cover (U : Neighborhoods X) : OpenCover (TopCat.of X) X :=
  ⟨U.U,U.op,fun x => ⟨x,U.mem x⟩⟩

def Neighborhoods.both (U V : Neighborhoods X) : Neighborhoods X :=
  ⟨fun x => U.U x ∩ V.U x,fun x => (U.op x).inter (V.op x),fun x => ⟨U.mem x,V.mem x⟩⟩

def fine (U : Neighborhoods X) (c : Cn X p) := IsSmall U.U c

lemma fine_both {U V : Neighborhoods X} {c : Cn X p} (hc : fine (U.both V) c) :
    fine U c ∧ fine V c := by
  constructor
  · intro σ h
    obtain ⟨x,hx⟩ := hc σ h
    exact ⟨x,fun _ h => (hx h).1⟩
  · intro σ h
    obtain ⟨x,hx⟩ := hc σ h
    exact ⟨x,fun _ h => (hx h).2⟩

variable {f : C(X,Y)}

def Control.respects (D : Control f) (c : Cn X p) (w : Cn Y q) : Prop :=
  ∀ i, SupportedIn (D.A i) c → SupportedIn (D.B i) w

def LocalBalls (f : C(X,Y)) := ∀ x : X, ∀ U : Set Y, IsOpen U → f x ∈ U →
  ∃ B : Set Y, IsOpen B ∧ f x ∈ B ∧ B ⊆ U ∧ ContractibleSpace B

theorem Control.refineCover [CompactSpace X] [T2Space X] (lc : LocalBalls f)
    (D : Control f) :
    ∃ E : Control f, (∀ i, ContractibleSpace (E.B i)) ∧
      (∀ x, ∃ i, x ∈ interior (E.A i)) ∧
      ∀ i j x, x ∈ E.A i → x ∈ D.A j → E.B i ⊆ D.B j := by
  let _ := D.fin
  have point (x : X) :
      ∃ (A : Set X) (B : Set Y), IsClosed A ∧ x ∈ interior A ∧ IsOpen B ∧
      Set.MapsTo f A B ∧ ContractibleSpace B ∧
      ∀ j z, z ∈ A → z ∈ D.A j → B ⊆ D.B j := by
    let U := ⋂ j : {j // x ∈ D.A j}, D.B j.val
    have ho : IsOpen U := isOpen_iInter_of_finite fun j => D.opened _
    obtain ⟨B,hB,hx,hsub,hcon⟩ := lc x U ho
      (Set.mem_iInter.mpr fun j => D.maps _ j.property)
    let V := ⋂ j : {j // x ∉ D.A j}, (D.A j.val)ᶜ
    have hv : IsOpen V := isOpen_iInter_of_finite fun j => (D.closed _).isOpen_compl
    obtain ⟨A,hA,hcl,ha⟩ := exists_mem_nhds_isClosed_subset
      ((hv.inter (hB.preimage f.continuous)).mem_nhds
        (show x ∈ V ∩ f ⁻¹' B from ⟨Set.mem_iInter.mpr fun j => j.property,hx⟩))
    refine ⟨A,B,hcl,mem_interior_iff_mem_nhds.mpr hA,hB,fun _ h => (ha h).2,hcon,?_⟩
    intro j z hz hj
    by_cases h : x ∈ D.A j
    · exact hsub.trans (Set.iInter_subset (fun i : {l // x ∈ D.A l} => D.B i.val) ⟨j,h⟩)
    · exact False.elim ((Set.mem_iInter.mp (ha hz).1 ⟨j,h⟩) hj)
  choose A B hcl hint hop hm hc he using point
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => interior (A x)) (fun _ => isOpen_interior)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hint x⟩)
  refine ⟨⟨s,inferInstance,fun i => A i,fun i => B i,fun i => hcl i,fun i => hop i,fun i => hm i⟩,
    fun i => hc i,?_,fun i => he i⟩
  intro x
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact ⟨⟨i,hi⟩,hx⟩

theorem Control.ambient [CompactSpace X] [T2Space Y] (D : Control f) :
    ∃ V : Neighborhoods Y, ∀ {n} (w : Cn Y n), fine V w →
      ∀ {a b : ℕ} (h : a+b=n) {τ : Cn (X × Y) n →ₗ[ℤ] ℤ},
      GraphSupported f τ → ∀ c : Cn X a, D.respects c (transfer h τ w c) := by
  let _ := D.fin
  let U (y : Y) := ⋂ j : {j // y ∈ D.B j}, D.B j.val
  let W (y : Y) := ⋂ j : {j // y ∉ D.B j}, (f '' (D.A j.val))ᶜ
  have ho (y) : IsOpen (U y) := isOpen_iInter_of_finite fun j => D.opened _
  have hw (y) : IsOpen (W y) := isOpen_iInter_of_finite fun j =>
    ((D.closed _).isCompact.image f.continuous).isClosed.isOpen_compl
  have hy (y) : y ∈ W y := by
    refine Set.mem_iInter.mpr fun j => ?_
    rintro ⟨x,hx,rfl⟩
    exact j.property (D.maps _ hx)
  refine ⟨⟨fun y => U y ∩ W y,fun y => (ho y).inter (hw y),
    fun y => ⟨Set.mem_iInter.mpr fun j => j.property,hy y⟩⟩,?_⟩
  intro n w hf a b h τ hs c i hi
  refine transfer_local h hs hi ?_
  intro σ hσ
  obtain ⟨y,hy⟩ := hf σ hσ
  by_cases e : y ∈ D.B i
  · exact Or.inl fun z hz => Set.mem_iInter.mp (show z ∈ U y from (hy hz).1) ⟨i,e⟩
  · exact Or.inr fun x hx he =>
      Set.mem_iInter.mp (show f x ∈ W y from (hy he).2) ⟨i,e⟩ ⟨x,hx,rfl⟩

abbrev bd (X : Type) [TopologicalSpace X] (p : ℕ) : Cn X (p+1) →ₗ[ℤ] Cn X p :=
  boundary ℤ ℤ (TopCat.of X) p

abbrev pushMap (f : C(X,Y)) (p : ℕ) : Cn X p →ₗ[ℤ] Cn Y p :=
  ((chainMap ℤ ℤ (TopCat.ofHom f)).f p).hom

lemma carried_sub {B : Set Y} {a b : Cn Y p} (ha : SupportedIn B a)
    (hb : SupportedIn B b) : SupportedIn B (a-b) := by
  intro y hy
  obtain ⟨σ,hσ,hx⟩ := Set.mem_iUnion₂.mp hy
  rcases Finset.mem_union.mp (Finsupp.support_sub hσ) with h|h
  · exact ha (Set.mem_iUnion₂.mpr ⟨σ,h,hx⟩)
  · exact hb (Set.mem_iUnion₂.mpr ⟨σ,h,hx⟩)

lemma carried_bd {A : Set X} {c : Cn X (p+1)} (hc : SupportedIn A c) :
    SupportedIn A (bd X p c) := by
  let P : Pair := ⟨TopCat.of X,A⟩
  obtain ⟨a,rfl⟩ := (carried_iff P c).mp hc
  exact (carried_iff P _).mpr ⟨bd A p a,(image_boundary
    (⟨Subtype.val,continuous_subtype_val⟩ : C(A,X)) a)⟩

lemma carried_pushMap {A : Set X} {B : Set Y} (hm : Set.MapsTo f A B)
    {c : Cn X p} (hc : SupportedIn A c) : SupportedIn B (pushMap f p c) := by
  intro y hy
  obtain ⟨σ,hσ,x,rfl⟩ := Set.mem_iUnion₂.mp hy
  change σ ∈ (Finsupp.mapDomain _ c).support at hσ
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hσ)
  exact hm (hc (Set.mem_iUnion₂.mpr ⟨s,hs,x,rfl⟩))

def transferMap (h : p+q=k) (τ : Cn (X × Y) k →ₗ[ℤ] ℤ) (w : Cn Y k) :
    Cn X p →ₗ[ℤ] Cn Y p :=
  (AddMonoidHom.ofMapSub (transfer h τ w) (transfer_sub h τ w)).toIntLinearMap

def delta (h : p+q=k) (f : C(X,Y)) (τ : Cn (X × Y) k →ₗ[ℤ] ℤ) (w : Cn Y k) :=
  transferMap h τ w - pushMap f p

abbrev gen (σ : Simplex (TopCat.of X) p) : Cn X p := Finsupp.single σ 1
abbrev traceSet (σ : Simplex (TopCat.of X) p) := Set.range (simplexEquiv (TopCat.of X) p σ)

lemma gen_support (σ : Simplex (TopCat.of X) p) : support (gen σ) = traceSet σ := by
  simp [support,gen,traceSet]

lemma gen_fine (V : Neighborhoods X) (σ : Simplex (TopCat.of X) p)
    (h : ∃ x, traceSet σ ⊆ V.U x) : fine V (gen σ) := by
  intro s hs
  have : s = σ := by simpa [gen] using hs
  subst s
  exact h

lemma on_generators {Z : Type} [AddCommGroup Z] [Module ℤ Z]
    (L : Cn X p →ₗ[ℤ] Z) (c : Cn X p)
    (h : ∀ σ ∈ c.support, L (gen σ) = 0) : L c = 0 := by
  have e : L c = ∑ σ ∈ c.support, c σ • L (gen σ) := by
    simp only [gen,← map_zsmul,← map_sum,Finsupp.smul_single_one]
    exact congrArg L (Finsupp.sum_single c).symm
  rw [e]
  exact Finset.sum_eq_zero fun σ hσ => by rw [h σ hσ]; exact zsmul_zero _

lemma lift_carrier (D E : Control f)
    (he : ∀ i, ContractibleSpace (E.B i))
    (cover : ∀ x, ∃ i, x ∈ interior (E.A i))
    (refineB : ∀ i j x, x ∈ E.A i → x ∈ D.A j → E.B i ⊆ D.B j)
    (A : Set X) (V : Neighborhoods X) (R : Cn X p →ₗ[ℤ] Cn Y p)
    (hr : ∀ c, E.respects c (R c))
    (hz : ∀ σ : Simplex (TopCat.of X) p, fine V (gen σ) →
      SupportedIn A (gen σ) → reducedCycle (R (gen σ))) :
    ∃ (U : Neighborhoods X) (H : Cn X p →ₗ[ℤ] Cn Y (p+1)),
      (∀ c, D.respects c (H c)) ∧
      ∀ c, fine U c → SupportedIn A c → bd Y p (H c) = R c := by
  choose j hj using cover
  let U := V.both ⟨fun x => interior (E.A (j x)),fun _ => isOpen_interior,hj⟩
  have single (σ : Simplex (TopCat.of X) p) :
      ∃ w : Cn Y (p+1), D.respects (gen σ) w ∧
        (fine U (gen σ) → SupportedIn A (gen σ) → bd Y p w = R (gen σ)) := by
    by_cases h : fine U (gen σ) ∧ SupportedIn A (gen σ)
    · obtain ⟨x,hx⟩ := (fine_both h.1).2 σ (by simp [gen])
      have hi : SupportedIn (E.A (j x)) (gen σ) := by
        unfold SupportedIn
        rw [gen_support]
        exact hx.trans interior_subset
      obtain ⟨w,hw,hb⟩ := fill_carried (he (j x)) (hr _ _ hi) (hz σ (fine_both h.1).1 h.2)
      refine ⟨w,?_,fun _ _ => hb⟩
      intro i hσ
      let t := Convexity.StdSimplex.single (0 : Fin (p+1)) (R:=ℝ)
      have ht : simplexEquiv (TopCat.of X) p σ t ∈ support (gen σ) := by
        rw [gen_support]; exact ⟨_,rfl⟩
      exact Set.Subset.trans hw (refineB _ _ _ (hi ht) (hσ ht))
    · exact ⟨0,fun i _ => by simp [SupportedIn,support],fun a b => False.elim (h ⟨a,b⟩)⟩
  choose W hW hbd using single
  let H : Cn X p →ₗ[ℤ] Cn Y (p+1) := Finsupp.linearCombination ℤ W
  have eq (σ) : H (gen σ) = W σ := by simp [H,gen]
  refine ⟨U,H,?_,?_⟩
  · intro c i hi y hy
    obtain ⟨s,hs,hys⟩ := Set.mem_iUnion₂.mp hy
    unfold H at hs
    rw [Finsupp.linearCombination_apply,Finsupp.sum] at hs
    obtain ⟨σ,hσ,hm⟩ := Finsupp.mem_support_finsetSum s hs
    have ha : SupportedIn (D.A i) (gen σ) := by
      unfold SupportedIn
      rw [gen_support]
      exact fun _ h => hi (Set.mem_iUnion₂.mpr ⟨σ,hσ,h⟩)
    exact hW σ i ha (Set.mem_iUnion₂.mpr ⟨s,Finsupp.support_smul hm,hys⟩)
  · intro c hc ha
    apply sub_eq_zero.mp
    refine on_generators ((bd Y p).comp H - R) c ?_
    intro σ hσ
    rw [LinearMap.sub_apply,LinearMap.comp_apply,eq,sub_eq_zero]
    apply hbd σ (gen_fine U σ (hc σ hσ))
    unfold SupportedIn
    rw [gen_support]
    exact fun _ h => ha (Set.mem_iUnion₂.mpr ⟨σ,hσ,h⟩)

def normalizedOn (A : Set X) (f : C(X,Y)) (τ : Cn (X × Y) k →ₗ[ℤ] ℤ) (w : Cn Y k) :=
  ∀ x ∈ A, f x ∉ boundarySupport w ∧ (-1 : ℤ)^k • τ (imageChain (vertical x) w) = 1

theorem corrected [CompactSpace X] [T2Space X] [T2Space Y]
    (lc : LocalBalls f) (A : Set X) (D : Control f) (h : p+q=k)
    {τ : Cn (X × Y) k →ₗ[ℤ] ℤ}
    (hτ : ∀ z, τ (boundary ℤ ℤ (TopCat.of (X × Y)) k z) = 0)
    (hs : GraphSupported f τ) :
    ∃ V : Neighborhoods Y, ∀ w : Cn Y k, fine V w → normalizedOn A f τ w →
      ∃ (U : Neighborhoods X) (L : Cn X p →ₗ[ℤ] Cn Y p),
        (∀ c, cycle c → L c = 0) ∧
        (∀ c, D.respects c ((delta h f τ w - L) c)) ∧
        ∀ σ : Simplex (TopCat.of X) p, fine U (gen σ) →
          SupportedIn A (gen σ) → reducedCycle ((delta h f τ w - L) (gen σ)) := by
  induction p generalizing q D with
  | zero =>
    have hk : k = q := by omega
    revert h
    subst k
    intro h
    obtain ⟨V,hV⟩ := D.ambient
    refine ⟨V,fun w hw hn => ⟨⟨fun _ => Set.univ,fun _ => isOpen_univ,
      fun _ => Set.mem_univ _⟩,0,fun _ _ => rfl,?_,?_⟩⟩
    · intro c i hc
      rw [sub_zero]
      exact carried_sub (hV w hw h hs c i hc) (carried_pushMap (D.maps i) hc)
    · intro σ _ ha
      let x := simplexEquiv (TopCat.of X) 0 σ (Convexity.StdSimplex.single 0)
      have hx : x ∈ A := ha (by rw [gen_support]; exact ⟨_,rfl⟩)
      rw [sub_zero]
      change aug Y (transfer (Nat.zero_add q) τ w (gen σ) - imageChain f (gen σ)) = 0
      rw [map_sub,aug_image,transfer_vertex,sub_eq_zero]
      exact (hn x hx).2.trans (by simp [aug,gen])
  | succ p ih =>
    obtain ⟨E,he,cover,ref⟩ := D.refineCover lc
    obtain ⟨V,hV⟩ := D.ambient
    obtain ⟨W,hW⟩ := ih E (q:=q+1) (by omega)
    refine ⟨V.both W,?_⟩
    intro w hw hn
    obtain ⟨U,L,hl,hr,hz⟩ := hW w (fine_both hw).2 hn
    obtain ⟨U',H,hh,hb⟩ := lift_carrier D E he cover ref A U _ hr hz
    refine ⟨U',H.comp (bd X p),?_,?_,?_⟩
    · intro c hc
      rw [LinearMap.comp_apply,show bd X p c = 0 from hc _,map_zero]
    · intro c i hc
      exact carried_sub (carried_sub (hV w (fine_both hw).1 h hs c i hc)
        (carried_pushMap (D.maps i) hc)) (hh _ i (carried_bd hc))
    · intro σ hu ha
      let c := gen σ
      have cy : cycle (bd X p c) := by
        intro j
        exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
          ((complex ℤ ℤ (TopCat.of X)).d_comp_d (p+1) p j)) c
      have e := hb (bd X p c) (boundary_mem_smallModule ℤ U'.cover p c hu) (carried_bd ha)
      rw [LinearMap.sub_apply,hl _ cy,sub_zero] at e
      have eq : bd Y p (delta h f τ w c) = delta (p:=p) (q:=q+1) (by omega) f τ w (bd X p c) := by
        have hk : k = p+q+1 := by omega
        clear e
        revert h
        subst k
        intro h
        intros
        unfold delta
        rw [LinearMap.sub_apply,map_sub,LinearMap.sub_apply]
        exact congrArg₂ (fun a b : Cn Y p => a - b)
          (transfer_local_boundary (q:=q) hτ hs (B:=boundarySupport w)
            (fun x hx => (hn x hx).1) ha Set.Subset.rfl)
          (image_boundary f c).symm
      change bd Y p ((delta h f τ w - H.comp (bd X p)) c) = 0
      rw [LinearMap.sub_apply,LinearMap.comp_apply,map_sub,eq,e,sub_self]


theorem comparison [CompactSpace X] [T2Space X] [T2Space Y]
    (lc : LocalBalls f) {K : Set Y} (hK : IsCompact K)
    {v : Cn Y k} {u : SupportedGroup ℤ Y K k} (hv : Represents ℤ (supportedPair Y K) v u)
    {τ : Cn (X × Y) k →ₗ[ℤ] ℤ}
    (hτ : ∀ z, τ (boundary ℤ ℤ (TopCat.of (X × Y)) k z) = 0)
    (hs : GraphSupported f τ)
    (hn : ∀ x, f x ∈ K → ∀ᶠ z in 𝓝 x,
      (-1 : ℤ)^k • τ (imageChain (vertical z) v) = 1)
    (h : p+q=k) {c : Cn X p} (hc : cycle c) :
    Same ℤ (supportedPair Y K) (transfer h τ v c) (imageChain f c) := by
  obtain ⟨A,ho,hA,hw⟩ := small_normalized hτ hs hv hn
  let D : Control f := ⟨Unit,inferInstance,fun _ => Aᶜ,fun _ => Kᶜ,
    fun _ => ho.isClosed_compl,fun _ => hK.isClosed.isOpen_compl,fun _ _ hx e => hx (hA e)⟩
  obtain ⟨E,he,cover,ref⟩ := D.refineCover lc
  obtain ⟨V,hV⟩ := corrected lc A E h hτ hs
  obtain ⟨w,hsmall,hwv,hnw⟩ := hw Y V.cover
  obtain ⟨U,L,hl,hr,hz⟩ := hV w hsmall hnw
  choose j hj using cover
  let W := U.both ⟨fun x => interior (E.A (j x)),fun _ => isOpen_interior,hj⟩
  refine compare_small h f hτ hwv W.cover ?_ hc
  intro d hd hdcy
  let M := modBd ℤ (supportedPair Y K) p
  let R := delta h f τ w - L
  have van : M (R d) = 0 := by
    refine on_generators (M.comp R) d ?_
    intro σ hσ
    have hgen := gen_fine W σ (hd σ hσ)
    obtain ⟨x,hx⟩ := (fine_both hgen).2 σ (by simp [gen])
    have hi : SupportedIn (E.A (j x)) (gen σ) := by
      unfold SupportedIn
      rw [gen_support]
      exact hx.trans interior_subset
    have hy := hr (gen σ) _ hi
    change M (R (gen σ)) = 0
    by_cases ha : SupportedIn A (gen σ)
    · obtain ⟨b,_,hb⟩ := fill_carried (he _) hy (hz σ (fine_both hgen).1 ha)
      exact (congrArg M hb.symm).trans (mod_boundary ℤ (supportedPair Y K) p b)
    · obtain ⟨z,hz',hzA⟩ := Set.not_subset.mp ha
      have sub : E.B (j x) ⊆ Kᶜ := ref _ () z (hi hz') hzA
      exact mod_support ℤ _ ((carried_iff (supportedPair Y K) _).mp (Set.Subset.trans hy sub))
  unfold R delta at van
  rw [LinearMap.sub_apply,hl d hdcy,sub_zero,LinearMap.sub_apply,map_sub,sub_eq_zero] at van
  exact van

theorem balls_of_chart {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] (I : ModelWithCorners ℝ F H)
    (charts : ∀ x : X, ∃ e : OpenPartialHomeomorph Y H, f x ∈ e.source) :
    LocalBalls f := by
  intro x U ho hu
  obtain ⟨e,hx⟩ := charts x
  let z := e (f x)
  have hz : z ∈ e.symm.source := e.map_source hx
  have hn : e.symm.source ∩ e.symm ⁻¹' U ∈ 𝓝 z := by
    apply Filter.inter_mem (e.symm.open_source.mem_nhds hz)
    apply e.symm.continuousAt hz
    exact ho.mem_nhds (by simpa [z,e.left_inv hx] using hu)
  let emb := I.isClosedEmbedding.isEmbedding
  obtain ⟨r,hr,hs⟩ := (emb.isInducing.basis_nhds
    (Metric.nhds_basis_ball (x := I z))).mem_iff.mp hn
  let V := I ⁻¹' Metric.ball (I z) r
  have hv : V ⊆ e.symm.source := fun y hy => (hs hy).1
  have hcon : ContractibleSpace (I '' V) := by
    unfold V
    rw [Set.image_preimage_eq_inter_range]
    exact ((convex_ball (I z) r).inter I.convex_range).contractibleSpace
      ⟨I z, Metric.mem_ball_self hr, Set.mem_range_self _⟩
  have hV : ContractibleSpace V := (emb.homeomorphImage V).contractibleSpace
  refine ⟨e.symm '' V,e.symm.isOpen_image_of_subset_source
    (Metric.isOpen_ball.preimage I.continuous) hv,
    ⟨z,Metric.mem_ball_self hr,e.left_inv hx⟩,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (hs hy).2
  · exact (e.symm.homeomorphOfImageSubsetSource hv rfl).symm.contractibleSpace

lemma localBalls_total {f : C(X,Total b)} (hp : IsCoveringMap (down (b:=b))) :
    LocalBalls f := by
  apply balls_of_chart M.model
  intro x
  obtain ⟨e,he,_⟩ := hp.isLocalHomeomorph (f x)
  exact ⟨e.trans (chartAt _ (e (f x))),he,mem_chart_source _ _⟩

theorem compare : SheetTransferSpec.compare := by
  intro M _ b _ X _ _ _ f _ K hK _ v hv τ hτ hs hn p q h c hc
  obtain ⟨u,hu⟩ := hv
  have hp : IsCoveringMap (down (b:=b)) :=
    P202.Topology.covering_to_library (((Covering.manifold M.model M).2.2.2 b).2.1.1)
  exact comparison (localBalls_total (f:=f) hp) hK hu hτ hs hn h hc

end IndexGeometry.TOP08.SheetTransfer
end
