import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.LiftConnection
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinStructure
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Horizontal
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

noncomputable section

namespace Geo0702SpinConnection

open Set Filter
open scoped Topology
open _root_.SmoothManifolds (ModelKind differential differential_spec differential_exists
  differential_comp differential_id differential_jacobian manifoldContDiff_comp manifoldContDiff_id)
open Specs.Geo0702.Core.Principal
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.DifferentialData _root_.SmoothManifolds.LieBracketData
open Specs.Geo0702.Spin.Lifts Specs.Geo0702.Spin.LiftConnection
open Specs.Geo0702.Euler.ExteriorCalculus
open _root_.SmoothManifolds.ExteriorData (evaluate)

universe u

section Differentials

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {n m k : ℕ} {a b c : ModelKind}
  {S : SmoothManifold n a X} {T : SmoothManifold m b Y} {U : SmoothManifold k c Z}

private def transportTangent {x y : Y} (h : x = y) :
    TangentSpace T x →ₗ[ℝ] TangentSpace T y :=
  h ▸ LinearMap.id

private theorem transport_section (X : ∀ y, TangentSpace T y) {p q : Y} (e : p = q) :
    transportTangent (T := T) e (X p) = X q := by
  cases e
  rfl

private theorem transportTangent_eval {p q : Y} (e : p = q)
    (v : TangentSpace T p) (h : SmoothGerm T q) :
    (transportTangent (T := T) e v).val h = v.val (e.symm ▸ h) := by
  cases e
  rfl

private theorem germ_transport_val {p q : Y} (e : p = q)
    (h : SmoothGerm T q) (f : Y → ℝ) (hf : Germ.ofFun f = h.val) :
    Germ.ofFun f = (e.symm ▸ h : SmoothGerm T p).val := by
  cases e
  exact hf

private theorem transportLinearMap {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {p q : Y} (e : p = q) (D : W →ₗ[ℝ] TangentSpace T p) :
    Eq.mp (congrArg (fun y => W →ₗ[ℝ] TangentSpace T y) e) D =
      (transportTangent e).comp D := by
  cases e
  rfl

private theorem transportLinearEquiv {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {p q : Y} (e : p = q) (D : W ≃ₗ[ℝ] TangentSpace T p) :
    (Eq.mp (congrArg (fun y => W ≃ₗ[ℝ] TangentSpace T y) e) D).toLinearMap =
      Eq.mp (congrArg (fun y => W →ₗ[ℝ] TangentSpace T y) e) D.toLinearMap := by
  cases e
  rfl

private theorem differential_congr_germ {f g : X → Y} {x : X}
    (hfg : f =ᶠ[𝓝 x] g) {L : TangentSpace S x →ₗ[ℝ] TangentSpace T (f x)}
    (hL : IsDifferential S T f x L) :
    IsDifferential S T g x ((transportTangent hfg.eq_of_nhds).comp L) := by
  have hp := hfg.eq_of_nhds
  intro v h k' r hr hk
  have he : (Germ.ofFun (r ∘ f) : Germ (𝓝 x) ℝ) = Germ.ofFun (r ∘ g) :=
    Germ.coe_eq.mpr (hfg.mono fun _ he => congrArg r he)
  have hkf := he.trans hk
  rw [LinearMap.comp_apply, transportTangent_eval]
  exact hL v _ k' r (germ_transport_val hp h r hr) hkf

private theorem differential_commuting {f : X → Y} {g : Y → Z}
    {V : Type u} [TopologicalSpace V] {l : ℕ} {d : ModelKind}
    {R : SmoothManifold l d V} {s : X → V} {t : V → Z}
    (hf : IsSmoothMap S T f) (hg : IsSmoothMap T U g)
    (hs : IsSmoothMap S R s) (ht : IsSmoothMap R U t)
    {x : X} (e : g ∘ f =ᶠ[𝓝 x] t ∘ s) :
    (transportTangent e.eq_of_nhds).comp
        ((differential T U g hg (f x)).comp (differential S T f hf x)) =
      (differential R U t ht (s x)).comp (differential S R s hs x) := by
  have hc := differential_comp S T U f g hf hg x _ _
    (differential_spec S T f hf x) (differential_spec T U g hg (f x))
  have hd := differential_comp S R U s t hs ht x _ _
    (differential_spec S R s hs x) (differential_spec R U t ht (s x))
  have hts : IsSmoothMap S U (t ∘ s) :=
    manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ R.smoothStructure.property.1.1 _ _ hs ht
  exact (differential_exists S U (t ∘ s) hts x).unique
    (differential_congr_germ e hc) hd

private theorem transportTangent_comp {x y z : Y} (e : x = y) (h : y = z) :
    (transportTangent (T := T) h).comp (transportTangent e) =
      transportTangent (e.trans h) := by
  cases e
  cases h
  rfl

private theorem differential_transport {f : X → Y} (hf : IsSmoothMap S T f)
    {x y : X} (e : x = y) :
    (differential S T f hf y).comp (transportTangent (T := S) e) =
      (transportTangent (T := T) (congrArg f e)).comp (differential S T f hf x) := by
  cases e
  rfl

private theorem differential_normalized_square {f : X → Y} {g : Y → Z}
    {V : Type u} [TopologicalSpace V] {l : ℕ} {d : ModelKind}
    {R : SmoothManifold l d V} {s : X → V} {t : V → Z}
    (hf : IsSmoothMap S T f) (hg : IsSmoothMap T U g)
    (hs : IsSmoothMap S R s) (ht : IsSmoothMap R U t)
    {x : X} (e : g ∘ f =ᶠ[𝓝 x] t ∘ s) {z : Z}
    (e₁ : g (f x) = z) (e₂ : t (s x) = z) :
    (transportTangent e₁).comp
        ((differential T U g hg (f x)).comp (differential S T f hf x)) =
    (transportTangent e₂).comp
        ((differential R U t ht (s x)).comp (differential S R s hs x)) := by
  rw [← differential_commuting hf hg hs ht e]
  apply LinearMap.ext
  intro v
  exact (LinearMap.congr_fun (transportTangent_comp (T := U) e.eq_of_nhds e₂)
    ((differential T U g hg (f x)) ((differential S T f hf x) v))).symm

end Differentials

section Forms

variable {G H M P Q : Type u} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace M]
  [TopologicalSpace P] [TopologicalSpace Q]
  {n d r : ℕ} {a : ModelKind} {S : SmoothManifold n a M}
  {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
  {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
  {κ : G →* H} {B : SmoothPrincipalBundle S LH HH P}
  (L : SmoothMarkedLift κ B LG GG Q)

private def evalLinear {V : Type u} [AddCommGroup V] [Module ℝ V]
    {k : ℕ} (v : Fin k → V) : _root_.SmoothManifolds.ExteriorData.Fiber V k →ₗ[ℝ] ℝ where
  toFun α := evaluate V k α v
  map_add' α β := by simp [map_add]
  map_smul' r α := by simp [map_smul]

/-- Pullback on the marking, followed by the inverse change in Lie algebra. -/
def pullbackForm (J : PrincipalLieAlgebra LG ≃ₗ[ℝ] PrincipalLieAlgebra LH)
    {k : ℕ} (β : PrincipalForm B k) : PrincipalForm L.bundle k :=
  let C := (principalLieCoordinates LG).toLinearMap.comp
    (J.symm.toLinearMap.comp (principalLieCoordinates LH).symm.toLinearMap)
  fun i => ∑ j : Fin r, C (Pi.single j 1) i • pullbackValue L.mark L.smooth_mark k (β j)

private theorem pullbackForm_eval (J : PrincipalLieAlgebra LG ≃ₗ[ℝ] PrincipalLieAlgebra LH)
    {k : ℕ} (β : PrincipalForm B k) (p : Q)
    (v : Fin k → TangentSpace L.bundle.totalManifold p) :
    principalFormEval L.bundle (pullbackForm L J β) p v =
      J.symm (principalFormEval B β (L.mark p)
        (fun i => differential L.bundle.totalManifold B.totalManifold L.mark L.smooth_mark p (v i))) := by
  let A := (principalLieCoordinates LG).toLinearMap.comp
    (J.symm.toLinearMap.comp (principalLieCoordinates LH).symm.toLinearMap)
  let f := fun j => evaluate (TangentSpace B.totalManifold (L.mark p)) k ((β j).val (L.mark p))
    (fun i => differential L.bundle.totalManifold B.totalManifold L.mark L.smooth_mark p (v i))
  have hpb (j : Fin r) :
      evaluate (TangentSpace L.bundle.totalManifold p) k
        ((pullbackValue L.mark L.smooth_mark k (β j)).val p) v = f j := by
    have h := (Geo06.DeRhamComplex.pullback (canonicalCalculusValue L.bundle.totalManifold)
      (canonicalCalculusValue B.totalManifold) L.mark L.smooth_mark).forms_apply k (β j)
    change (pullbackValue L.mark L.smooth_mark k (β j)).val = _ at h
    rw [h]
    exact _root_.SmoothManifolds.FormPullbackResults.pullback_apply _ _ _ _ _ _ _ _
  apply (principalLieCoordinates LG).injective
  rw [show principalFormEval L.bundle (pullbackForm L J β) p v =
    (principalLieCoordinates LG).symm (fun i => evaluate (TangentSpace L.bundle.totalManifold p) k
      (((pullbackForm L J β) i).val p) v) from rfl, LinearEquiv.apply_symm_apply]
  change (fun i => evaluate _ k (((pullbackForm L J β) i).val p) v) = A f
  have hf : (∑ j : Fin r, f j • Pi.single j (1 : ℝ)) = f := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply, mul_ite]
  conv_rhs => rw [← hf, map_sum]; simp only [map_smul]
  funext i
  let eval := evalLinear v
  change eval (((pullbackForm L J β) i).val p) = (∑ j, f j • A (Pi.single j 1)) i
  simp only [pullbackForm, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
    Pi.smul_apply, map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  change A (Pi.single j 1) i * _ = f j * A (Pi.single j 1) i
  rw [show eval ((pullbackValue L.mark L.smooth_mark k (β j)).val p) = f j from hpb j]
  exact mul_comm _ _

theorem pullbackForm_projects (J : PrincipalLieAlgebra LG ≃ₗ[ℝ] PrincipalLieAlgebra LH)
    (hJ : J.toLinearMap = lieDifferentialValue L.smooth_hom)
    {k : ℕ} (β : PrincipalForm B k) :
    ProjectsForm L (pullbackForm L J β) β := by
  intro p v
  rw [pullbackForm_eval, ← hJ]
  exact J.apply_symm_apply _

private theorem lieDifferential_eq_comp :
    lieDifferentialValue L.smooth_hom =
      (transportTangent (T := LH) (map_one κ)).comp
        (differential LG LH κ L.smooth_hom 1) := by
  exact transportLinearMap (T := LH) (map_one κ) (differential LG LH κ L.smooth_hom 1)

open private smooth_orbit smooth_rightAction smooth_conjugation castTangent
  from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal

private theorem fundamental_natural (p : Q) (v : PrincipalLieAlgebra LG) :
    differential L.bundle.totalManifold B.totalManifold L.mark L.smooth_mark p
      (principalFundamental L.bundle p v) =
    principalFundamental B (L.mark p) (lieDifferentialValue L.smooth_hom v) := by
  let f := fun g => L.bundle.action.act p g
  let t := fun h => B.action.act (L.mark p) h
  have hsq := differential_normalized_square (smooth_orbit L.bundle p) L.smooth_mark
    L.smooth_hom (smooth_orbit B (L.mark p)) (x := 1)
    (Eventually.of_forall (L.equivariant p))
    (congrArg L.mark (L.bundle.action.act_one p))
    ((congrArg t (map_one κ)).trans (B.action.act_one (L.mark p)))
  have h₁ := LinearMap.congr_fun (differential_transport L.smooth_mark
    (L.bundle.action.act_one p)) (differential LG L.bundle.totalManifold f
      (smooth_orbit L.bundle p) 1 v)
  have h₂ := LinearMap.congr_fun (differential_transport (smooth_orbit B (L.mark p))
      (map_one κ)) (differential LG LH κ L.smooth_hom 1 v)
  have h₃ := LinearMap.congr_fun (transportTangent_comp (T := B.totalManifold)
    (congrArg t (map_one κ)) (B.action.act_one (L.mark p)))
    (differential LH B.totalManifold t (smooth_orbit B (L.mark p)) (κ 1)
      (differential LG LH κ L.smooth_hom 1 v))
  rw [lieDifferential_eq_comp L]
  change differential L.bundle.totalManifold B.totalManifold L.mark L.smooth_mark p
      (transportTangent (T := L.bundle.totalManifold) (L.bundle.action.act_one p)
        (differential LG L.bundle.totalManifold f (smooth_orbit L.bundle p) 1 v)) =
    transportTangent (T := B.totalManifold) (B.action.act_one (L.mark p))
      (differential LH B.totalManifold t (smooth_orbit B (L.mark p)) 1
        (transportTangent (T := LH) (map_one κ) (differential LG LH κ L.smooth_hom 1 v)))
  simp only [LinearMap.comp_apply] at h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  exact LinearMap.congr_fun hsq v

private theorem adjoint_natural (g : G) (v : PrincipalLieAlgebra LG) :
    lieDifferentialValue L.smooth_hom (principalAdjoint GG g v) =
      principalAdjoint HH (κ g) (lieDifferentialValue L.smooth_hom v) := by
  let f := fun x : G => g * x * g⁻¹
  let t := fun y : H => κ g * y * (κ g)⁻¹
  have ef : f 1 = 1 := by simp [f]
  have et : t 1 = 1 := by simp [t]
  have hsq := differential_normalized_square (smooth_conjugation GG g) L.smooth_hom
    L.smooth_hom (smooth_conjugation HH (κ g)) (x := 1)
    (Eventually.of_forall (fun x => by simp [map_mul]))
    ((congrArg κ ef).trans (map_one κ)) ((congrArg t (map_one κ)).trans et)
  have h₁ := LinearMap.congr_fun (differential_transport L.smooth_hom ef)
    (differential LG LG f (smooth_conjugation GG g) 1 v)
  have h₂ := LinearMap.congr_fun (differential_transport (smooth_conjugation HH (κ g))
    (map_one κ)) (differential LG LH κ L.smooth_hom 1 v)
  have h₃ := LinearMap.congr_fun (transportTangent_comp (T := LH) (congrArg κ ef) (map_one κ))
    (differential LG LH κ L.smooth_hom (f 1)
      (differential LG LG f (smooth_conjugation GG g) 1 v))
  have h₄ := LinearMap.congr_fun (transportTangent_comp (T := LH) (congrArg t (map_one κ)) et)
    (differential LH LH t (smooth_conjugation HH (κ g)) (κ 1)
      (differential LG LH κ L.smooth_hom 1 v))
  rw [lieDifferential_eq_comp L]
  change transportTangent (T := LH) (map_one κ)
    (differential LG LH κ L.smooth_hom 1
      (transportTangent (T := LG) ef (differential LG LG f (smooth_conjugation GG g) 1 v))) =
    transportTangent (T := LH) et (differential LH LH t (smooth_conjugation HH (κ g)) 1
      (transportTangent (T := LH) (map_one κ) (differential LG LH κ L.smooth_hom 1 v)))
  simp only [LinearMap.comp_apply] at h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  exact LinearMap.congr_fun hsq v

private theorem rightDifferential_natural (p : Q) (g : G)
    (v : TangentSpace L.bundle.totalManifold p) :
    transportTangent (T := B.totalManifold) (L.equivariant p g)
      (differential L.bundle.totalManifold B.totalManifold L.mark L.smooth_mark
        (L.bundle.action.act p g) (principalRightDifferential L.bundle g p v)) =
    principalRightDifferential B (κ g) (L.mark p)
      (differential L.bundle.totalManifold B.totalManifold L.mark L.smooth_mark p v) :=
  LinearMap.congr_fun
    (differential_commuting (smooth_rightAction L.bundle g) L.smooth_mark L.smooth_mark
      (smooth_rightAction B (κ g)) (Eventually.of_forall (fun q => L.equivariant q g))) v

private theorem eval_transport {k : ℕ} (β : PrincipalForm B k)
    {p q : P} (e : p = q) (v : Fin k → TangentSpace B.totalManifold p) :
    principalFormEval B β q (fun i => transportTangent (T := B.totalManifold) e (v i)) =
      principalFormEval B β p v := by
  cases e
  rfl

/-- Pull a principal connection through a marking whose Lie differential is
invertible. Reproduction and right equivariance follow from the chain rule. -/
def pullbackConnection (J : PrincipalLieAlgebra LG ≃ₗ[ℝ] PrincipalLieAlgebra LH)
    (hJ : J.toLinearMap = lieDifferentialValue L.smooth_hom)
    (A : PrincipalConnection B) : PrincipalConnection L.bundle where
  form := pullbackForm L J A.form
  reproduces p ξ := by
    rw [pullbackForm_eval, fundamental_natural, A.reproduces, ← hJ]
    exact J.symm_apply_apply ξ
  equivariant p g v := by
    apply J.injective
    rw [pullbackForm_eval, J.apply_symm_apply]
    rw [← eval_transport A.form (L.equivariant p g), rightDifferential_natural,
      A.equivariant]
    rw [pullbackForm_eval]
    have had (x : PrincipalLieAlgebra LG) :
        J (principalAdjoint GG g⁻¹ x) = principalAdjoint HH (κ g)⁻¹ (J x) := by
      change J.toLinearMap _ = principalAdjoint HH (κ g)⁻¹ (J.toLinearMap x)
      rw [hJ, adjoint_natural L, map_inv]
    rw [had, J.apply_symm_apply]

open _root_.SmoothManifolds.LieBrackets (leftInvariant_correspondence left_translation_smooth
  bracket_exists bracket_related bracket_algebra)

private theorem invariant_at (X : LeftInvariantField (cotangentValue LG).tangent) (g : G) :
    X.val.val g = transportTangent (T := LG) (mul_one g)
      (differential LG LG (fun x => g * x) (left_translation_smooth GG g) 1 (X.val.val 1)) := by
  rw [X.property g 1 _ (differential_spec LG LG _ (left_translation_smooth GG g) 1)]
  exact (transport_section (T := LG) X.val.val (mul_one g)).symm

private theorem leftInvariant_related (v : PrincipalLieAlgebra LG) (g : G) :
    differential LG LH κ L.smooth_hom g
      (((leftInvariant_correspondence LG (cotangentValue LG).tangent GG).choose v).val.val g) =
    (((leftInvariant_correspondence LH (cotangentValue LH).tangent HH).choose
      (lieDifferentialValue L.smooth_hom v)).val.val (κ g)) := by
  let E := leftInvariant_correspondence LG (cotangentValue LG).tangent GG
  let F := leftInvariant_correspondence LH (cotangentValue LH).tangent HH
  have hE := E.choose_spec.1 (E.choose v)
  have hF := F.choose_spec.1 (F.choose (lieDifferentialValue L.smooth_hom v))
  rw [Equiv.symm_apply_apply] at hE hF
  change differential LG LH κ L.smooth_hom g ((E.choose v).val.val g) =
    (F.choose (lieDifferentialValue L.smooth_hom v)).val.val (κ g)
  rw [invariant_at (GG := GG), invariant_at (GG := HH), ← hE, ← hF, lieDifferential_eq_comp L]
  let t := fun y : H => κ g * y
  have hs := differential_normalized_square (left_translation_smooth GG g) L.smooth_hom
    L.smooth_hom (left_translation_smooth HH (κ g)) (x := 1)
    (Eventually.of_forall (fun x => map_mul κ g x))
    (congrArg κ (mul_one g)) ((congrArg t (map_one κ)).trans (mul_one (κ g)))
  let f := fun x : G => g * x
  have h₁ := LinearMap.congr_fun (differential_transport L.smooth_hom (mul_one g))
    (differential LG LG f (left_translation_smooth GG g) 1 v)
  have h₂ := LinearMap.congr_fun (differential_transport (left_translation_smooth HH (κ g))
    (map_one κ)) (differential LG LH κ L.smooth_hom 1 v)
  have h₃ := LinearMap.congr_fun (transportTangent_comp (T := LH) (congrArg t (map_one κ))
    (mul_one (κ g))) (differential LH LH t (left_translation_smooth HH (κ g)) (κ 1)
      (differential LG LH κ L.smooth_hom 1 v))
  change differential LG LH κ L.smooth_hom g
    (transportTangent (T := LG) (mul_one g) (differential LG LG f (left_translation_smooth GG g) 1 v)) =
    transportTangent (T := LH) (mul_one (κ g))
      (differential LH LH t (left_translation_smooth HH (κ g)) 1
        (transportTangent (T := LH) (map_one κ) (differential LG LH κ L.smooth_hom 1 v)))
  simp only [LinearMap.comp_apply] at h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  exact LinearMap.congr_fun hs v

private theorem bracket_natural (v w : PrincipalLieAlgebra LG) :
    lieDifferentialValue L.smooth_hom (principalLieBracket GG v w) =
      principalLieBracket HH (lieDifferentialValue L.smooth_hom v) (lieDifferentialValue L.smooth_hom w) := by
  let K := (cotangentValue LG).tangent
  let J := (cotangentValue LH).tangent
  let E := (leftInvariant_correspondence LG K GG).choose
  let F := (leftInvariant_correspondence LH J HH).choose
  let b := bracket_exists LG K
  let c := bracket_exists LH J
  have h := bracket_related LG LH K J b.exists.choose c.exists.choose
    b.exists.choose_spec c.exists.choose_spec κ L.smooth_hom
    (differential LG LH κ L.smooth_hom) (differential_spec LG LH κ L.smooth_hom)
    (E v).val (E w).val (F (lieDifferentialValue L.smooth_hom v)).val
    (F (lieDifferentialValue L.smooth_hom w)).val
    (leftInvariant_related L v) (leftInvariant_related L w) 1
  nth_rw 1 [lieDifferential_eq_comp L]
  change transportTangent (T := LH) (map_one κ)
    (differential LG LH κ L.smooth_hom 1 ((b.exists.choose (E v).val (E w).val).val 1)) =
      (c.exists.choose (F (lieDifferentialValue L.smooth_hom v)).val
        (F (lieDifferentialValue L.smooth_hom w)).val).val 1
  rw [h]
  exact transport_section _ (map_one κ)

private theorem lieBracket_add_left (v w z : PrincipalLieAlgebra LG) :
    principalLieBracket GG (v + w) z = principalLieBracket GG v z + principalLieBracket GG w z := by
  let K := (cotangentValue LG).tangent
  let E := leftInvariant_correspondence LG K GG
  let b := bracket_exists LG K
  have ev (u : PrincipalLieAlgebra LG) : (E.choose u).val.val 1 = u :=
    (E.choose_spec.1 (E.choose u)).symm.trans (E.choose.symm_apply_apply u)
  obtain ⟨W, hW⟩ := (bracket_algebra LG K).1 (E.choose v).val (E.choose w).val
  have hInv : IsLeftInvariant W := by
    intro g p D hD
    rw [hW, map_add, (E.choose v).property _ _ _ hD, (E.choose w).property _ _ _ hD, hW]
  have he : E.choose (v + w) = ⟨W, hInv⟩ := by
    apply E.choose.symm.injective
    rw [Equiv.symm_apply_apply, E.choose_spec.1, hW, ev, ev]
  change (b.exists.choose (E.choose (v + w)).val (E.choose z).val).val 1 = _
  rw [he]
  exact ((bracket_algebra LG K).2.2 _ b.exists.choose_spec).2.2.1 _ _ _ W hW 1

private theorem lieBracket_smul_left (r : ℝ) (v z : PrincipalLieAlgebra LG) :
    principalLieBracket GG (r • v) z = r • principalLieBracket GG v z := by
  let K := (cotangentValue LG).tangent
  let E := leftInvariant_correspondence LG K GG
  let b := bracket_exists LG K
  let h : GlobalSmooth LG := algebraMap ℝ (GlobalSmooth LG) r
  obtain ⟨W, hW⟩ := (bracket_algebra LG K).2.1 h (E.choose v).val
  have hh (p : G) : W.val p = r • (E.choose v).val.val p := hW p
  have hInv : IsLeftInvariant W := by
    intro g p D hD
    rw [hh, map_smul, (E.choose v).property _ _ _ hD, hh]
  have he : E.choose (r • v) = ⟨W, hInv⟩ := by
    apply E.choose.symm.injective
    rw [Equiv.symm_apply_apply, E.choose_spec.1, hh, ← E.choose_spec.1, Equiv.symm_apply_apply]
  change (b.exists.choose (E.choose (r • v)).val (E.choose z).val).val 1 = _
  rw [he]
  exact ((bracket_algebra LG K).2.2 _ b.exists.choose_spec).2.2.2.2.1 r _ _ W hh 1

private theorem lieBracket_antisymm (v w : PrincipalLieAlgebra LG) :
    principalLieBracket GG v w = -principalLieBracket GG w v := by
  let K := (cotangentValue LG).tangent
  let E := leftInvariant_correspondence LG K GG
  let b := bracket_exists LG K
  exact ((bracket_algebra LG K).2.2 _ b.exists.choose_spec).1 (E.choose v).val (E.choose w).val 1

private def lieBracketLinear {G : Type u} [Group G] [TopologicalSpace G] {d : ℕ}
    {LG : SmoothManifold d .euclidean G} (GG : LieGroupStructure LG) :
    PrincipalLieAlgebra LG →ₗ[ℝ] PrincipalLieAlgebra LG →ₗ[ℝ] PrincipalLieAlgebra LG where
  toFun v :=
    { toFun := principalLieBracket GG v
      map_add' := by
        intro w z
        rw [lieBracket_antisymm (GG := GG) v (w + z), lieBracket_add_left,
          lieBracket_antisymm (GG := GG) v w, lieBracket_antisymm (GG := GG) v z]
        apply Subtype.ext
        apply LinearMap.ext
        intro t
        change -(_ + _) = -_ + (-_ : ℝ)
        ring
      map_smul' := by
        intro r w
        rw [lieBracket_antisymm (GG := GG) v (r • w), lieBracket_smul_left,
          RingHom.id_apply, lieBracket_antisymm (GG := GG) v w]
        apply Subtype.ext
        apply LinearMap.ext
        intro t
        change -(r * _) = r * (-_ : ℝ)
        ring }
  map_add' v w := LinearMap.ext fun z => lieBracket_add_left (GG := GG) v w z
  map_smul' r v := LinearMap.ext fun z => lieBracket_smul_left (GG := GG) r v z

private theorem evaluate_wedge_one {V : Type u} [AddCommGroup V] [Module ℝ V]
    (α β : _root_.SmoothManifolds.ExteriorData.Fiber V 1) (v : Fin 2 → V) :
    evaluate V 2 (_root_.SmoothManifolds.ExteriorData.wedge α β) v =
      evaluate V 1 α (fun _ => v 0) * evaluate V 1 β (fun _ => v 1) -
        evaluate V 1 α (fun _ => v 1) * evaluate V 1 β (fun _ => v 0) := by
  let a := exteriorPower.oneEquiv ℝ (Module.Dual ℝ V) α
  let b := exteriorPower.oneEquiv ℝ (Module.Dual ℝ V) β
  have ha : exteriorPower.ιMulti ℝ 1 (fun _ => a) = α :=
    (exteriorPower.oneEquiv ℝ _).injective (exteriorPower.oneEquiv_ιMulti _)
  have hb : exteriorPower.ιMulti ℝ 1 (fun _ => b) = β :=
    (exteriorPower.oneEquiv ℝ _).injective (exteriorPower.oneEquiv_ιMulti _)
  rw [← ha, ← hb]
  have hw :
      _root_.SmoothManifolds.ExteriorData.wedge
        (exteriorPower.ιMulti ℝ 1 (fun _ => a)) (exteriorPower.ιMulti ℝ 1 (fun _ => b)) =
        exteriorPower.ιMulti ℝ 2 (Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)) := by
    apply Subtype.ext
    exact ExteriorAlgebra.ιMulti_mul_ιMulti _ _
  rw [hw]
  simp only [_root_.SmoothManifolds.FormPullbackResults.evaluate_eq_pairing,
    exteriorPower.pairingDual_ιMulti_ιMulti, Matrix.det_fin_two, Matrix.det_fin_one]
  have h₀ : Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) 0 = a :=
    Fin.append_left _ _ 0
  have h₁ : Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) 1 = b :=
    Fin.append_right _ _ 0
  simp only [Matrix.of_apply, h₀, h₁, mul_comm (b (v 0))]

private theorem coordinates_eval {k : ℕ} (α : PrincipalForm B k) (p : P)
    (v : Fin k → TangentSpace B.totalManifold p) (i : Fin r) :
    principalLieCoordinates LH (principalFormEval B α p v) i = evalLinear v ((α i).val p) :=
  congrFun ((principalLieCoordinates LH).apply_symm_apply _) i

private theorem principalFormEval_add {k : ℕ} (α β : PrincipalForm B k)
    (p : P) (v : Fin k → TangentSpace B.totalManifold p) :
    principalFormEval B (fun i => α i + β i) p v =
      principalFormEval B α p v + principalFormEval B β p v := by
  apply (principalLieCoordinates LH).injective
  funext i
  rw [map_add, Pi.add_apply, coordinates_eval, coordinates_eval, coordinates_eval]
  exact (evalLinear v).map_add _ _

private theorem principalFormEval_smul {k : ℕ} (c : ℝ) (β : PrincipalForm B k)
    (p : P) (v : Fin k → TangentSpace B.totalManifold p) :
    principalFormEval B (fun i => c • β i) p v = c • principalFormEval B β p v := by
  apply (principalLieCoordinates LH).injective
  funext i
  rw [map_smul, Pi.smul_apply, coordinates_eval, coordinates_eval]
  exact (evalLinear v).map_smul c _

private theorem lieCoordinates_expand {W : Type*} [AddCommGroup W] [Module ℝ W]
    {m : ℕ} (E : W ≃ₗ[ℝ] Euclidean m) (v : W) :
    v = ∑ i : Fin m, E v i • E.symm (Pi.single i 1) := by
  apply E.injective
  ext i
  simp [Pi.single_apply, Finset.sum_apply, mul_ite]

section Curvature
attribute [local irreducible] principalLieBracket principalLieCoordinates cotangentValue canonicalCalculusValue
set_option maxHeartbeats 1000000 in
private theorem connectionBracket_eval (A : PrincipalConnection B)
    (p : P) (v : Fin 2 → TangentSpace B.totalManifold p) :
    principalFormEval B (connectionFormBracket B A) p v =
      principalLieBracket HH (principalFormEval B A.form p (fun _ => v 0))
        (principalFormEval B A.form p (fun _ => v 1)) -
      principalLieBracket HH (principalFormEval B A.form p (fun _ => v 1))
        (principalFormEval B A.form p (fun _ => v 0)) := by
  let E := principalLieCoordinates LH
  let a := principalFormEval B A.form p (fun _ => v 0)
  let b := principalFormEval B A.form p (fun _ => v 1)
  let ℓ := lieBracketLinear HH
  change _ = ℓ a b - ℓ b a
  have hsum (x y : PrincipalLieAlgebra LH) :
      ℓ x y = ∑ j : Fin r, ∑ k : Fin r, (E x j * E y k) •
          ℓ (E.symm (Pi.single j 1)) (E.symm (Pi.single k 1)) := by
    conv_lhs => rw [lieCoordinates_expand E x, lieCoordinates_expand E y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm (E x _) (E y _)]
  rw [hsum a b, hsum b a]
  apply E.injective
  funext i
  rw [show E (principalFormEval B (connectionFormBracket B A) p v) i =
    evalLinear v (((connectionFormBracket B A) i).val p) from coordinates_eval _ _ _ _]
  let ev := evalLinear v
  change ev (((connectionFormBracket B A) i).val p) = E.toLinearMap
    ((∑ j : Fin r, ∑ k : Fin r, (E a j * E b k) •
      ℓ (E.symm (Pi.single j 1)) (E.symm (Pi.single k 1))) -
     (∑ j : Fin r, ∑ k : Fin r, (E b j * E a k) •
      ℓ (E.symm (Pi.single j 1)) (E.symm (Pi.single k 1)))) i
  have hsub (x y : PrincipalLieAlgebra LH) : E.toLinearMap (x - y) =
      E.toLinearMap x - E.toLinearMap y := map_sub E.toLinearMap x y
  simp only [connectionFormBracket, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
    Pi.smul_apply, map_sum, map_smul, hsub, Pi.sub_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  change E (ℓ (E.symm (Pi.single j 1)) (E.symm (Pi.single k 1))) i *
      evaluate _ 2 (_root_.SmoothManifolds.ExteriorData.wedge
        (V := TangentSpace B.totalManifold p) (k := 1) (l := 1) ((A.form j).val p)
        ((A.form k).val p)) v = _
  rw [evaluate_wedge_one (V := TangentSpace B.totalManifold p)]
  have hA (w : TangentSpace B.totalManifold p) (j : Fin r) :
    E (principalFormEval B A.form p (fun _ => w)) j =
      evaluate _ 1 ((A.form j).val p) (fun _ => w) := by
    unfold principalFormEval
    exact congrFun (E.apply_symm_apply _) j
  simp only [a, b, hA, LinearEquiv.coe_coe]
  ring

private theorem pullbackForm_d (J : PrincipalLieAlgebra LG ≃ₗ[ℝ] PrincipalLieAlgebra LH)
    (β : PrincipalForm B 1) :
    (fun i => exteriorDerivativeValue L.bundle.totalManifold 1 (pullbackForm L J β i)) =
      pullbackForm L J (fun i => exteriorDerivativeValue B.totalManifold 1 (β i)) := by
  funext i
  simp only [pullbackForm, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact ((Geo06.DeRhamComplex.pullback (canonicalCalculusValue L.bundle.totalManifold)
    (canonicalCalculusValue B.totalManifold) L.mark L.smooth_mark).comm 1 (β j)).symm

private theorem curvature_eval (A : PrincipalConnection B)
    (p : P) (v : Fin 2 → TangentSpace B.totalManifold p) :
    principalFormEval B (principalCurvature B A) p v =
      principalFormEval B (fun i => exteriorDerivativeValue B.totalManifold 1 (A.form i)) p v +
        (1 / 2 : ℝ) •
          (principalLieBracket HH (principalFormEval B A.form p (fun _ => v 0))
            (principalFormEval B A.form p (fun _ => v 1)) -
           principalLieBracket HH (principalFormEval B A.form p (fun _ => v 1))
            (principalFormEval B A.form p (fun _ => v 0))) := by
  unfold principalCurvature
  rw [principalFormEval_add, principalFormEval_smul, connectionBracket_eval]

set_option maxHeartbeats 1600000 in
theorem pullbackConnection_curvature (J : PrincipalLieAlgebra LG ≃ₗ[ℝ] PrincipalLieAlgebra LH)
    (hJ : J.toLinearMap = lieDifferentialValue L.smooth_hom) (A : PrincipalConnection B) :
    ProjectsForm L (principalCurvature L.bundle (pullbackConnection L J hJ A))
      (principalCurvature B A) := by
  intro p v
  let W := pullbackConnection L J hJ A
  let dκ := lieDifferentialValue L.smooth_hom
  let w := fun i => differential L.bundle.totalManifold B.totalManifold L.mark L.smooth_mark p (v i)
  change dκ (principalFormEval L.bundle (principalCurvature L.bundle W) p v) =
    principalFormEval B (principalCurvature B A) (L.mark p) w
  have hform (i : Fin 2) :
      dκ (principalFormEval L.bundle W.form p (fun _ => v i)) =
        principalFormEval B A.form (L.mark p) (fun _ => w i) :=
    pullbackForm_projects L J hJ A.form p (fun _ => v i)
  have hd : dκ (principalFormEval L.bundle
      (fun i => exteriorDerivativeValue L.bundle.totalManifold 1 (W.form i)) p v) =
    principalFormEval B (fun i => exteriorDerivativeValue B.totalManifold 1 (A.form i)) (L.mark p) w := by
    change dκ (principalFormEval L.bundle
      (fun i => exteriorDerivativeValue L.bundle.totalManifold 1 (pullbackForm L J A.form i)) p v) = _
    rw [pullbackForm_d]
    exact pullbackForm_projects L J hJ _ p v
  have hbr (i j : Fin 2) :
      dκ (principalLieBracket GG (principalFormEval L.bundle W.form p (fun _ => v i))
        (principalFormEval L.bundle W.form p (fun _ => v j))) =
      principalLieBracket HH (principalFormEval B A.form (L.mark p) (fun _ => w i))
        (principalFormEval B A.form (L.mark p) (fun _ => w j)) := by
    exact (bracket_natural L _ _).trans (congrArg₂ (principalLieBracket HH) (hform i) (hform j))
  have hsub (x y : PrincipalLieAlgebra LG) : dκ (x - y) = dκ x - dκ y := map_sub dκ x y
  rw [curvature_eval W p v, curvature_eval A (L.mark p) w, dκ.map_add, dκ.map_smul,
    hsub, hd, hbr 0 1, hbr 1 0]

end Curvature
end Forms

section SpinDifferential

open Geo0702.SpinStructureData Geo0702.SpinCoverSpec
open _root_.SmoothManifolds (diffeomorph_transportAtlas subset_maximalExtension)
open private atlasCompatible from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinStructure
open private cayleyAtlas_compatible from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames

private theorem ulift_chart_mem {X : Type} [TopologicalSpace X] {d : ℕ}
    {A : SmoothManifold d .euclidean X} {B : SmoothManifold d .euclidean (ULift.{u} X)}
    (hd : IsSmoothMap B A ULift.down) (hu : IsSmoothMap A B ULift.up)
    {e : ModelChart d .euclidean X} (he : e ∈ A.smoothStructure.val) :
    (Homeomorph.ulift : ULift.{u} X ≃ₜ X).toOpenPartialHomeomorph.trans e ∈
      B.smoothStructure.val := by
  let h : X ≃ₜ ULift.{u} X := Homeomorph.ulift.symm
  have ht := diffeomorph_transportAtlas ⊤ _ _ A.smoothStructure.property
    B.smoothStructure.property h hu hd
  rw [← ht]
  exact ⟨e, he, rfl⟩

/-- In the paired covering charts the Clifford cover has identity Jacobian. -/
private theorem spinLieDifferentialEquiv {n : ℕ} {C : SpinCover n}
    (D : SmoothSpinCover.{u} C)
    (B : SmoothManifold (MatrixGroup.dim n) .euclidean (ULift.{u} (MatrixGroup.SO n)))
    (hd : IsSmoothMap B D.specialOrthogonal.manifold ULift.down)
    (hu : IsSmoothMap D.specialOrthogonal.manifold B ULift.up)
    (hκ : IsSmoothMap D.manifold B (SpinCover.hom C)) :
    ∃ J : PrincipalLieAlgebra D.manifold ≃ₗ[ℝ] PrincipalLieAlgebra B,
      J.toLinearMap = lieDifferentialValue hκ := by
  let e₀ := D.spin.chart 1
  let t₀ := D.specialOrthogonal.chart (frameCover C.rank C.identification 1)
  let e := Homeomorph.ulift.toOpenPartialHomeomorph.trans e₀
  let t := Homeomorph.ulift.toOpenPartialHomeomorph.trans t₀
  have he₀ : e₀ ∈ D.spin.manifold.smoothStructure.val := by
    rw [D.spin.maximal_eq]
    exact subset_maximalExtension
      (atlasCompatible _ _ D.spin.center D.spin.maximal_eq) (mem_range_self _)
  have ht₀ : t₀ ∈ D.specialOrthogonal.manifold.smoothStructure.val := by
    rw [D.specialOrthogonal.maximal_eq]
    exact subset_maximalExtension (cayleyAtlas_compatible D.specialOrthogonal) (mem_range_self _)
  have he : e ∈ D.manifold.smoothStructure.val := ulift_chart_mem D.down_smooth D.up_smooth he₀
  have ht : t ∈ B.smoothStructure.val := ulift_chart_mem hd hu ht₀
  have hp : (1 : ULift.{u} (Geo0702.CliffordSpec.SpinGroup n)) ∈ e.source :=
    ⟨mem_univ _, D.spin.center 1⟩
  have hq : (SpinCover.hom C) (1 : ULift.{u} (Geo0702.CliffordSpec.SpinGroup n)) ∈ t.source :=
    ⟨mem_univ _, D.spin.cover_source 1 1 (D.spin.center 1)⟩
  let K := (cotangentValue D.manifold).tangent.fiberCoordinates
  let L := (cotangentValue B).tangent.fiberCoordinates
  let E := K.equiv e he 1 hp
  let F := L.equiv t ht ((SpinCover.hom C) 1) hq
  have hj := differential_jacobian D.manifold B (SpinCover.hom C) hκ 1 _
    (differential_spec D.manifold B (SpinCover.hom C) hκ 1) e t he ht hp hq E F
    (K.isCoordinates e he 1 hp) (L.isCoordinates t ht ((SpinCover.hom C) 1) hq)
    univ id isOpen_univ (mem_univ _) contDiff_id.contDiffOn
    (by
      filter_upwards [e.open_source.mem_nhds hp] with z hz
      exact congrArg Subtype.val (D.spin.cover_coord 1 z.down hz.2))
  have hF : ∀ v, F (differential D.manifold B (SpinCover.hom C) hκ 1 v) = E v := by
    intro v
    simpa only [fderiv_id, ContinuousLinearMap.id_apply] using hj v
  let J₀ := E.trans F.symm
  have hJ₀ : J₀.toLinearMap = differential D.manifold B (SpinCover.hom C) hκ 1 := by
    apply LinearMap.ext
    intro v
    exact F.injective ((F.apply_symm_apply (E v)).trans (hF v).symm)
  refine ⟨Eq.mp (congrArg (fun y => PrincipalLieAlgebra D.manifold ≃ₗ[ℝ] TangentSpace B y)
    (map_one (SpinCover.hom C))) J₀, ?_⟩
  exact (transportLinearEquiv (T := B) (map_one (SpinCover.hom C)) J₀).trans
    (congrArg _ hJ₀)

end SpinDifferential

section Assembly

open Geo0702.SpinStructureData Geo0702.FrameData
open Specs.Geo0702.Holonomy.Horizontal
open _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData
open _root_.SmoothManifolds.FrameData (totalize)
open scoped Matrix

open private exists_frameConnection from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Horizontal
open private scalarGerm_value from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FrameConnectionForm

private theorem scalarDerivative_section_const
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {n m : ℕ} {a b : ModelKind} {S : SmoothManifold n a X} {T : SmoothManifold m b Y}
    {s : X → Y} (hs : IsSmoothMap S T s) (f : Y → ℝ) (x : X)
    (hf : _root_.SmoothManifolds.FrameData.VectorSmoothAt T.smoothStructure.val f (s x))
    (c : ℝ) (hc : ∀ y, f (s y) = c) (v : TangentSpace S x) :
    scalarDerivative T f (s x) (differential S T s hs x v) = 0 := by
  let K := algebraMap ℝ (SmoothGerm S x) c
  have hK : Germ.ofFun (f ∘ s) = K.val := by
    rw [show f ∘ s = fun _ => c from funext hc]
    rfl
  change (differential S T s hs x v).val (scalarGerm T f (s x)) = _
  rw [differential_spec S T s hs x v (scalarGerm T f (s x)) K f
    (scalarGerm_value f hf).symm hK]
  exact _root_.SmoothManifolds.derivation_kills_constants (germEvaluation S x) v c

private theorem horizontal_complement
    {G M P : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace M] [TopologicalSpace P]
    {n d : ℕ} {a : ModelKind} {S : SmoothManifold n a M}
    {LG : SmoothManifold d .euclidean G} {GG : LieGroupStructure LG}
    (B : SmoothPrincipalBundle S LG GG P) (ω : PrincipalConnection B) (p : P) :
    IsCompl (horizontalSpace B ω p)
      (LinearMap.ker (differential B.totalManifold S B.proj B.smooth_proj p)) := by
  let H := Geo0702.Holonomy.PrincipalHorizontalLift.principalHorizontalEquiv B ω p
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (top_unique ?_)⟩
  · intro v hv hz
    have hh : H ⟨v, hv⟩ = 0 := hz
    exact congrArg Subtype.val (H.injective (hh.trans (map_zero H).symm))
  · intro v _
    let w := H.symm (differential B.totalManifold S B.proj B.smooth_proj p v)
    refine Submodule.mem_sup.mpr ⟨w.val, w.property, v - w.val, ?_, ?_⟩
    swap
    · exact (add_comm w.val (v - w.val)).trans (sub_add_cancel v w.val)
    change differential B.totalManifold S B.proj B.smooth_proj p (v - w.val) = 0
    let dp := differential B.totalManifold S B.proj B.smooth_proj p
    change dp (v - w.val) = 0
    have hz : dp w.val = dp v := H.apply_symm_apply (dp v)
    rw [map_sub dp v w.val, hz]
    exact sub_self (dp v)

private theorem markedLieDifferential {n : ℕ} {a : ModelKind} {M Q : Type u}
    [TopologicalSpace M] [TopologicalSpace Q] {S : SmoothManifold n a M}
    {C : SpinCover n} {D : SmoothSpinCover.{u} C} {g : RiemannianMetric S}
    {o : BundleOrientation (tangentRealization S).space.bundle}
    (F : OrientedFrames D g o) (L : SpinStructure F Q) :
    letI := F.frames.topology
    ∃ J : PrincipalLieAlgebra D.manifold ≃ₗ[ℝ] PrincipalLieAlgebra F.manifold,
      J.toLinearMap = lieDifferentialValue L.val.smooth_hom := by
  letI := F.frames.topology
  exact spinLieDifferentialEquiv (C := C) D F.manifold F.down_smooth F.up_smooth L.val.smooth_hom

attribute [local irreducible] principalLieBracket principalLieCoordinates cotangentValue canonicalCalculusValue

set_option maxHeartbeats 3000000 in

private theorem localLiftFormula {n : ℕ} {a : ModelKind} {M Q : Type u}
    [TopologicalSpace M] [TopologicalSpace Q] {S : SmoothManifold n a M}
    {C : SpinCover n} {D : SmoothSpinCover.{u} C} {g : RiemannianMetric S}
    {o : BundleOrientation (tangentRealization S).space.bundle}
    (F : OrientedFrames D g o) (L : SpinStructure F Q)
    (nabla : Connection (tangentBundle S)) (A : FrameConnection F.frames nabla)
    (J : PrincipalLieAlgebra D.manifold ≃ₗ[ℝ] PrincipalLieAlgebra F.manifold)
    (hJ : letI := F.frames.topology; J.toLinearMap = lieDifferentialValue L.val.smooth_hom) :
    letI := F.frames.topology
    ∀ {U : Set M} {hU : IsOpen U}
      (e : LocalFrame (tangentBundle S) U hU)
      (he : ∀ x : U, ∀ i j, g.form x.val (e.basis x i) (e.basis x j) =
        if i = j then 1 else 0)
      (s : U → Q) (hs : IsSmoothMap (openManifold S U hU) L.val.bundle.totalManifold s)
      (hp : ∀ x, F.frames.bundle.proj (L.val.mark (s x)) = x.val)
      (hse : ∀ x, frameCoordinates F.frames e
        ⟨L.val.mark (s x), by
          change F.frames.bundle.proj (L.val.mark (s x)) ∈ U
          rw [hp x]
          exact x.property⟩ = 1)
      (x : U) (v : TangentSpace (openManifold S U hU) x) (i j : Fin n),
      ((A.lieMatrix (J (principalOneForm L.val.bundle (pullbackConnection L.val J hJ A.connection).form (s x)
        (differential (openManifold S U hU) L.val.bundle.totalManifold s hs x v)))) :
          Matrix (Fin n) (Fin n) ℝ) i j =
        g.form x.val (pointDerivative nabla
          (_root_.SmoothManifolds.SectionExtension.totalSection (e.section_ j)) x.val
          (differential (openManifold S U hU) S Subtype.val
            (by
              exact (Classical.choose_spec (_root_.SmoothManifolds.exists_openSubset_smoothManifold S U hU)).2.2) x v))
          (e.basis x i) := by
  letI := F.frames.topology
  let ω := pullbackConnection L.val J hJ A.connection
  let hmat := Geo0702.Holonomy.FrameConnectionForm.cayleyLiftedMatrix_smoothAt
    D.specialOrthogonal F.down_smooth
  intro U hU e he s hs hp hse x v i j
  change SmoothFiberMetric (tangentBundle S) at g
  let T := openManifold S U hU
  let f := L.val.mark ∘ s
  let hinc := (_root_.SmoothManifolds.exists_openSubset_smoothManifold S U hU).choose_spec.2.2
  have hf : IsSmoothMap T F.frames.bundle.totalManifold f :=
    manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ L.val.bundle.totalManifold.smoothStructure.property.1.1
      _ _ hs L.val.smooth_mark
  let p : ↥(F.frames.bundle.proj ⁻¹' U) :=
    ⟨f x, Eq.mpr (congrArg (fun z => z ∈ U) (hp x)) x.property⟩
  have hdiff : differential T F.frames.bundle.totalManifold f hf x =
      (differential L.val.bundle.totalManifold F.frames.bundle.totalManifold
        L.val.mark L.val.smooth_mark (s x)).comp
        (differential T L.val.bundle.totalManifold s hs x) :=
    (differential_exists T F.frames.bundle.totalManifold f hf x).unique
      (differential_spec T F.frames.bundle.totalManifold f hf x)
      (differential_comp T L.val.bundle.totalManifold F.frames.bundle.totalManifold
        s L.val.mark hs L.val.smooth_mark x _ _ (differential_spec T _ s hs x)
        (differential_spec _ _ L.val.mark L.val.smooth_mark (s x)))
  let w := differential T F.frames.bundle.totalManifold f hf x v
  let v' := differential T L.val.bundle.totalManifold s hs x v
  let α := principalOneForm L.val.bundle ω.form (s x) v'
  let w' := differential L.val.bundle.totalManifold F.frames.bundle.totalManifold
    L.val.mark L.val.smooth_mark (s x) v'
  have he₁ : α = principalFormEval L.val.bundle ω.form (s x) (fun _ => v') :=
    Geo0702.principalOneForm_apply L.val.bundle ω.form (s x) v'
  have he₂ : principalOneForm F.frames.bundle A.connection.form (f x) w' =
      principalFormEval F.frames.bundle A.connection.form (f x) (fun _ => w') :=
    Geo0702.principalOneForm_apply F.frames.bundle A.connection.form (f x) w'
  have hn : J (principalFormEval L.val.bundle ω.form (s x) (fun _ => v')) =
      principalFormEval F.frames.bundle A.connection.form (f x) (fun _ => w') :=
    (LinearMap.congr_fun hJ (principalFormEval L.val.bundle ω.form (s x) (fun _ => v'))).trans
      (pullbackForm_projects L.val J hJ A.connection.form (s x) (fun _ : Fin 1 => v'))
  have hw : w' = w := (LinearMap.congr_fun hdiff v).symm
  have hω' : J α = principalOneForm F.frames.bundle A.connection.form (f x) w :=
    (congrArg J he₁).trans (hn.trans (he₂.symm.trans (congrArg
      (principalOneForm F.frames.bundle A.connection.form (f x)) hw)))
  refine (congrArg (fun z => (A.lieMatrix z : Matrix (Fin n) (Fin n) ℝ) i j) hω').trans ?_
  have hlocal := A.local_formula e he p w
  have ha : frameCoordinates F.frames e p = 1 := hse x
  have hzero : frameCoordinateDerivative F.frames e p w = 0 := by
    ext row col
    let b := totalize (fun q => frameCoordinates F.frames e q row col)
    change scalarDerivative F.frames.bundle.totalManifold b (f x) w = 0
    apply scalarDerivative_section_const hf b x
      (Geo0702.Holonomy.FrameConnectionForm.frameCoordinates_smoothAt F.frames hmat e p row col)
      ((1 : Matrix (Fin n) (Fin n) ℝ) row col) _ v
    intro y
    have hy : f y ∈ F.frames.bundle.proj ⁻¹' U :=
      Eq.mpr (congrArg (fun z => z ∈ U) (hp y)) y.property
    unfold b
    rw [_root_.SmoothManifolds.FrameData.totalize_of_mem _ _ hy]
    exact congrFun (congrFun (hse y) row) col
  dsimp only at hlocal
  simp only [ha, hzero, Matrix.transpose_one, one_mul, mul_one, mul_zero, add_zero] at hlocal
  refine (congrArg (fun a : Matrix (Fin n) (Fin n) ℝ => a i j) hlocal).trans ?_
  have hid : IsSmoothMap T T id :=
    manifoldContDiff_id (⊤ : ℕ∞) _ T.smoothStructure.property.1
  have hbase := differential_commuting hf F.frames.bundle.smooth_proj hid hinc (x := x)
    (Eventually.of_forall hp)
  have hId := (differential_exists T T id hid x).unique
    (differential_spec T T id hid x) (differential_id T x)
  rw [hId, LinearMap.comp_id] at hbase
  have hproj := LinearMap.congr_fun hbase v
  let y : U := ⟨F.frames.bundle.proj p.val, p.property⟩
  have hy : y = x := Subtype.ext (hp x)
  have hproj' : transportTangent (T := S) (congrArg Subtype.val hy)
      (projectionDifferential F.frames p.val w) = differential T S Subtype.val hinc x v :=
    hproj
  have hpair := Geo0702.Holonomy.Horizontal.connectionMatrixPairing g nabla e he y
    (projectionDifferential F.frames p.val w) i j
  refine hpair.trans ?_
  let value (q : U) (z : TangentSpace S q.val) :=
    g.form q.val (pointDerivative nabla
      (_root_.SmoothManifolds.SectionExtension.totalSection (e.section_ j)) q.val z) (e.basis q i)
  have transportValue {q q' : U} (hq : q = q') (z : TangentSpace S q.val) :
      value q z = value q' (transportTangent (T := S) (congrArg Subtype.val hq) z) := by
    cases hq
    rfl
  exact (transportValue hy _).trans (congrArg (value x) hproj')

set_option maxHeartbeats 5000000 in
theorem leviCivitaLift : LeviCivitaLift.{u} := by
  intro n a M Q _ _ S C D g o F L nabla hLC
  letI := F.frames.topology
  obtain ⟨J, hJ⟩ := markedLieDifferential F L
  obtain ⟨K, hK⟩ := Geo0702.Holonomy.FrameConnectionForm.cayleyLiftedLieMatrix
    D.specialOrthogonal F.manifold F.down_smooth F.up_smooth
  let hmat := Geo0702.Holonomy.FrameConnectionForm.cayleyLiftedMatrix_smoothAt
    D.specialOrthogonal F.down_smooth
  obtain ⟨A, _⟩ := exists_frameConnection F.frames nabla hLC.2 hmat
    (fun _ _ => rfl) (fun _ => rfl) K hK
  let ω := pullbackConnection L.val J hJ A.connection
  have hbr (v w : PrincipalLieAlgebra D.manifold) :
      J (principalLieBracket D.group v w) = principalLieBracket F.group (J v) (J w) := by
    have evalJ (z : PrincipalLieAlgebra D.manifold) :
        J z = lieDifferentialValue L.val.smooth_hom z := LinearMap.congr_fun hJ z
    exact (evalJ _).trans ((bracket_natural L.val v w).trans
      (congrArg₂ (principalLieBracket F.group) (evalJ v).symm (evalJ w).symm))
  have hform : ProjectsForm L.val ω.form A.connection.form :=
    pullbackForm_projects L.val J hJ A.connection.form
  have hcurvature : ProjectsForm L.val (principalCurvature L.val.bundle ω)
      (principalCurvature F.frames.bundle A.connection) :=
    pullbackConnection_curvature L.val J hJ A.connection
  refine ⟨A, ω, J, hJ, hbr, hform, hcurvature, horizontal_complement _ ω, ?_, ?_⟩
  · intro p h v hv
    change principalFormEval L.val.bundle ω.form (L.val.bundle.action.act p h)
      (fun _ => principalRightDifferential L.val.bundle h p v) = 0
    change principalFormEval L.val.bundle ω.form p (fun _ => v) = 0 at hv
    exact (ω.equivariant p h v).trans ((congrArg (principalAdjoint D.group h⁻¹) hv).trans (map_zero _))
  · exact localLiftFormula F L nabla A J hJ

end Assembly

end Geo0702SpinConnection

namespace Geo0702.Spin.LiftConnection
universe u
abbrev lieDifferential := @Specs.Geo0702.Spin.LiftConnection.lieDifferentialValue
theorem leviCivitaLift : Specs.Geo0702.Spin.LiftConnection.LeviCivitaLift.{u} :=
  Geo0702SpinConnection.leviCivitaLift
end Geo0702.Spin.LiftConnection
