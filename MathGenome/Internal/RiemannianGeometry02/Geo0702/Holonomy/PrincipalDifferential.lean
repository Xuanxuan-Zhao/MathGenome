import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.PrincipalDifferential
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Principal
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Geo0702.PrincipalDifferential

open SmoothManifolds (ModelKind differential differential_spec differential_comp differential_pair differential_product differential_id differential_exists globalToGerm manifoldContDiff_id)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
open SmoothManifolds.LieBracketData SmoothManifolds.DifferentialData
open SmoothManifolds.VectorFieldData SmoothManifolds.LieBrackets
open SmoothManifolds.VectorFields (composeGlobal)
open SmoothManifolds.TangentBundleData (TotalSpace)
open Specs.Geo0702.Holonomy.PrincipalDifferential hiding SmoothAlgebraRepresentation
  representationDifferential
open scoped BigOperators

abbrev SmoothAlgebraRepresentation : smoothAlgebraRepresentationType := smoothAlgebraRepresentationValue
abbrev representationDifferential : representationDifferentialType := representationDifferentialValue

universe u
variable {n m d : ℕ} {a b : ModelKind} {M N P G A : Type u}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [TopologicalSpace G] [Group G]
  {S : SmoothManifold n a M} {T : SmoothManifold m b N} {L : SmoothManifold d .euclidean G}
  [Ring A] [Algebra ℝ A] [Module.Finite ℝ A]

private def tangentEval {p : M} (v : TangentSpace S p) : GlobalSmooth S →ₗ[ℝ] ℝ :=
  v.val.comp (globalToGerm S p).toLinearMap

private theorem tangentEval_mul {p : M} (v : TangentSpace S p) (f h : GlobalSmooth S) :
    tangentEval v (f * h) = f.val p * tangentEval v h + h.val p * tangentEval v f := by
  change v.val ((globalToGerm S p) (f * h)) = _
  rw [map_mul, v.property]
  rfl

private theorem tangentEval_const {p : M} (v : TangentSpace S p) (c : ℝ) :
    tangentEval v (algebraMap ℝ (GlobalSmooth S) c) = 0 := by
  have h := tangentEval_mul v 1 1
  simp at h
  have h1 : tangentEval v 1 = 0 := by linarith
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]

private theorem scalarCoordinate_expand (f : M → A) (hf : AlgebraSmooth S f)
    (l : A →ₗ[ℝ] ℝ) :
    scalarCoordinate f hf l =
      ∑ i, l (Module.finBasis ℝ A i) • scalarCoordinate f hf ((Module.finBasis ℝ A).coord i) := by
  apply Subtype.ext
  funext p
  let e := Module.finBasis ℝ A
  change l (f p) = globalEvaluation S p (∑ i, l (e i) • scalarCoordinate f hf (e.coord i))
  simp only [map_sum, map_smul]
  conv_lhs => rw [← e.sum_repr (f p)]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem algebraDifferential_eval (f : M → A) (hf : AlgebraSmooth S f)
    {p : M} (v : TangentSpace S p) (l : A →ₗ[ℝ] ℝ) :
    l (algebraDifferential f hf p v) = tangentEval v (scalarCoordinate f hf l) := by
  change l (∑ i, tangentEval v (scalarCoordinate f hf ((Module.finBasis ℝ A).coord i)) •
    Module.finBasis ℝ A i) = _
  rw [scalarCoordinate_expand]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem algebra_eq_of_dual {x y : A} (h : ∀ l : A →ₗ[ℝ] ℝ, l x = l y) : x = y := by
  let e := Module.finBasis ℝ A
  rw [← e.sum_repr x, ← e.sum_repr y]
  exact Finset.sum_congr rfl fun i _ => congrArg (· • e i) (h (e.coord i))

private theorem algebraDifferential_congr {f h : M → A} (he : f = h)
    (hf : AlgebraSmooth S f) (hh : AlgebraSmooth S h) (p : M) :
    algebraDifferential f hf p = algebraDifferential h hh p := by
  subst h
  rfl

omit [Module.Finite ℝ A] in
private theorem algebraSmooth_linear (f : M → A) (hf : AlgebraSmooth S f) (K : A →ₗ[ℝ] A) :
    AlgebraSmooth S (fun x => K (f x)) := fun l => hf (l.comp K)

private theorem algebraDifferential_linear (f : M → A) (hf : AlgebraSmooth S f)
    (K : A →ₗ[ℝ] A) {p : M} (v : TangentSpace S p) :
    algebraDifferential (fun x => K (f x)) (algebraSmooth_linear f hf K) p v =
      K (algebraDifferential f hf p v) := by
  apply algebra_eq_of_dual
  intro l
  rw [algebraDifferential_eval]
  exact (algebraDifferential_eval f hf v (l.comp K)).symm

omit [Module.Finite ℝ A] in
private theorem algebraSmooth_comp (f : M → N) (hf : IsSmoothMap S T f) (r : N → A)
    (hr : AlgebraSmooth T r) : AlgebraSmooth S (r ∘ f) :=
  fun l => (composeGlobal S T f hf (scalarCoordinate r hr l)).property

private theorem algebraDifferential_comp (f : M → N) (hf : IsSmoothMap S T f) (r : N → A)
    (hr : AlgebraSmooth T r) {p : M} (v : TangentSpace S p)
    (K : TangentSpace S p →ₗ[ℝ] TangentSpace T (f p)) (hK : IsDifferential S T f p K) :
    algebraDifferential (r ∘ f) (algebraSmooth_comp f hf r hr) p v =
      algebraDifferential r hr (f p) (K v) := by
  apply algebra_eq_of_dual
  intro l
  rw [algebraDifferential_eval, algebraDifferential_eval]
  exact (hK v _ _ (fun y => l (r y)) rfl rfl).symm

private theorem algebraDifferential_const (c : A) (h : AlgebraSmooth S (fun _ => c))
    {p : M} (v : TangentSpace S p) :
    algebraDifferential (fun _ => c) h p v = 0 := by
  apply algebra_eq_of_dual
  intro l
  rw [map_zero, algebraDifferential_eval]
  exact tangentEval_const v (l c)

private def bilinearCoordinate (B : A →ₗ[ℝ] A →ₗ[ℝ] A)
    (f h : M → A) (hf : AlgebraSmooth S f) (hh : AlgebraSmooth S h)
    (l : A →ₗ[ℝ] ℝ) : GlobalSmooth S :=
  let e := Module.finBasis ℝ A
  ∑ i, scalarCoordinate f hf (e.coord i) *
    scalarCoordinate h hh (l.comp (B (e i)))

private theorem bilinearCoordinate_apply (B : A →ₗ[ℝ] A →ₗ[ℝ] A)
    (f h : M → A) (hf : AlgebraSmooth S f) (hh : AlgebraSmooth S h)
    (l : A →ₗ[ℝ] ℝ) (x : M) :
    (bilinearCoordinate B f h hf hh l).val x = l (B (f x) (h x)) := by
  let e := Module.finBasis ℝ A
  change globalEvaluation S x (bilinearCoordinate B f h hf hh l) = _
  unfold bilinearCoordinate
  simp only [map_sum, map_mul]
  conv_rhs => rw [← e.sum_repr (f x)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

private theorem algebraSmooth_bilinear (B : A →ₗ[ℝ] A →ₗ[ℝ] A)
    (f h : M → A) (hf : AlgebraSmooth S f) (hh : AlgebraSmooth S h) :
    AlgebraSmooth S (fun x => B (f x) (h x)) := by
  intro l
  have he := funext (bilinearCoordinate_apply B f h hf hh l)
  rw [← he]
  exact (bilinearCoordinate B f h hf hh l).property

private theorem algebraDifferential_bilinear (B : A →ₗ[ℝ] A →ₗ[ℝ] A)
    (f h : M → A) (hf : AlgebraSmooth S f) (hh : AlgebraSmooth S h)
    {p : M} (v : TangentSpace S p) :
    algebraDifferential (fun x => B (f x) (h x)) (algebraSmooth_bilinear B f h hf hh) p v =
      B (algebraDifferential f hf p v) (h p) + B (f p) (algebraDifferential h hh p v) := by
  apply algebra_eq_of_dual
  intro l
  rw [algebraDifferential_eval]
  have he : scalarCoordinate _ (algebraSmooth_bilinear B f h hf hh) l =
      bilinearCoordinate B f h hf hh l :=
    Subtype.ext (funext (bilinearCoordinate_apply B f h hf hh l)).symm
  rw [he]
  let e := Module.finBasis ℝ A
  simp only [bilinearCoordinate, map_sum, tangentEval_mul, map_add, scalarCoordinate,
    LinearMap.comp_apply]
  have hs := congrArg (fun z => B z (algebraDifferential h hh p v)) (e.sum_repr (f p)).symm
  rw [hs]
  have hd : algebraDifferential f hf p v =
      ∑ i, tangentEval v (scalarCoordinate f hf (e.coord i)) • e i := rfl
  rw [hd]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hEval := algebraDifferential_eval h hh v (l.comp (B (e i)))
  change e.repr (f p) i * tangentEval v (scalarCoordinate h hh (l.comp (B (e i)))) +
      l (B (e i) (h p)) * tangentEval v (scalarCoordinate f hf (e.coord i)) = _
  rw [← hEval, LinearMap.comp_apply, add_comm, mul_comm (l (B (e i) (h p)))]


private abbrev repFun (ρ : SmoothAlgebraRepresentation L A) (g : G) : A := ρ.hom g

private theorem repFun_mul (ρ : SmoothAlgebraRepresentation L A) (g h : G) :
    repFun ρ (g * h) = repFun ρ g * repFun ρ h := by
  simp only [repFun, map_mul, Units.val_mul]

private theorem repFun_one (ρ : SmoothAlgebraRepresentation L A) :
    repFun ρ 1 = 1 := by simp [repFun]

open private smooth_conjugation castTangent smooth_orbit smooth_rightAction from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal

private theorem algebraDifferential_cast {f : M → A} (hf : AlgebraSmooth S f)
    {x y : M} (h : x = y) (v : TangentSpace S x) :
    algebraDifferential f hf y (castTangent (T := S) h v) =
      algebraDifferential f hf x v := by
  cases h
  rfl

theorem representationDifferential_adjoint : adjointIntertwining (L := L) (A := A) := by
  intro H ρ g v
  let f := fun q : G => g * q * g⁻¹
  let hf := smooth_conjugation H g
  let K := ((LinearMap.mul ℝ A).flip (repFun ρ g⁻¹)).comp (LinearMap.mul ℝ A (repFun ρ g))
  have eq : repFun ρ ∘ f = fun q => K (repFun ρ q) := by
    funext q
    change repFun ρ (g * q * g⁻¹) = repFun ρ g * repFun ρ q * repFun ρ g⁻¹
    rw [repFun_mul, repFun_mul]
  change algebraDifferential (repFun ρ) ρ.smooth 1
    (castTangent (T := L) (show f 1 = 1 by change g * (1 : G) * g⁻¹ = 1; simp) (differential L L f hf 1 v)) = _
  rw [algebraDifferential_cast]
  rw [← algebraDifferential_comp f hf (repFun ρ) ρ.smooth v _ (differential_spec L L f hf 1)]
  rw [algebraDifferential_congr eq _ (algebraSmooth_linear (repFun ρ) ρ.smooth K)]
  exact algebraDifferential_linear (repFun ρ) ρ.smooth K v

private theorem leftTranslatedDifferential (H : LieGroupStructure L)
    (ρ : SmoothAlgebraRepresentation L A) (g : G) (v : PrincipalLieAlgebra L)
    (K : TangentSpace L 1 →ₗ[ℝ] TangentSpace L (g * 1))
    (hK : IsDifferential L L (fun q => g * q) 1 K) :
    algebraDifferential (repFun ρ) ρ.smooth (g * 1) (K v) =
      repFun ρ g * representationDifferential ρ v := by
  let f := fun q : G => g * q
  let hf := left_translation_smooth H g
  let B := LinearMap.mul ℝ A (repFun ρ g)
  have he : repFun ρ ∘ f = fun q => B (repFun ρ q) := funext (repFun_mul ρ g)
  rw [← algebraDifferential_comp f hf (repFun ρ) ρ.smooth v K hK]
  rw [algebraDifferential_congr he _ (algebraSmooth_linear (repFun ρ) ρ.smooth B)]
  exact algebraDifferential_linear (repFun ρ) ρ.smooth B v

private theorem representationDifferential_leftInvariant (H : LieGroupStructure L)
    (ρ : SmoothAlgebraRepresentation L A) (v : PrincipalLieAlgebra L) (g : G) :
    let T := (Specs.Geo0702.Euler.ExteriorCalculus.cotangentValue L).tangent
    let e := (leftInvariant_correspondence L T H).choose
    algebraDifferential (repFun ρ) ρ.smooth g ((e v).val.val g) =
      repFun ρ g * representationDifferential ρ v := by
  dsimp only
  let T := (Specs.Geo0702.Euler.ExteriorCalculus.cotangentValue L).tangent
  let X := (leftInvariant_correspondence L T H).choose v
  let K := differential L L (fun q => g * q) (left_translation_smooth H g) 1
  have hK := differential_spec L L (fun q => g * q) (left_translation_smooth H g) 1
  have he := (leftInvariant_correspondence L T H).choose_spec.2 v g K hK
  have hv := congrArg (fun s : TotalSpace L => algebraDifferential (repFun ρ) ρ.smooth s.1 s.2) he
  exact hv.trans (leftTranslatedDifferential H ρ g v K hK)

theorem representationDifferential_bracket : bracketIntertwining (L := L) (A := A) := by
  intro H ρ v w
  let T := (Specs.Geo0702.Euler.ExteriorCalculus.cotangentValue L).tangent
  let e := (leftInvariant_correspondence L T H).choose
  let X := fun z => (e z).val
  let b := (bracket_exists L T).exists.choose
  have hb := (bracket_exists L T).exists.choose_spec
  let D := (SmoothManifolds.VectorFields.correspondence L T).choose
  have hD := (SmoothManifolds.VectorFields.correspondence L T).choose_spec
  have he (z : PrincipalLieAlgebra L) : (X z).val 1 = z := by
    rw [← (leftInvariant_correspondence L T H).choose_spec.1 (e z)]
    exact e.symm_apply_apply z
  have hOp (z : PrincipalLieAlgebra L) (l : A →ₗ[ℝ] ℝ) :
      D (X z) (scalarCoordinate (repFun ρ) ρ.smooth l) =
      scalarCoordinate (repFun ρ) ρ.smooth
        (l.comp ((LinearMap.mul ℝ A).flip (representationDifferential ρ z))) := by
    apply Subtype.ext
    funext g
    have h := represents_eval (hD (X z)) g (scalarCoordinate (repFun ρ) ρ.smooth l)
    rw [← h]
    change tangentEval ((X z).val g) (scalarCoordinate (repFun ρ) ρ.smooth l) = _
    rw [← algebraDifferential_eval, representationDifferential_leftInvariant H ρ z g]
    rfl
  apply algebra_eq_of_dual
  intro l
  change l (algebraDifferential (repFun ρ) ρ.smooth 1 ((b (X v) (X w)).val 1)) = _
  rw [algebraDifferential_eval]
  have hz := represents_eval (hb (X v) (X w) (D (X v)) (D (X w)) (hD _) (hD _))
    1 (scalarCoordinate (repFun ρ) ρ.smooth l)
  change tangentEval ((b (X v) (X w)).val 1) (scalarCoordinate (repFun ρ) ρ.smooth l) = _ at hz
  rw [hz]
  change (D (X v) (D (X w) (scalarCoordinate (repFun ρ) ρ.smooth l))).val 1 -
    (D (X w) (D (X v) (scalarCoordinate (repFun ρ) ρ.smooth l))).val 1 = _
  rw [hOp w, hOp v, hOp v, hOp w]
  change l ((repFun ρ 1 * representationDifferential ρ v) * representationDifferential ρ w) -
    l ((repFun ρ 1 * representationDifferential ρ w) * representationDifferential ρ v) = _
  rw [repFun_one, one_mul, one_mul, map_sub]

theorem representationDifferential_skewAdjoint [StarRing A] [StarModule ℝ A] :
    Specs.Geo0702.Holonomy.PrincipalDifferential.skewAdjoint (L := L) (A := A) := by
  intro ρ hρ v
  let r := repFun ρ
  let K : A →ₗ[ℝ] A :=
    { toFun := star
      map_add' := star_add
      map_smul' := by intro c x; rw [star_smul, star_trivial]; rfl }
  let rstar := fun g => K (r g)
  have hstar := algebraSmooth_linear r ρ.smooth K
  let B := LinearMap.mul ℝ A
  have hc : (fun g => B (rstar g) (r g)) = fun _ => 1 := funext hρ
  have hp := algebraDifferential_bilinear B rstar r hstar ρ.smooth v
  have hconst : AlgebraSmooth L (fun _ : G => (1 : A)) :=
    fun l => (algebraMap ℝ (GlobalSmooth L) (l 1)).property
  rw [algebraDifferential_congr hc _ hconst] at hp
  rw [algebraDifferential_const (1 : A) hconst v,
    algebraDifferential_linear r ρ.smooth K v] at hp
  change 0 = star (representationDifferential ρ v) * repFun ρ 1 +
    star (repFun ρ 1) * representationDifferential ρ v at hp
  rw [repFun_one, star_one, one_mul, mul_one] at hp
  exact eq_neg_of_add_eq_zero_left hp.symm


private theorem intrinsicChain {k : ℕ} {c : ModelKind} {Q : Type u} [TopologicalSpace Q]
    {U : SmoothManifold k c Q} (f : M → N) (g : N → Q) (hf : IsSmoothMap S T f)
    (hg : IsSmoothMap T U g) (hgf : IsSmoothMap S U (g ∘ f)) (x : M) (v : TangentSpace S x) :
    differential S U (g ∘ f) hgf x v =
      differential T U g hg (f x) (differential S T f hf x v) := by
  have hs := differential_comp S T U f g hf hg x _ _
    (differential_spec S T f hf x) (differential_spec T U g hg (f x))
  have he := (differential_exists S U (g ∘ f) hgf x).unique hs
    (differential_spec S U (g ∘ f) hgf x)
  exact (LinearMap.congr_fun he v).symm

private theorem intrinsicConst (y : N) (x : M) (v : TangentSpace S x) :
    differential S T (fun _ => y) (constant_smooth S y) x v = 0 := by
  apply tangent_ext_global
  intro f
  have h := differential_spec S T (fun _ => y) (constant_smooth S y) x v
    (globalToGerm T y f) (globalToGerm S x (algebraMap ℝ (GlobalSmooth S) (f.val y)))
    f.val rfl rfl
  rw [h]
  exact tangentEval_const v (f.val y)

private theorem intrinsicId (x : M) (v : TangentSpace S x)
    (h : IsSmoothMap S S id) : differential S S id h x v = v := by
  exact LinearMap.congr_fun ((differential_exists S S id h x).unique
    (differential_spec S S id h x) (differential_id S x)) v

private theorem intrinsicCongr {f g : M → N} (he : f = g)
    (hf : IsSmoothMap S T f) (hg : IsSmoothMap S T g) (x : M) (v : TangentSpace S x) :
    (⟨f x, differential S T f hf x v⟩ : TotalSpace T) =
      ⟨g x, differential S T g hg x v⟩ := by subst g; rfl

private theorem tangentSigma_cast {x y : M} (h : x = y) (v : TangentSpace S x) :
    (⟨x, v⟩ : TotalSpace S) = ⟨y, castTangent (T := S) h v⟩ := by cases h; rfl

private theorem actionDifferential_split {H : LieGroupStructure L}
    (D : SmoothPrincipalBundle S L H P) (σ : N → P) (hσ : IsSmoothMap T D.totalManifold σ)
    (g : N → G) (hg : IsSmoothMap T L g) (x : N) (v : TangentSpace T x) :
    differential T D.totalManifold (fun y => D.action.act (σ y) (g y))
      (smoothChangeOfSection D σ hσ g hg) x v =
      principalRightDifferential D (g x) (σ x) (differential T D.totalManifold σ hσ x v) +
      differential L D.totalManifold (fun y => D.action.act (σ x) y) (smooth_orbit D (σ x))
        (g x) (differential T L g hg x v) := by
  let U := D.totalManifold
  let Z := D.actionProduct
  let F := fun z : P × G => D.action.act z.1 z.2
  let p := σ x
  let q := g x
  let u := differential T U σ hσ x v
  let w := differential T L g hg x v
  have hiU : IsSmoothMap U U id := manifoldContDiff_id _ _ U.smoothStructure.property.1
  have hiL : IsSmoothMap L L id := manifoldContDiff_id _ _ L.smoothStructure.property.1
  have hp := differential_pair U L T Z.coordinates Z.manifold Z.atlas_eq σ g hσ hg
  have hr := differential_pair U L U Z.coordinates Z.manifold Z.atlas_eq id (fun _ => q)
    hiU (constant_smooth U q)
  have hs := differential_pair U L L Z.coordinates Z.manifold Z.atlas_eq (fun _ => p) id
    (constant_smooth L p) hiL
  obtain ⟨E, hE₁, hE₂⟩ := (differential_product U L Z.coordinates Z.manifold Z.atlas_eq).2.2 (p, q)
  let K := differential T Z.manifold (fun y => (σ y, g y)) hp.1 x
  let R := differential U Z.manifold (fun y => (y, q)) hr.1 p
  let J := differential L Z.manifold (fun y => (p, y)) hs.1 q
  have hK := LinearMap.congr_fun (hp.2 x _ _ K E (differential_spec T U σ hσ x)
    (differential_spec T L g hg x) (differential_spec T Z.manifold _ hp.1 x) hE₁ hE₂) v
  have hR := LinearMap.congr_fun (hr.2 p _ _ R E (differential_spec U U id hiU p)
    (differential_spec U L (fun _ => q) (constant_smooth U q) p) (differential_spec U Z.manifold _ hr.1 p) hE₁ hE₂) u
  have hJ := LinearMap.congr_fun (hs.2 q _ _ J E (differential_spec L U (fun _ => p) (constant_smooth L p) q)
    (differential_spec L L id hiL q) (differential_spec L Z.manifold _ hs.1 q) hE₁ hE₂) w
  change E (K v) = (u, w) at hK
  change E (R u) = (differential U U id hiU p u,
    differential U L _ (constant_smooth U q) p u) at hR
  change E (J w) = (differential L U _ (constant_smooth L p) q w,
    differential L L id hiL q w) at hJ
  rw [intrinsicId, intrinsicConst] at hR
  rw [intrinsicId, intrinsicConst] at hJ
  have hsum : K v = R u + J w := E.injective (by rw [map_add, hK, hR, hJ]; simp)
  let JF := differential Z.manifold U F D.smooth_action (p, q)
  have hfirst := intrinsicChain (fun y => (σ y, g y)) F hp.1 D.smooth_action
    (smoothChangeOfSection D σ hσ g hg) x v
  have hright := intrinsicChain (fun y : P => (y, q)) F hr.1 D.smooth_action
    (smooth_rightAction D q) p u
  have horbit := intrinsicChain (fun y : G => (p, y)) F hs.1 D.smooth_action
    (smooth_orbit D p) q w
  calc
    _ = JF (K v) := hfirst
    _ = JF (R u) + JF (J w) := by rw [hsum, map_add]
    _ = _ := congrArg₂ (fun s t : TangentSpace U (F (p, q)) => s + t) hright.symm horbit.symm

private theorem representationDifferential_leftOrbit {H : LieGroupStructure L}
    (D : SmoothPrincipalBundle S L H P) (ω : PrincipalConnection D)
    (ρ : SmoothAlgebraRepresentation L A) (p : P) (q : G) (w : TangentSpace L q) :
    representationDifferential ρ (principalOneForm D ω.form (D.action.act p q)
      (differential L D.totalManifold (fun g => D.action.act p g) (smooth_orbit D p) q w)) =
      repFun ρ q⁻¹ * algebraDifferential (repFun ρ) ρ.smooth q w := by
  let U := D.totalManifold
  let F := fun g => D.action.act p g
  let p' := D.action.act p q
  let F' := fun g => D.action.act p' g
  let f := fun g : G => q * g
  let hf := left_translation_smooth H q
  let e : Diffeomorph L.smoothStructure.val L.smoothStructure.val :=
    { toEquiv := Equiv.mulLeft q
      contDiff_toFun := hf
      contDiff_invFun := left_translation_smooth H q⁻¹ }
  obtain ⟨E, hE⟩ := SmoothManifolds.differential_diffeomorph L L e (1 : G)
  let w' := castTangent (T := L) (mul_one q).symm w
  let z := E.symm w'
  have hz : differential L L f hf 1 z = w' := by
    have he := (differential_exists L L f hf 1).unique
      (differential_spec L L f hf 1) hE
    rw [LinearMap.congr_fun he z]
    exact E.apply_symm_apply w'
  have hcomp : F ∘ f = F' := funext (fun g => (D.action.act_mul p q g).symm)
  have hFf : IsSmoothMap L U (F ∘ f) :=
    SmoothManifolds.manifoldContDiff_comp _ _ _ _ L.smoothStructure.property.1.1
      f F hf (smooth_orbit D p)
  have hc := intrinsicCongr hcomp hFf (smooth_orbit D p') (1 : G) z
  have hLeft : differential L U (F ∘ f) hFf 1 z =
      differential L U F (smooth_orbit D p) (q * 1) w' :=
    (intrinsicChain f F hf (smooth_orbit D p) hFf 1 z).trans
      (congrArg (differential L U F (smooth_orbit D p) (q * 1)) hz)
  have hc' := (congrArg (fun t => (⟨(F ∘ f) 1, t⟩ : TotalSpace U)) hLeft).symm.trans hc
  have hs := tangentSigma_cast (S := L) (mul_one q).symm w
  have hs' := congrArg (fun s : TotalSpace L =>
    (⟨F s.1, differential L U F (smooth_orbit D p) s.1 s.2⟩ : TotalSpace U)) hs
  have ht := tangentSigma_cast (S := U) (D.action.act_one p') (differential L U F' (smooth_orbit D p') 1 z)
  have hv := eq_of_heq (Sigma.mk.inj ((hs'.trans hc').trans ht)).2
  change differential L U F (smooth_orbit D p) q w = principalFundamental D p' z at hv
  change representationDifferential ρ (principalOneForm D ω.form p'
    (differential L U F (smooth_orbit D p) q w)) = _
  rw [hv, principalOneForm_apply]
  refine (congrArg (representationDifferential ρ) (ω.reproduces p' z)).trans ?_
  have hw := congrArg (fun s : TotalSpace L => algebraDifferential (repFun ρ) ρ.smooth s.1 s.2) hs
  change algebraDifferential (repFun ρ) ρ.smooth q w =
    algebraDifferential (repFun ρ) ρ.smooth (q * 1) w' at hw
  have hRep := leftTranslatedDifferential H ρ q z _ (differential_spec L L f hf 1)
  change algebraDifferential (repFun ρ) ρ.smooth (q * 1) (differential L L f hf 1 z) =
    repFun ρ q * representationDifferential ρ z at hRep
  rw [hw, ← hz, hRep, ← mul_assoc, ← repFun_mul, inv_mul_cancel, repFun_one, one_mul]

theorem associatedConnection_gauge : gaugeTransformation (S := S) (T := T) (L := L) (P := P)
    (A := A) := by
  intro H D ω ρ σ hσ g hg x v
  dsimp only
  rw [actionDifferential_split D σ hσ g hg x v, map_add, map_add]
  rw [representationDifferential_leftOrbit D ω ρ (σ x) (g x)]
  have hEq := ω.equivariant (σ x) (g x) (differential T D.totalManifold σ hσ x v)
  change principalOneForm D ω.form (D.action.act (σ x) (g x))
    (principalRightDifferential D (g x) (σ x) (differential T D.totalManifold σ hσ x v)) =
      principalAdjoint H (g x)⁻¹
        (principalOneForm D ω.form (σ x) (differential T D.totalManifold σ hσ x v)) at hEq
  rw [hEq, representationDifferential_adjoint H ρ]
  rw [inv_inv]
  have hChain := algebraDifferential_comp g hg (repFun ρ) ρ.smooth v _
    (differential_spec T L g hg x)
  change algebraDifferential (fun y => (ρ.hom (g y) : A)) (smoothRepresentationComp ρ g hg) x v =
    algebraDifferential (repFun ρ) ρ.smooth (g x) (differential T L g hg x v) at hChain
  rw [hChain]

end Geo0702.PrincipalDifferential
