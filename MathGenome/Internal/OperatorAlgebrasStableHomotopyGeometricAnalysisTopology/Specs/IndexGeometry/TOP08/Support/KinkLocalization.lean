import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CompactOrientation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerOb
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_5
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.EvenKinkDegree
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.Degree

noncomputable section
open scoped unitInterval ContDiff Topology
open Set CategoryTheory
namespace IndexGeometry.TOP08.EvenKinkDegree
open GEO12 NormalMapSpec MiddleSpec EvenNormalTransition EvenIsolatedKink
open Columns P202Specs.SpheresDisks
set_option maxHeartbeats 1600000

variable {m : ℕ} {Z : TopCat.{0}} {A : NormalSpec.Oriented Z}
  {R : Representative (2*(m+1)) A} {S : Sphere (m+1)} {c : Core S.P R.M Z R.f}
  {hk : 3 ≤ m+1} (P Q : Presentation R S c hk)

open Filter JointTopology.Kink
def zeroSet (k : ℕ) [NeZero k] : Finset (X k) :=
  {axis k (Real.sqrt rootSq), axis k (-Real.sqrt rootSq)}

theorem normalSpace_congr (R : Representative (2*(m+1)) A) (S : Sphere (m+1))
    {a b : Core S.P R.M Z R.f} {x : S.P} (h : b.u =ᶠ[𝓝 x] a.u) :
    normalSpace R S b x = normalSpace R S a x := by
  unfold normalSpace EvenNormalTransition.differential
  rw [h.mfderiv_eq,h.eq_of_nhds]
  rfl

section Patch
variable {n : ℕ} {i : Fin n} {a : Fin n → Core S.P R.M Z R.f}
  {L : Patch (m+1) S.P R.M (fun j => (a j).u) i} {s : ℝ} (D : Patch.Result a L s)

theorem unchanged (x : S.P)
    (hx : x ∉ (fun y => L.e (D.d • y)) '' {y | radiusSq y ≤ 36}) :
    normalSpace R S D.b x = normalSpace R S (a i) x := by
  apply normalSpace_congr
  by_cases h : x ∈ (fun y => L.e (D.d • y)) '' JointTopology.Kink.disk (m+1)
  · obtain ⟨y,hy,rfl⟩ := h
    exact (D.chart y hy).2.2.2.2 (lt_of_not_ge fun e => hx ⟨y,e,rfl⟩)
  exact D.outside x h

end Patch
def cartesian (k : ℕ) : E k ≃L[ℝ] X k :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)

namespace Localization
open P202Specs.RelativeSingularChains P202Specs.LocalOrientation
abbrev H (k : ℕ) := relativeHomologyFunctor.{0,0,0} ℤ ℤ (k : ℤ)
end Localization
namespace Obstruction
open P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open JointTopology IndexGeometry.TOP08.EvenKinkDegree.Localization
def total (R : Representative (2*(m+1)) A) (S : Sphere (m+1)) (c : Core S.P R.M Z R.f) :
    Set (S.P × E R.b.ambient) := {z | z.2.ofLp ∈ normalSpace R S c z.1}

def normalPair (R : Representative (2*(m+1)) A) (S : Sphere (m+1))
    (c : Core S.P R.M Z R.f) : Pair.{0} :=
  ⟨TopCat.of (total R S c),{z | z.val.2 ≠ 0}⟩

def inFrame (z : Cone m) (v : E (m+1)) : total R S c :=
  ⟨(P.charts.point z,P.N z v),by
    change (P.N z v).ofLp ∈ normalSpace R S c (P.charts.point z)
    rw [← P.image]
    exact ⟨v,rfl⟩⟩

lemma inFrame_cont {W : Type} [TopologicalSpace W] {z : W → Cone m} {v : W → E (m+1)}
    (cz : Continuous z) (cv : Continuous v) : Continuous fun w => inFrame P (z w) (v w) :=
  ((P.charts.point.continuous.comp cz).prodMk (P.cont.comp (cz.prodMk cv))).subtype_mk _

lemma inFrame_ne (z : Cone m) {v : E (m+1)} (hv : v ≠ 0) :
    inFrame P z v ∈ (normalPair R S c).subspace :=
  fun h => hv ((P.N z).injective (h.trans (map_zero _).symm))

def fiber (z : Cone m) : DiskSpec.punctured (m+1) ⟶ normalPair R S c :=
  ⟨TopCat.ofHom ⟨inFrame P z,inFrame_cont P continuous_const continuous_id⟩,
    fun _ h => inFrame_ne P z h⟩

end Obstruction
namespace Transport
open scoped Manifold InnerProductSpace
open NormalSpec
open EvenNormalTransition (differential)

section
variable (R : Representative (2*(m+1)) A) (S : Sphere (m+1)) (c : Core S.P R.M Z R.f)

def ambient (x : S.P) : Submodule ℝ (E R.b.ambient) :=
  LinearMap.range ((cartesian _).symm.toLinearMap.comp (derivative R.M R.b.emb (c.u x)))

def tangent (x : S.P) : Submodule ℝ (E R.b.ambient) :=
  LinearMap.range ((cartesian _).symm.toLinearMap.comp (EvenNormalTransition.differential R S c x))

def plane (x : S.P) := ambient R S c x ⊓ (tangent R S c x)ᗮ

def project (x : S.P) := (plane R S c x).starProjection

lemma tangent_le (x : S.P) : tangent R S c x ≤ ambient R S c x := by
  rintro _ ⟨v,rfl⟩
  exact ⟨mfderiv S.P.model R.M.model c.u x v,rfl⟩

lemma plane_iff (x : S.P) (z : E R.b.ambient) :
    z ∈ plane R S c x ↔ z.ofLp ∈ normalSpace R S c x := by
  have h (v : Tangent S.P x) :
      inner ℝ ((cartesian _).symm (EvenNormalTransition.differential R S c x v)) z =
      ∑ i, z i * EvenNormalTransition.differential R S c x v i := by
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply]
    simp_rw [mul_comm (z _) _]
    rfl
  constructor
  · rintro ⟨⟨v,rfl⟩,hz⟩
    exact ⟨⟨v,rfl⟩,fun w => (h w).symm.trans (hz _ ⟨w,rfl⟩)⟩
  · rintro ⟨⟨v,hv⟩,hz⟩
    refine ⟨⟨v,congrArg (WithLp.toLp 2) hv⟩,?_⟩
    rintro _ ⟨w,rfl⟩
    exact (h w).trans (hz w)

lemma project_mem (x : S.P) (z : E R.b.ambient) :
    (project R S c x z).ofLp ∈ normalSpace R S c x :=
  (plane_iff R S c x _).mp (Submodule.starProjection_apply_mem _ _)

lemma project_tangent (x : S.P) {v : E R.b.ambient} (hv : v ∈ tangent R S c x) :
    project R S c x v = 0 := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
  intro w hw
  rw [sub_zero]
  exact hw.2 v hv

lemma project_ker (x : S.P) {v : E R.b.ambient} (hv : v ∈ ambient R S c x) :
    project R S c x v = 0 ↔ v ∈ tangent R S c x := by
  refine ⟨fun e => ?_,project_tangent R S c x⟩
  let t := (tangent R S c x).starProjection v
  have ht : t ∈ tangent R S c x := Submodule.starProjection_apply_mem _ _
  have hw : v - t ∈ plane R S c x :=
    ⟨(ambient R S c x).sub_mem hv (tangent_le R S c x ht),
      Submodule.sub_starProjection_mem_orthogonal _⟩
  have he : project R S c x (v-t) = v-t := Submodule.starProjection_eq_self_iff.mpr hw
  rw [map_sub,e,project_tangent R S c x ht,sub_zero] at he
  exact (sub_eq_zero.mp he.symm).symm ▸ ht
end

section Coordinates
variable {n : ℕ} {i : Fin n} {u : Fin n → S.P → R.M}
  (L : Patch (m+1) S.P R.M u i)

def source (d : ℝ) (x : X (m+1)) := L.e (d • x)

def push (p : R.M) : Y (m+1) →L[ℝ] E R.b.ambient :=
  (cartesian R.b.ambient).symm.toContinuousLinearMap.comp
    (fderiv ℝ (R.b.emb ∘ L.c) (L.c.symm p))

lemma push_inverse {p : R.M} (hp : p ∈ L.c.target) (v : Tangent R.M p) :
    push L p (mfderiv R.M.model 𝓘(ℝ,Y (m+1)) L.c.symm p v) =
      (cartesian _).symm (derivative R.M R.b.emb p v) := by
  have h : (R.b.emb ∘ L.c) ∘ L.c.symm =ᶠ[𝓝 p] R.b.emb := by
    filter_upwards [L.c.open_target.mem_nhds hp] with y hy
    exact congrArg R.b.emb (L.c.right_inv hy)
  have e := mfderiv_comp_apply p
    (((R.b.regular.1 _).comp _ (L.cs _ (L.c.map_target hp))).mdifferentiableAt (by simp))
    ((L.ci p hp).mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv] at e
  rw [h.mfderiv_eq] at e
  exact congrArg (cartesian R.b.ambient).symm e.symm

lemma inverse_bijective {p : R.M} (hp : p ∈ L.c.target) :
    Function.Bijective (mfderiv R.M.model 𝓘(ℝ,Y (m+1)) L.c.symm p) := by
  have h : L.c.MDifferentiable 𝓘(ℝ,Y (m+1)) R.M.model :=
    ⟨fun z hz => ((L.cs z hz).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
     fun q hq => ((L.ci q hq).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩
  exact (h.symm.mfderiv hp).bijective

lemma push_injective {p : R.M} (hp : p ∈ L.c.target) : Function.Injective (push L p) := by
  intro v w e
  obtain ⟨v,rfl⟩ := (inverse_bijective L hp).2 v
  obtain ⟨w,rfl⟩ := (inverse_bijective L hp).2 w
  rw [push_inverse L hp,push_inverse L hp] at e
  have eq : v = w := R.b.regular.2.2 p ((cartesian _).symm.injective e)
  rw [eq]

def quotient (_P : Presentation R S c hk) (d : ℝ) (x : X (m+1)) :
    Y (m+1) →L[ℝ] E R.b.ambient :=
  (project R S c (source L d x)).comp (push L (c.u (source L d x)))

lemma quotient_mem (d : ℝ) (x : X (m+1)) (v : Y (m+1)) :
    (quotient L P d x v).ofLp ∈ normalSpace R S c (source L d x) :=
  project_mem R S c _ _

lemma push_rule (hi : Immersion S.P R.M c.u) {d : ℝ} (hd : 0 < d)
    {x : X (m+1)} (hx : d • x ∈ L.e.source)
    (hp : c.u (source L d x) ∈ L.c.target) (v : X (m+1)) :
    push L (c.u (source L d x)) (fderiv ℝ (written L.e L.c d c.u) x v) =
      (cartesian _).symm (EvenNormalTransition.differential R S c (source L d x)
        (mfderiv 𝓘(ℝ,X (m+1)) S.P.model L.e (d • x) v)) := by
  let A : X (m+1) →L[ℝ] X (m+1) := d • ContinuousLinearMap.id ℝ _
  let B : Y (m+1) →L[ℝ] Y (m+1) := d⁻¹ • ContinuousLinearMap.id ℝ _
  have e1 := (L.es _ hx).mdifferentiableAt (by simp)
  have e2 := (hi.1 (source L d x)).mdifferentiableAt (by simp)
  have e3 := (L.ci _ hp).mdifferentiableAt (by simp)
  have du : MDifferentiableAt 𝓘(ℝ,X (m+1)) S.P.model (L.e ∘ A) x :=
    e1.comp x A.mdifferentiableAt
  have dv := e2.comp x du
  have dw := e3.comp x dv
  have eq : fderiv ℝ (written L.e L.c d c.u) x v =
      mfderiv R.M.model 𝓘(ℝ,Y (m+1)) L.c.symm (c.u (source L d x))
        (mfderiv S.P.model R.M.model c.u (source L d x)
          (mfderiv 𝓘(ℝ,X (m+1)) S.P.model L.e (d • x) v)) := by
    have h := mfderiv_comp_apply x B.mdifferentiableAt dw v
    erw [mfderiv_comp_apply x e3 dv,mfderiv_comp_apply x e2 du,
      mfderiv_comp_apply x e1 A.mdifferentiableAt] at h
    erw [mfderiv_eq_fderiv,mfderiv_eq_fderiv,mfderiv_eq_fderiv,A.fderiv,B.fderiv] at h
    refine h.trans ?_
    change d⁻¹ • (mfderiv R.M.model 𝓘(ℝ,Y (m+1)) L.c.symm (c.u (source L d x))
      (mfderiv S.P.model R.M.model c.u (source L d x)
        (mfderiv 𝓘(ℝ,X (m+1)) S.P.model L.e (d • x) (d • v)))) = _
    erw [map_smul,map_smul,map_smul,inv_smul_smul₀ hd.ne']
  rw [eq,push_inverse L hp]
  rfl

theorem quotient_zero (hi : Immersion S.P R.M c.u) {d : ℝ} (hd : 0 < d)
    {x : X (m+1)} (hx : d • x ∈ L.e.source)
    (hp : c.u (source L d x) ∈ L.c.target) (v : Y (m+1)) :
    quotient L P d x v = 0 ↔ (tangentRange (written L.e L.c d c.u) x).mkQ v = 0 := by
  let y := source L d x
  have hv : push L (c.u y) v ∈ ambient R S c y := by
    obtain ⟨w,rfl⟩ := (inverse_bijective L hp).2 v
    exact ⟨w,(push_inverse L hp w).symm⟩
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  change project R S c y (push L (c.u y) v) = 0 ↔ _
  rw [project_ker R S c y hv]
  have h : L.e.MDifferentiable 𝓘(ℝ,X (m+1)) S.P.model :=
    ⟨fun z hz => ((L.es z hz).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
      fun q hq => ((L.ei q hq).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨r,rfl⟩ := (h.mfderiv hx).surjective w
    exact ⟨r,push_injective L hp ((push_rule L hi hd hx hp r).trans hw)⟩
  · rintro ⟨w,rfl⟩
    exact ⟨_,(push_rule L hi hd hx hp w).symm⟩

end Coordinates

section Extension
open P202Specs.RelativeSingularChains P202Specs.LocalOrientation Obstruction
variable {n : ℕ} {i : Fin n} {a : Fin n → Core S.P R.M Z R.f}
  {L : Patch (m+1) S.P R.M (fun j => (a j).u) i} {s : ℝ} (D : Patch.Result a L s)

abbrev insertPoint := source L D.d

def closedRegion (r : ℝ) : Set S.P := insertPoint D '' {x | radiusSq x ≤ r}
def collar : Set S.P := (closedRegion D 2601)ᶜ
lemma collar_normal {p : S.P} (hp : p ∈ collar D) :
    normalSpace R S D.b p = normalSpace R S (a i) p := by
  apply unchanged D
  rintro ⟨x,hx,rfl⟩
  exact hp ⟨x,le_trans hx (by norm_num : (36:ℝ) ≤ 2601),rfl⟩

lemma new_target {x} (hx : x ∈ JointTopology.Kink.disk (m+1)) : D.b.u (insertPoint D x) ∈ L.c.target := by
  obtain ⟨z,hz,e⟩ := (D.chart x hx).2.1
  exact e ▸ L.c.map_source (L.domain hz)

lemma new_immersion : Immersion S.P R.M D.b.u := by
  simpa only [Function.update_self] using (D.position.1 i).1


def commonPair : Pair.{0} :=
  ⟨TopCat.of {z : total R S (a i) // z.val.1 ∈ collar D}, {z | z.val.val.2 ≠ 0}⟩

def oldInclusion : commonPair D ⟶ normalPair R S (a i) :=
  ⟨TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩,fun _ h => h⟩

def newInclusion : commonPair D ⟶ normalPair R S D.b := by
  let e (z : (commonPair D).space) : total R S D.b :=
    ⟨z.val.val,by
      change z.val.val.2.ofLp ∈ normalSpace R S D.b z.val.val.1
      rw [collar_normal D z.property]
      exact z.val.property⟩
  exact ⟨TopCat.ofHom ⟨e,(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩,
    fun _ h => h⟩

open JointTopology
section LocalFrame
open JointTopology.DoubleData
variable {k : ℕ} [NeZero k]

def liftLinear : X k →ₗ[ℝ] Y k where
  toFun := liftQ
  map_add' := by
    intro x y
    ext i <;> by_cases h : i = 0 <;> simp [liftQ,axis,h]
  map_smul' := by
    intro r x
    ext i <;> by_cases h : i = 0 <;> simp [liftQ,axis,h]

abbrev Joined (k : ℕ) := (Fin k ⊕ Fin k) → ℝ

def joined (G : X k → Y k) (x : X k) : Joined k →ₗ[ℝ] Joined k where
  toFun v := let y := fderiv ℝ G x (v ∘ Sum.inl) + liftLinear (v ∘ Sum.inr)
             Sum.elim y.1 y.2
  map_add' := by
    intro a b
    have e (i : Fin k → Fin k ⊕ Fin k) : (a+b) ∘ i = a ∘ i + b ∘ i := rfl
    funext j
    cases j <;> simp only [e,map_add,Prod.fst_add,Prod.snd_add,Sum.elim_inl,Sum.elim_inr,
      Pi.add_apply] <;> ring
  map_smul' := by
    intro r a
    have e (i : Fin k → Fin k ⊕ Fin k) : (r • a) ∘ i = r • (a ∘ i) := rfl
    funext j
    cases j <;> simp [e,mul_add]

lemma joined_det (G : X k → Y k) (x : X k) : (joined G x).det = basisDet G x := by
  rw [← LinearMap.det_toMatrix',basisDet]
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply]
  have ll (j : Fin k) : (Pi.single (Sum.inl j) 1 : Joined k) ∘ Sum.inl = Pi.single j 1 := by
    ext t; simp [Pi.single_apply]
  have lr (j : Fin k) : (Pi.single (Sum.inl j) 1 : Joined k) ∘ Sum.inr = 0 := by
    ext t; simp
  have rr (j : Fin k) : (Pi.single (Sum.inr j) 1 : Joined k) ∘ Sum.inr = Pi.single j 1 := by
    ext t; simp [Pi.single_apply]
  have rl (j : Fin k) : (Pi.single (Sum.inr j) 1 : Joined k) ∘ Sum.inl = 0 := by
    ext t; simp
  cases j <;> simp only [joined,LinearMap.coe_mk,AddHom.coe_mk,ll,lr,rr,rl,map_zero,add_zero,zero_add] <;> rfl

lemma lift_nonzero {G : X k → Y k} {x : X k} (h : basisDet G x ≠ 0)
    {v : X k} (hv : v ≠ 0) : (tangentRange G x).mkQ (liftQ v) ≠ 0 := by
  intro e
  obtain ⟨w,hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp e
  change fderiv ℝ G x w = liftLinear v at hw
  have hi : Function.Injective (joined G x) := LinearMap.ker_eq_bot.mp
    (Classical.byContradiction fun hn => h ((joined_det G x).symm.trans (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn)))
  have eq : Sum.elim (-w) v = (0 : Joined k) := by
    apply hi
    rw [map_zero]
    change (let y := fderiv ℝ G x (-w) + liftLinear v
            Sum.elim y.1 y.2) = _
    simp only [map_neg,hw,neg_add_cancel]
    funext i
    cases i <;> rfl
  exact hv (funext fun j => congrFun eq (Sum.inr j))

end LocalFrame


abbrev patchMap := written L.e L.c D.d D.b.u

def chartFiber (B : Presentation R S D.b hk) (x : X (m+1))
    (hx : x ∈ JointTopology.Kink.disk (m+1)) (hb : basisDet (patchMap D) x ≠ 0) :
    DiskSpec.punctured (m+1) ⟶ normalPair R S D.b := by
  let l := (liftLinear (k := m+1)).toContinuousLinearMap
  let q : E (m+1) → E R.b.ambient := fun v => quotient L B D.d x (l (cartesian _ v))
  have cq : Continuous q := (quotient L B D.d x).continuous.comp
    (l.continuous.comp (cartesian _).continuous)
  refine ⟨TopCat.ofHom ⟨fun v => ⟨(insertPoint D x,q v),quotient_mem B L D.d x _⟩,
    (continuous_const.prodMk cq).subtype_mk _⟩,?_⟩
  intro v hv
  change quotient L B D.d x (liftQ (cartesian _ v)) ≠ 0
  rw [Ne,quotient_zero B L (new_immersion D) D.pos (D.chart _ hx).1 (new_target D hx)]
  exact lift_nonzero hb ((cartesian _).map_ne_zero_iff.mpr hv)

open IndexGeometry.TOP08.EvenKinkDegree.Localization
def Contribution (B : Presentation R S D.b hk) (b : EulerOb.diskH (m+1)) (ε signIndex : ℤ)
    (x : X (m+1)) (v : (H (m+1)).obj (normalPair R S D.b)) : Prop :=
  ∃ (hx : x ∈ Kink.disk (m+1)) (hd : basisDet (patchMap D) x ≠ 0) (d : ℤ),
    Real.sign (basisDet (patchMap D) x) * d = (signIndex : ℝ) ∧
    v = ε • (d • (H (m+1)).map (DiskSpec.intoLocal (m+1) ≫ chartFiber D B x hx hd) b)

end Extension
end Transport
open JointTopology Transport Obstruction IndexGeometry.TOP08.EvenKinkDegree.Localization

def Spec.abs_euler_invariant : Prop :=
  ∀ {m : ℕ} {Z : TopCat.{0}} {A : NormalSpec.Oriented Z}
    {R : Representative (2*(m+1)) A} {S : Sphere (m+1)} {c : Core S.P R.M Z R.f}
    {hk : 3 ≤ m+1} (P Q : Presentation R S c hk) (p q : sphere m),
    |P.euler p| = |Q.euler q|

def Spec.localize : Prop :=
  ∀ {m : ℕ} (hk : 4 ≤ m+1), Even (m+1) →
  ∀ {Z : TopCat.{0}} {A : NormalSpec.Oriented Z}
    (R : Representative (2*(m+1)) A) (S : Sphere (m+1)) (n : ℕ)
    (a : Fin n → Core S.P R.M Z R.f), Position S.P R.M (fun j => (a j).u) →
    ∀ (i : Fin n) (P : Presentation R S (a i) (Nat.le_trans (by decide : 3 ≤ 4) hk))
      (p : sphere m) (L : Patch (m+1) S.P R.M (fun j => (a j).u) i),
    ∃ (b : EulerOb.diskH (m+1)) (η : ℤ), EulerOb.Positive b ∧ (η = 1 ∨ η = -1) ∧
      ∀ s : ℤ, (s = 1 ∨ s = -1) → ∀ (D : Patch.Result a L (s : ℝ))
        (B : Presentation R S D.b (Nat.le_trans (by decide : 3 ≤ 4) hk)),
      ∃ (w : (H (m+1)).obj (commonPair D)) (x y : X (m+1))
        (v u : (H (m+1)).obj (normalPair R S D.b)),
        x ∈ zeroSet (m+1) ∧ y ∈ zeroSet (m+1) ∧ x ≠ y ∧
        Contribution D B b η s x v ∧ Contribution D B b η s y u ∧
        P.euler p • (H (m+1)).map (DiskSpec.intoLocal (m+1) ≫ fiber P (true,0,p)) b =
          (H (m+1)).map (oldInclusion D) w ∧
        B.euler p • (H (m+1)).map (DiskSpec.intoLocal (m+1) ≫ fiber B (true,0,p)) b =
          (H (m+1)).map (newInclusion D) w + (v + u)
end IndexGeometry.TOP08.EvenKinkDegree
