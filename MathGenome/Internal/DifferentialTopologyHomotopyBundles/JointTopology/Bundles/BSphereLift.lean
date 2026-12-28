import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSphereLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CupCap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalHomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
open CategoryTheory P202Specs.RelativeSingularChains
open Top03Specs.LocalSingular (vertex simplexArrow postcompose)
open scoped TensorProduct
namespace JointTopology.SphereLift
section ContractSection
open BOrientationSpec BundleOrientationSpec ThomSpec LocalSystems SphereGysinSpec
universe u v w t
set_option synthInstance.maxHeartbeats 150000
variable {R : Type u} [CommRing R]

structure Coeff {X : TopCat.{w}} (L : System.{u,v} R X) (N : System.{u,t} R X) where
  app : ∀ x, L.obj x ≃ₗ[R] N.obj x
  comm : ∀ {x y} (p : x ⟶ y) z, N.map p (app x z) = app y (L.map p z)

namespace Coeff
variable {P : Pair.{w}} {L : System.{u,v} R P.space} {N : System.{u,t} R P.space}
  (e : Coeff (X := P.space) L N)
def rel (k : ℕ) : RelativeCochain P L k ≃ₗ[R] RelativeCochain P N k :=
  let f : Cochain L k ≃ₗ[R] Cochain N k :=
    LinearEquiv.piCongrRight fun s => e.app ⟨vertex s 0⟩
  f.ofSubmodules _ _ (by
    ext x
    rw [Submodule.mem_map_equiv]
    constructor
    · intro h s hs
      exact (e.app _).symm.injective ((h s hs).trans (map_zero _).symm)
    · intro h s hs
      change (e.app _).symm (x s) = 0
      rw [h s hs,map_zero])

lemma rel_d (k : ℕ) (a : RelativeCochain P L k) :
    relativeCoboundary P N k (e.rel k a) = e.rel (k+1) (relativeCoboundary P L k a) := by
  apply Subtype.ext
  funext s
  change coboundary N k (e.rel k a).val s = e.app ⟨vertex s 0⟩ (coboundary L k a.val s)
  rw [Compare.coboundary_eval,Compare.coboundary_eval,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  apply congrArg (fun z => ((-1 : ℤ)^i.val) • z)
  apply (faceTransport N i s).injective
  rw [LinearEquiv.apply_symm_apply]
  refine Eq.trans ?_ (e.comm (simplexArrow (SimplexCategory.δ i).op s) _).symm
  change _ = e.app _ (faceTransport L i s ((faceTransport L i s).symm _))
  rw [LinearEquiv.apply_symm_apply]
  rfl

def onZ (k : ℕ) : cycles R P L k ≃ₗ[R] cycles R P N k :=
  (e.rel k).ofSubmodules _ _ (by
    ext x
    obtain ⟨a,rfl⟩ := (e.rel k).surjective x
    rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
    simp only [cycles,LinearMap.mem_ker,e.rel_d,LinearEquiv.map_eq_zero_iff])

def onH (k : ℕ) : localH R P L k ≃ₗ[R] localH R P N k :=
  Submodule.Quotient.equiv _ _ (e.onZ k) (by
    ext x
    obtain ⟨a,rfl⟩ := (e.onZ k).surjective x
    rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
    change a.val ∈ boundaries R P L k ↔ e.rel k a.val ∈ boundaries R P N k
    cases k with
    | zero => exact (e.rel 0).map_eq_zero_iff.symm
    | succ k =>
      constructor
      · rintro ⟨b,hb⟩
        exact ⟨e.rel k b, (e.rel_d k b).trans (congrArg (e.rel (k+1)) hb)⟩
      · rintro ⟨b,hb⟩
        refine ⟨(e.rel k).symm b, (e.rel (k+1)).injective ?_⟩
        rw [← e.rel_d, LinearEquiv.apply_symm_apply, hb])
end Coeff
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
  (M : System.{u,v} R X)

abbrev Twice := tensor (X := TopCat.of X) (T V O M) (line V O R)
abbrev Contract := Coeff (X := TopCat.of X) (Twice V O M) M
variable (g : V.Metric)

def onDisk (c : Contract V O M) :
    Coeff (X := (diskPair V g).space) (D V g (Twice V O M)) (D V g M) where
  app x := c.app ⟨x.as.val.1⟩
  comm p z := c.comm ((FundamentalGroupoid.map (projection V).hom).map ((FundamentalGroupoid.map (diskIn V g).map.hom).map p)) z

open ThomClassSpec
open SphereLiftSpec

/-- Each canonical contraction has the same inverse on every fiber. -/
lemma contraction_unique (c d : contraction V O M)
    (hc : Canonical V O M c) (hd : Canonical V O M d) : c = d := by
  funext x
  apply LinearEquiv.ext
  intro z
  let a := BundleOrientation.chosen V x
  have ha := BundleOrientation.chosen_gen V x
  let l := image V O R x a
  have hz : (c x z ⊗ₜ[R] l) ⊗ₜ[R] l = z :=
    (c x).injective (hc x a ha (c x z))
  exact (hd x a ha (c x z)).symm.trans (congrArg (d x) hz)

lemma reduction_eq (a : cycles ℤ (punctured V) (coeff V O) V.rank)
    (b : cycles R (punctured V) (twist V R O.system) V.rank)
    (h : ThomIsoSpec.reduces V O R a b) :
    b = ThomIso.changeCycle (ThomIso.reduction R V O) a := by
  apply Subtype.ext
  apply Subtype.ext
  funext s
  obtain ⟨z,hz,hb⟩ := h s
  let x := V.proj (vertex s 0)
  change a.val.val s = ThomIso.integralEquiv (O.system.obj ⟨x⟩) (O.fiber x z) at hz
  change b.val.val s = ThomIso.unitMap R (Int.castRingHom R) (O.system.obj ⟨x⟩)
    ((ThomIso.integralEquiv (O.system.obj ⟨x⟩)).symm (a.val.val s))
  rw [hz, AddEquiv.symm_apply_apply]
  exact hb

lemma phi_injective (hr : 0 < V.rank) (e : Lift V) (he : ∀ x, LiftCompatible V x (e x))
    (a : cycles ℤ (punctured V) (coeff V O) V.rank)
    (ha : normalized V O e (Submodule.Quotient.mk a))
    (b : cycles R (punctured V) (twist V R O.system) V.rank)
    (hb : ThomIsoSpec.reduces V O R a b) (q : ℕ) :
    Function.Injective (ThomIso.phi V O R M b q) := by
  obtain ⟨b',hb',hp⟩ := ThomIso.product V O hr e he a ha R
  have h : b' = b := (reduction_eq V O a b' hb').trans (reduction_eq V O a b hb).symm
  subst b'
  obtain ⟨E,hE⟩ := hp M q
  have eq : ThomIso.phi V O R M b q = E.toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨d,hd,hd'⟩ := hE x
    obtain ⟨f,hf,hf'⟩ := ThomIso.phi_formula V O R M b q x
    exact hf'.trans ((congrArg Submodule.Quotient.mk
      (show f = d from Subtype.ext (Subtype.ext (hf.trans hd.symm)))).trans hd'.symm)
  rw [eq]
  exact E.injective

section Extension
variable (P : Pair.{w}) (L : System.{u,v} R P.space)
abbrev subspaceMap : TopCat.of P.subspace ⟶ P.space :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

/-- Two relative targets represent the same class exactly when one can
adjust the primitive of the first, fixing its values on the subspace. -/
lemma adjust (k : ℕ) (z : Cochain L k) (a b : cycles R P L (k+1))
    (ha : coboundary L k z = a.val.val) :
    (Submodule.Quotient.mk a : localH R P L (k+1)) = Submodule.Quotient.mk b ↔
    ∃ w : Cochain L k, (∀ s, w (postcompose (subspaceMap P) s) =
        z (postcompose (subspaceMap P) s)) ∧ coboundary L k w = b.val.val := by
  rw [Submodule.Quotient.eq]
  change a.val - b.val ∈ boundaries R P L (k+1) ↔ _
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨z-t.val,?_,?_⟩
    · intro s
      exact sub_eq_self.mpr (t.property (postcompose (subspaceMap P) s)
        (fun u => (Top03Specs.LocalSingular.realize s u).property))
    · have h : coboundary L k t.val = a.val.val - b.val.val := congrArg Subtype.val ht
      rw [map_sub,ha,h,sub_sub_cancel]
  · rintro ⟨w,hw,hd⟩
    have h : z-w ∈ vanishing P L k := by
      intro s hs
      obtain ⟨t,ht⟩ := (P202.RelativeSingularChains.simplex_image P k s).mpr hs
      subst s
      exact sub_eq_zero.mpr (hw t).symm
    refine ⟨⟨z-w,h⟩,Subtype.ext ?_⟩
    change coboundary L k (z-w) = a.val.val - b.val.val
    rw [map_sub,ha,hd]

lemma signed_adjust (k n q : ℕ) (h : n = k+1) (z : Cochain L k) (a b : cycles R P L n)
    (ha : cast (congrArg (Cochain L) h.symm) (coboundary L k z) = (-1 : ℤ)^q • a.val.val) :
    (Submodule.Quotient.mk a : localH R P L n) = Submodule.Quotient.mk b ↔
    ∃ w : Cochain L k, (∀ s, w (postcompose (subspaceMap P) s) =
        z (postcompose (subspaceMap P) s)) ∧
      cast (congrArg (Cochain L) h.symm) (coboundary L k w) = (-1 : ℤ)^q • b.val.val := by
  subst n
  refine Iff.trans ?_ (adjust P L k z ((-1 : ℤ)^q • a) ((-1 : ℤ)^q • b) ha)
  rw [Submodule.Quotient.mk_smul,Submodule.Quotient.mk_smul]
  constructor
  · exact fun e => congrArg ((-1 : ℤ)^q • ·) e
  · intro e
    have e' := congrArg ((-1 : ℤ)^q • ·) e
    simpa only [← mul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul] using e'
end Extension

lemma disk_formula (c : Contract V O M)
    (b : cycles R (punctured V) (twist V R O.system) V.rank)
    (q : ℕ)
    (F : localH R (punctured V) (ThomIsoSpec.target V O R (T V O M)) (q+V.rank) ≃ₗ[R]
      localH R (diskPair V g) (D V g (Twice V O M)) (q+V.rank))
    (hF : ∀ a : cycles R (punctured V) (ThomIsoSpec.target V O R (T V O M)) (q+V.rank),
      ∃ d : cycles R (diskPair V g) (D V g (Twice V O M)) (q+V.rank),
        d.val.val = CupCapSpec.restrictAlong (diskIn V g).map
          (A := ThomIsoSpec.target V O R (T V O M)) a.val.val ∧
        F (Submodule.Quotient.mk a) = Submodule.Quotient.mk d)
    (y : Z (T V O M) q) :
    ∃ d : cycles R (diskPair V g) (D V g M) (q+V.rank),
      (onDisk V O M g c).onH (P := diskPair V g) _
        (F (ThomIso.phi V O R (T V O M) b q (cl y))) = Submodule.Quotient.mk d ∧
      d.val.val = (fun s => c.app ⟨V.proj (vertex (postcompose (diskIn V g).map s) 0)⟩
          (ThomIsoSpec.right V O R (T V O M) q y.val.val b.val.val
            (postcompose (diskIn V g).map s))) := by
  obtain ⟨a,ha,he⟩ := ThomIso.phi_formula V O R (T V O M) b q y
  obtain ⟨d,hd,hf⟩ := hF a
  refine ⟨(onDisk V O M g c).onZ (P := diskPair V g) _ d,?_,?_⟩
  · unfold cl
    rw [he,hf]
    rfl
  · funext s
    change c.app _ (d.val.val s) = _
    rw [hd,ha]
    rfl

lemma phi_congr (b b' : cycles R (punctured V) (twist V R O.system) V.rank)
    (hb : (Submodule.Quotient.mk b : localH R (punctured V) (twist V R O.system) V.rank) =
      Submodule.Quotient.mk b') (q : ℕ) :
    ThomIso.phi V O R M b q = ThomIso.phi V O R M b' q := by
  unfold ThomIso.phi
  rw [ThomIso.mulH_congr (P := punctured V) (A := pullback (projection V) M)
    (B := twist V R O.system) b b' hb q]

theorem graph : graphType.{u,v,w} := by
  intro X _ R _ V g O M A data
  obtain ⟨hr,_,_,c₀,e₀,a₀,b₀,hc₀,_,_,he₀,ha₀,hb₀,conn⟩ := data
  intro c e a b hc hp he ha hb k q h x y
  have ec := contraction_unique V O M c₀ c hc₀ hc
  subst c₀
  have ee : e₀ = e := funext fun t => ThomClass.lift_unique V t (he₀ t) (he t)
  subst e₀
  have ea := (ThomClass.unique V O hr e he).unique ha₀ ha
  have eb : (Submodule.Quotient.mk b₀ : localH R (punctured V) (twist V R O.system) V.rank) =
      Submodule.Quotient.mk b := by
    rw [reduction_eq V O a₀ b₀ hb₀,reduction_eq V O a b hb]
    exact ThomIso.change_congr R (ThomIso.reduction R V O) a₀ a ea
  obtain ⟨y₀,z,hy₀,hz,hd⟩ := conn k q h x
  let C : Contract V O M := ⟨fun t => c t.as,hp⟩
  obtain ⟨F,hF⟩ := ThomIso.restriction V g R (Twice V O M) (q+V.rank)
  obtain ⟨d₀,fd₀,ed₀⟩ := disk_formula V O M g C b₀ q F hF y₀
  obtain ⟨d,fd,ed⟩ := disk_formula V O M g C b q F hF y
  have hd₀ : cast (congrArg (Cochain (D V g M)) h.symm) (coboundary (D V g M) k z) =
      (-1 : ℤ)^q • d₀.val.val := by rw [ed₀]; exact hd
  rw [hy₀]
  have inj := phi_injective V O (T V O M) hr e he a ha b hb q
  rw [phi_congr V O (T V O M) b₀ b eb q] at fd₀
  rw [← inj.eq_iff, ← F.injective.eq_iff,
    ← ((onDisk V O M g C).onH (P := diskPair V g) (q+V.rank)).injective.eq_iff,
    fd₀,fd,signed_adjust (diskPair V g) (D V g M) k _ q h z d₀ d hd₀, ed]
  constructor
  · rintro ⟨w,hw,hw'⟩
    exact ⟨w,fun s => (hw s).trans (hz s),hw'⟩
  · rintro ⟨w,hw,hw'⟩
    exact ⟨w,fun s => (hw s).trans (hz s).symm,hw'⟩
end ContractSection
end JointTopology.SphereLift
