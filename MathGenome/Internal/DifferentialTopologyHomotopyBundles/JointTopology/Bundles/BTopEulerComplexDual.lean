import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalCompare
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Complex.Determinant
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveDualExistence
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BTopEulerComplexDual
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct

noncomputable section
open CategoryTheory P202Specs.CupProduct
namespace JointTopology.Characteristic
open ProjectiveFormula EulerSpec BOrientationSpec LocalSystems
  Bundles.Frames LinearSignSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
attribute [-instance] AddCommGroup.toIntModule
universe w
namespace MetricDual
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℂ X) (m : V.Metric)
  (q : V.rank = 1) (p : Projective V)

lemma anti (x : X) (c : ℂ) (v w : V.E x) :
    m.inner x (c • v) w = star c * m.inner x v w := by
  rw [← m.symm,m.smul,star_mul,m.symm,mul_comm]

def pairing : V.underlyingReal.E p.base →ₗ[ℝ] (p.line.val →ₗ[ℂ] ℂ) where
  toFun v := {
    toFun := fun w => m.inner p.base v w.val
    map_add' := fun _ _ => m.add _ _ _ _
    map_smul' := fun _ _ => m.smul _ _ _ _ }
  map_add' a b := by
    ext1 z
    change m.inner _ (a+b) _ = m.inner _ a _ + m.inner _ b _
    rw [← m.symm,m.add,star_add,m.symm,m.symm]
  map_smul' c a := by
    ext1 z
    change m.inner _ ((c : ℂ) • (show V.E p.base from a)) z.val = (c : ℂ) * m.inner _ a z.val
    rw [anti,Complex.star_def,Complex.conj_ofReal]

lemma dim (x : X) : Module.finrank ℂ (V.E x) = V.rank :=
  (VectorBundle.continuousLinearEquivAt ℂ V.F V.E x).toLinearEquiv.finrank_eq

/-- In rank one the tautological line fills the fibre. Positivity therefore
makes the Hermitian pairing a real linear equivalence onto its complex dual. -/
def equiv (q : V.rank = 1) (p : Projective V) :
    V.underlyingReal.E p.base ≃ₗ[ℝ] (p.line.val →ₗ[ℂ] ℂ) := by
  refine LinearEquiv.ofInjectiveOfFinrankEq (pairing V m p) ?_ ?_
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have ht := Submodule.eq_top_of_finrank_eq (p.line.property.trans ((dim V p.base).trans q).symm)
    let v : p.line.val := ⟨z,by rw [ht]; trivial⟩
    have e : m.inner p.base z z = 0 := DFunLike.congr_fun hz v
    by_contra hn
    have pos := m.pos p.base z hn
    rw [e,map_zero] at pos
    exact lt_irrefl _ pos
  · rw [(VectorBundle.continuousLinearEquivAt ℝ V.underlyingReal.F V.underlyingReal.E _).toLinearEquiv.finrank_eq,
        show Module.finrank ℝ V.underlyingReal.F = 2 by
          change Module.finrank ℝ V.F = 2
          rw [finrank_real_of_complex,show Module.finrank ℂ V.F = 1 from q,mul_one],
        finrank_real_of_complex,Module.finrank_linearMap,p.line.property,Module.finrank_self]

open ProjectiveDualExistence
lemma frameCoord {n : ℕ} (r : n = 2) (z : DiskSpec.E n) :
    reindex r complexStd.toContinuousLinearEquiv z =
      (z ⟨0,by subst n; decide⟩ : ℂ) + Complex.I * z ⟨1,by subst n; decide⟩ := by
  subst n
  rfl

lemma reverseSign {n : ℕ} {A : Type} [TopologicalSpace A] [AddCommGroup A] [Module ℝ A]
    (s : DiskSpec.E n ≃L[ℝ] ℂ) (e : ℂ ≃L[ℝ] A) :
    sign ((((s.trans Complex.conjCLE).trans e).trans (ContinuousLinearEquiv.refl ℝ A)).trans
      (s.trans e).symm) = -1 := by
  have eq : (((s.trans Complex.conjCLE).trans e).trans (ContinuousLinearEquiv.refl ℝ A)).trans
      (s.trans e).symm = (s.trans Complex.conjCLE).trans s.symm := by
    apply ContinuousLinearEquiv.ext
    funext z
    simp
  rw [eq]
  have hd : ((s.trans Complex.conjCLE).trans s.symm).toLinearEquiv.det =
      Complex.conjCLE.toLinearEquiv.det := LinearEquiv.det_conj _ s.symm.toLinearEquiv
  unfold sign
  rw [hd]
  change (if 0 < (LinearEquiv.det Complex.conjAe.toLinearEquiv).val then (1 : ℤ) else -1) = -1
  simp

include q in
/-- The conjugated frame is positive for the dual coordinates. -/
lemma framePair (h : V.underlyingReal.rank = 2 * V.rank) (r : V.underlyingReal.rank = 2)
    (p : Projective V) :
    ∃ (b c : Frame V.underlyingReal p.base) (l : p.line.val →ₗ[ℂ] ℂ),
      ComplexFrame V h p.base b ∧ l ≠ 0 ∧
      (∀ z, equiv V m q p (c z) = complexStd (r ▸ z) • l) ∧
      sign ((c.trans (ContinuousLinearEquiv.refl ℝ _)).trans b.symm) = -1 := by
  let v := Module.finBasisOfFinrankEq ℂ (V.E p.base) (dim V p.base)
  let j : Fin V.rank := ⟨0,by omega⟩
  let a := LinearEquiv.ofInjectiveOfFinrankEq (LinearMap.toSpanSingleton ℂ _ (v j))
    (smul_left_injective ℂ (v.ne_zero j)) ((Module.finrank_self ℂ).trans ((dim V p.base).trans q).symm)
  let aR : ℂ ≃ₗ[ℝ] V.underlyingReal.E p.base := a.restrictScalars ℝ
  let e := aR.toContinuousLinearEquiv
  let s := reindex r complexStd.toContinuousLinearEquiv
  refine ⟨s.trans e,(s.trans Complex.conjCLE).trans e,equiv V m q p (v j),⟨v,?_⟩,
    (equiv V m q p).map_ne_zero_iff.mpr (v.ne_zero j),?_,reverseSign s e⟩
  · intro z
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (by
      intro i _ hi
      exact (hi (Fin.ext (by dsimp [j]; omega))).elim)]
    change (reindex r complexStd.toContinuousLinearEquiv z) • v j = _
    rw [frameCoord r z]
    rfl
  · intro z
    ext1 w
    change m.inner p.base (star (reindex r complexStd.toContinuousLinearEquiv z) • v j) w.val =
      complexStd (r ▸ z) * m.inner p.base (v j) w.val
    rw [anti,star_star,reindex_apply]
    rfl
variable (baseCont : Continuous (Projective.base (V := V)))
def proj : P V ⟶ TopCat.of X := TopCat.ofHom ⟨Projective.base,baseCont⟩
abbrev W := V.underlyingReal.pullback (proj V baseCont).hom
include q in
lemma evaluation : Continuous (fun z : {z : (W V baseCont).Total × Tautological V // z.1.1 = z.2.base} =>
    equiv V m q z.val.2.base (z.property ▸ z.val.1.2) z.val.2.vector) := by
  let Z := {z : (W V baseCont).Total × Tautological V // z.1.1 = z.2.base}
  let x := fun z : Z => z.val.2.base.base
  let a : ∀ z : Z, V.E (x z) := fun z => (show V.underlyingReal.E z.val.2.base.base from z.property ▸ z.val.1.2)
  let b : ∀ z : Z, V.E (x z) := fun z => z.val.2.vector.val
  have ha : Continuous (fun z : Z => (⟨x z,a z⟩ : V.Total)) := by
    refine ((Pullback.continuous_lift V.underlyingReal.F V.underlyingReal.E (proj V baseCont).hom).comp
      continuous_subtype_val.fst).congr ?_
    rintro ⟨⟨⟨p,v⟩,t⟩,e⟩
    change p = t.base at e
    subst p
    rfl
  have hb : Continuous (fun z : Z => (⟨x z,b z⟩ : V.Total)) :=
    ProjectiveDualExistence.underlying_cont.comp continuous_subtype_val.snd
  have hc : Continuous (fun z : Z => (⟨x z,(a z,b z)⟩ : (V.sum V).Total)) :=
    (FiberBundle.Prod.isInducing_diag V.F V.E V.F V.E).continuous_iff.mpr (ha.prodMk hb)
  exact m.continuous.comp hc

open P202Specs.CohomologyPairs P202.CupProduct
open P202Specs.SingularChains
open Top03Specs.LocalSingular (postcompose)
lemma oppositePull {Y Z : TopCat.{w}} (π : Z ⟶ Y) {n d : ℕ} (r : n = d)
    {v : P202Specs.CupProduct.H ℤ Y d} {u : P202Specs.CupProduct.H ℤ Z d} {f}
    (hv : Rep (n := n) (r.symm ▸ v) f)
    (hu : Rep (n := n) (r.symm ▸ u) (fun s => -f (postcompose π s))) :
    hPullback ℤ π d v = -u := by
  subst d
  obtain ⟨a,ha,ea⟩ := hv
  obtain ⟨b,hb,eb⟩ := hu
  change _ = v at ha
  change _ = u at hb
  rw [← ha,← hb,hPullback_homologyπ,← map_neg ((ordinaryCochains ℤ ℤ Z).homologyπ (n : ℤ)).hom]
  apply congrArg _
  apply cocycleValue_injective ℤ Z n
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ Z n)).ext
  intro s
  rw [Finsupp.coe_basisSingleOne,cocycleValue_pullback,
    show cocycleValue ℤ Z n (-b) = -cocycleValue ℤ Z n b from
      map_neg (cocycleValueLinear ℤ Z n) b, LinearMap.neg_apply,eb,neg_neg]
  change cocycleValue ℤ Y n a (((chainMap ℤ ℤ π).f n).hom (Finsupp.single s 1)) = _
  rw [P202.SingularChains.chainMap_single,ea]
end MetricDual
open MetricDual ProjectiveDualExistence

/-- For a complex line, the dual tautological Euler class equals the negative of the pulled-back Euler class. -/
theorem MetricDual.eulerPullback : complexDualType.{w} := by
  intro X _ V q m h r hr O φ norm v hv u hu π hp
  have bc : Continuous (Projective.base (V := V)) := π.hom.continuous.congr hp
  have he : π = proj V bc := by ext p; exact hp p
  subst π
  let A := W V bc
  obtain ⟨T⟩ := BOrientation.assembly A
  let idF : ∀ p, A.E p ≃L[ℝ] V.underlyingReal.E ((proj V bc).hom p) :=
    fun _ => ContinuousLinearEquiv.refl ℝ _
  obtain ⟨η,ηfib,hpull,_⟩ := EulerLaws.natural A T V.underlyingReal O (proj V bc).hom idF
    (Pullback.continuous_lift V.underlyingReal.F V.underlyingReal.E (proj V bc).hom) rfl hr ℤ
  let ψ : T.system ⟶ constant (P V) (ModuleCat.of ℤ ℤ) :=
    η.hom ≫ Functor.whiskerLeft (FundamentalGroupoid.map (proj V bc).hom) φ
  -- The orientation morphism on the metric model must be negated.
  have normalization : ∀ p : Projective V, ∃ (c : Frame A p) (l : p.line.val →ₗ[ℂ] ℂ),
      l ≠ 0 ∧ (∀ z, equiv V m q p (c z) = complexStd (r ▸ z) • l) ∧
      ∀ g, Oriented ℤ c 1 g → (-ψ).app ⟨p⟩ (T.fiber p g) = (1 : ℤ) := by
    intro p
    obtain ⟨b,c,l,hb,hl,hc,sg⟩ := framePair V m q h r p
    refine ⟨c,l,hl,hc,?_⟩
    intro g hg
    let y := BOrientation.gen V.underlyingReal b
    have hy := BOrientation.oriented V.underlyingReal b
    have val : ThomClassSpec.homologyMap A V.underlyingReal (proj V bc).hom idF rfl p g = -y := by
      have act := DLinearSign.action ℤ _ _ _ c b (ContinuousLinearEquiv.refl ℝ _) 1 1 g y hg hy
      rw [sg,Units.val_one,one_mul,one_mul,neg_one_zsmul] at act
      exact act
    change -((φ.app ⟨p.base⟩).hom (η.hom.app ⟨p⟩ (T.fiber p g))) = (1 : ℤ)
    rw [ηfib,val,map_neg,map_neg,neg_neg]
    exact norm p.base b hb y hy
  let D : DualData V ℤ (d := 2) (fun z => (z 0 : ℂ) + Complex.I * z 1) :=
    { W := A
      rank := r
      pos := hr
      identify := fun p => (equiv V m q p).toAddEquiv
      scalar := by
        intro p t a
        exact (equiv V m q p).map_smul t a
      evaluation := evaluation V m q bc
      O := T
      φ := -ψ
      normalized := normalization }
  -- Evaluate both classes on the representatives supplied by naturality.
  obtain ⟨a,b,ha,hb,hab⟩ := hpull
  refine oppositePull (proj V bc) r (hv b hb) ?_
  have hh := hu.2 D a ha
  change a.val.val = LocalSystems.pull (proj V bc) (K := O.system) η.inv V.underlyingReal.rank b.val.val at hab
  have cancel (p : Projective V) (z : O.system.obj ⟨p.base⟩) :
      (-ψ).app ⟨p⟩ (η.inv.app ⟨p⟩ z) = -(φ.app ⟨p.base⟩ z : ℤ) := by
    exact congrArg (fun t => -(φ.app ⟨p.base⟩ t : ℤ))
      (ConcreteCategory.congr_hom (η.inv_hom_id_app ⟨p⟩) z)
  change Rep (n := V.underlyingReal.rank) (r.symm ▸ u)
    (fun s => (-ψ).app ⟨Top03Specs.LocalSingular.vertex s 0⟩ (a.val.val s)) at hh
  rw [hab] at hh
  simp only [Compare.pull_eval] at hh
  convert hh using 1
  funext s
  exact (cancel (Top03Specs.LocalSingular.vertex s 0) (b.val.val (Top03Specs.LocalSingular.postcompose (proj V bc) s))).symm
end JointTopology.Characteristic
