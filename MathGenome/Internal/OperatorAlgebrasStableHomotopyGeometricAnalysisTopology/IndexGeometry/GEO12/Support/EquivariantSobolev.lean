import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.InnerProductSpace.Positive
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD01_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantSobolev
noncomputable section
namespace IndexGeometry.GEO12.Equivariant
open ExpandedFA.Fredholm
open scoped _root_.Manifold ContDiff
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {M : Manifold} [MulAction G M] {I : ModelWithCorners ℝ L H}
    {D T : Psi.Summand M} {d : PositiveDensity M} {ν : Sobolev.DensityMeasure d}
    {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
open Psi.Summand
set_option maxHeartbeats 800000

theorem transportOperators : Spec.transportOperators := by
  intro L H G _ _ _ _ _ _ M _ I D T d ν a b X Y
  refine ⟨(continuous_id.clm_comp_const X.unitary.e.symm.toContinuousLinearMap).const_clm_comp
    Y.unitary.e.toContinuousLinearMap, fun P Q => ⟨?_,?_,?_⟩⟩
  · intro h
    have e : X.transport Y P - X.transport Y Q = X.transport Y (P-Q) := by
      ext x
      simp [InvariantSpace.transport]
    rw [e]
    exact (h.comp_clm X.unitary.e.symm.toContinuousLinearMap).clm_comp
      Y.unitary.e.toContinuousLinearMap
  · intro h
    exact isFredholm_comp _ _ (isFredholm_comp _ _
      (isFredholm_of_native X.unitary.e.symm.isFredholm) h)
      (isFredholm_of_native Y.unitary.e.isFredholm)
  · intro A h s
    change Y.unitary.e (P (X.unitary.e.symm (X.unitary.e (X.inc s)))) = Y.unitary.e _
    rw [ContinuousLinearEquiv.symm_apply_apply,h]

namespace ZeroSpace
variable (X : ZeroSpace ν D)

lemma retr (s : D.B.sections) : X.ret (X.coord s) = X.inc (D.proj s) :=
  X.incl.injective ((X.right s).trans (X.agrees (D.proj s)).symm)

lemma inj : Function.Injective X.inc := by
  intro u v h
  apply Subtype.ext
  apply X.smooth.1
  rw [← X.agrees,← X.agrees,h]
end ZeroSpace

namespace InvariantSpace
variable (X : InvariantSpace ν a) (Y : InvariantSpace ν b)

lemma equivEmbed (g : G) (s : D.sections) :
    X.embed (X.rep g s) = X.unitary.u g (X.embed s) := by
  change X.unitary.e _ = X.unitary.u g (X.unitary.e (X.inc s))
  rw [X.unitary.eq,X.carries]

lemma denseEmbed : DenseRange X.embed :=
  X.unitary.e.surjective.denseRange.comp X.dense X.unitary.e.continuous

lemma build {P : D.Op T} (h : ∀ g s, P (X.rep g s) = Y.rep g (P s))
    (A : X.V →L[ℂ] Y.V) (he : ∀ s, A (X.inc s) = Y.inc (P s))
    (hf : IsFredholm A)
    (hr : ∀ x v, A x = Y.inc v → ∃ u, X.inc u = x) :
    ∃ R : RegularModel (X := D.sections) (Y := T.sections) G P (X.transport Y A),
      R.src = X.rep ∧ R.dst = Y.rep ∧ R.A = X.unitary.u ∧ R.B = Y.unitary.u ∧
      R.i = X.embed ∧ R.j = Y.embed := by
  have tr := (transportOperators X Y).2 A A
  have extn := tr.2.2 P he
  refine ⟨⟨X.rep,Y.rep,X.unitary.u,Y.unitary.u,X.embed,Y.embed,
    X.unitary.e.injective.comp X.toZeroSpace.inj,Y.unitary.e.injective.comp Y.toZeroSpace.inj,
    X.denseEmbed,Y.denseEmbed,X.equivEmbed,Y.equivEmbed,extn,tr.2.1 hf,?_,?_⟩,
    rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro g x
    refine X.denseEmbed.induction_on x (isClosed_eq
      ((X.transport Y A).continuous.comp (X.unitary.u g).continuous)
      ((Y.unitary.u g).continuous.comp (X.transport Y A).continuous)) ?_
    intro s
    simp only [← X.equivEmbed,extn,h,Y.equivEmbed]
  · intro x
    obtain ⟨w,rfl⟩ := X.unitary.e.surjective x
    rintro ⟨v,hv⟩
    change Y.unitary.e (Y.inc v) = Y.unitary.e (A (X.unitary.e.symm (X.unitary.e w))) at hv
    rw [ContinuousLinearEquiv.symm_apply_apply] at hv
    obtain ⟨u,hu⟩ := hr w v (Y.unitary.e.injective hv.symm)
    exact ⟨u,congrArg X.unitary.e hu⟩
end InvariantSpace

namespace ZeroSpace
variable (X : ZeroSpace ν D) (Y : ZeroSpace ν T)

def liftEnd (A : X.V →L[ℂ] X.V) : X.model.V →L[ℂ] X.model.V :=
  ContinuousLinearMap.id ℂ _ - X.incl.toContinuousLinearMap.comp
    (X.ret - A.comp X.ret)

lemma lift_incl (A : X.V →L[ℂ] X.V) (x : X.V) :
    X.liftEnd A (X.incl x) = X.incl (A x) := by
  change X.incl x - X.incl (X.ret (X.incl x) - A (X.ret (X.incl x))) = _
  rw [X.left,map_sub,sub_sub_cancel]

lemma ret_lift (A : X.V →L[ℂ] X.V) (x : X.model.V) :
    X.ret (X.liftEnd A x) = A (X.ret x) := by
  change X.ret (x - X.incl (X.ret x - A (X.ret x))) = _
  rw [map_sub,X.left,sub_sub_cancel]

lemma fred (A : X.V →L[ℂ] Y.V) (B : Y.V →L[ℂ] X.V)
    (hl : IsFredholm (X.liftEnd (B.comp A)))
    (hr : IsFredholm (Y.liftEnd (A.comp B))) : IsFredholm A := by
  let R := Y.liftEnd (A.comp B)
  let S := X.liftEnd (B.comp A)
  let : FiniteDimensional ℂ S.ker := hl.2.1
  let : FiniteDimensional ℂ (Y.model.V ⧸ R.range) := hr.2.2
  have le : R.range ≤ A.range.comap Y.ret.toLinearMap := by
    rintro _ ⟨x,rfl⟩
    exact ⟨B (Y.ret x),(Y.ret_lift (A.comp B) x).symm⟩
  have hq : Function.Surjective (R.range.mapQ A.range Y.ret.toLinearMap le) := by
    intro z
    obtain ⟨y,rfl⟩ := A.range.mkQ_surjective z
    exact ⟨R.range.mkQ (Y.incl y),congrArg A.range.mkQ (Y.left y)⟩
  have hker : S.ker.comap X.incl.toLinearMap ≥ A.ker := by
    intro x hx
    change S (X.incl x) = 0
    change A x = 0 at hx
    rw [show S = X.liftEnd (B.comp A) from rfl,X.lift_incl,ContinuousLinearMap.comp_apply,hx,map_zero,map_zero]
  refine ⟨?_,FiniteDimensional.of_injective
    (X.incl.toLinearMap.restrict (q := S.ker) (fun _ hx => hker hx)) (fun _ _ e => Subtype.ext
      (X.incl.injective (congrArg Subtype.val e))),Module.Finite.of_surjective _ hq⟩
  have small : (A.comp B).range ≤ A.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨B x,rfl⟩
  have eq : (A.comp B).range = R.range.comap Y.incl.toLinearMap := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨Y.incl x,Y.lift_incl _ x⟩
    · rintro ⟨x,hx⟩
      exact ⟨Y.ret x,(Y.ret_lift (A.comp B) x).symm.trans ((congrArg Y.ret hx).trans (Y.left y))⟩
  have dim : FiniteDimensional ℂ (Y.V ⧸ (A.comp B).range) := by
    have ss : Function.Surjective (R.range.mapQ (A.comp B).range Y.ret.toLinearMap
        (by rintro _ ⟨x,rfl⟩; exact ⟨Y.ret x,(Y.ret_lift (A.comp B) x).symm⟩)) := by
      intro z
      obtain ⟨y,rfl⟩ := (A.comp B).range.mkQ_surjective z
      exact ⟨R.range.mkQ (Y.incl y),congrArg (A.comp B).range.mkQ (Y.left y)⟩
    exact Module.Finite.of_surjective _ ss
  apply Submodule.isClosed_mono_of_finiteDimensional_quotient _ small
  rw [eq]
  exact hr.1.preimage Y.incl.continuous
end ZeroSpace

private lemma project_val {x : M} (v : D.fiber x) : D.project x v.val = v :=
  Subtype.ext (sub_eq_zero.mp v.property)

private lemma proj_val (s : D.sections) : D.proj s.val = s :=
  Subtype.ext (sub_eq_zero.mp s.property)

private lemma complement_bijective {x : M} (u : Module.End ℂ (D.fiber x))
    (hu : Function.Injective u) :
    Function.Bijective ((LinearMap.id : Module.End ℂ (D.B.fiber x)) -
      (D.p x - (D.fiber x).subtype.comp (u.comp (D.project x)))) := by
  let f := (LinearMap.id : Module.End ℂ (D.B.fiber x)) -
      (D.p x - (D.fiber x).subtype.comp (u.comp (D.project x)))
  let : FiniteDimensional ℂ (D.B.fiber x) :=
    FiniteDimensional.of_injective _ (D.B.coord x x).injective
  suffices h : Function.Injective f from ⟨h,LinearMap.surjective_of_injective h⟩
  apply (injective_iff_map_eq_zero f).mpr
  intro v hv
  change v - ((D.project x v).val - (u (D.project x v)).val) = 0 at hv
  have h := congrArg (D.project x) hv
  rw [map_sub,map_sub,project_val,project_val,sub_sub_cancel,map_zero] at h
  have hz := hu (h.trans (map_zero u).symm)
  rw [hz,map_zero] at hv
  simpa using hv

private lemma adjoint_bijective (h : D.B.Metric) (k : T.B.Metric)
    {x : M} (u : D.fiber x →ₗ[ℂ] T.fiber x) (hu : Function.Bijective u)
    (v : T.B.fiber x →ₗ[ℂ] D.B.fiber x)
    (hv : ∀ z w, k.h x (u (D.project x z)).val w = h.h x z (v w)) :
    Function.Bijective ((D.project x).comp (v.comp (T.fiber x).subtype)) := by
  let r := (D.project x).comp (v.comp (T.fiber x).subtype)
  have zero {E : SmoothBundle M ℂ} (m : E.Metric) (z : E.fiber x) :
      m.h x 0 z = 0 := by simpa using m.linear x 0 0 z
  have pos {E : SmoothBundle M ℂ} (m : E.Metric) (z : E.fiber x)
      (hz : m.h x z z = 0) : z = 0 := by
    by_contra hn
    simpa [hz] using m.positive x z hn
  have inj : Function.Injective r := by
    apply (injective_iff_map_eq_zero r).mpr
    intro w hw
    change D.project x (v w.val) = 0 at hw
    have hz : v w.val = 0 := by
      apply pos h
      rw [← hv,hw,map_zero]
      exact zero k _
    obtain ⟨z,hz'⟩ := hu.2 w
    apply Subtype.ext
    apply pos k
    have he := hv z.val w.val
    rw [project_val,hz',hz,h.hermitian,zero,star_zero] at he
    exact he
  let : FiniteDimensional ℂ (T.B.fiber x) :=
    FiniteDimensional.of_injective _ (T.B.coord x x).injective
  have sur := LinearMap.surjective_of_injective (f := u.comp r) (hu.1.comp inj)
  exact ⟨inj,fun z => by obtain ⟨w,hw⟩ := sur (u z); exact ⟨w,hu.1 hw⟩⟩

namespace SummandAction
open Set Filter
variable (a : SummandAction (G := G) I D)
def localAct (b c : M) (p : G × M) : Module.End ℂ (Fin D.B.rank → ℂ) :=
  (D.B.coord b p.2).toLinearMap.comp ((D.fiber p.2).subtype.comp
    ((a.act p.1 p.2).comp ((D.project _).comp (D.B.coord c _).symm.toLinearMap)))

def field (g : G) (s : D.sections) (x : M) :=
  a.act g x (D.project _ (s.val.val _))

variable [IsTopologicalGroup G] [LieGroup I ∞ G] [ContMDiffSMul I M.model ∞ G M]

lemma smoothField (s : D.sections) (g : G) (x b : M) (hx : x ∈ D.B.patch b) :
    ContMDiffAt (I.prod M.model) 𝓘(ℝ, Fin D.B.rank → ℂ) ∞
      (fun p : G × M => D.B.coord b p.2 (a.field p.1 s p.2).val) (g,x) := by
  let c := g⁻¹ • x
  let f := fun p : G × M => p.1⁻¹ • p.2
  have hf : ContMDiff (I.prod M.model) M.model ∞ f :=
    (contMDiff_smul (G := G) (I := I) (I' := M.model)).comp
      (((contMDiff_inv I ∞).comp contMDiff_fst).prodMk contMDiff_snd)
  let w := fun p : G × M => D.B.coord c (f p) (s.val.val (f p))
  have hw (j) : ContMDiffAt (I.prod M.model) 𝓘(ℝ,ℂ) ∞ (fun p => w p j) (g,x) :=
    ((s.val.property c j).contMDiffAt ((isOpen_univ.inter (D.B.opened c)).mem_nhds
      ⟨mem_univ _,D.B.covers c⟩)).comp (g,x) (hf _)
  apply contMDiffAt_pi_module_iff.mpr
  intro i
  let e := Pi.basisFun ℂ (Fin D.B.rank)
  have eq : (fun p : G × M => D.B.coord b p.2 (a.field p.1 s p.2).val i) =
      fun p => ∑ j, w p j * a.localAct b c p (e j) i := by
    funext p
    have he := congrFun (congrArg (a.localAct b c p) (e.sum_repr (w p))) i
    simpa [e,localAct,field,w,f,Finset.sum_apply] using he.symm
  rw [eq]
  exact ContMDiffAt.sum fun j _ => ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.contMDiffAt.comp
    _ (hw j)).clm_apply (contMDiffAt_pi_module_iff.mp (a.regular b c (e j) g x hx (D.B.covers c)) i)

def translate (g : G) (s : D.sections) : D.sections := by
  have hs : D.B.SectionOn univ (fun x => (a.field g s x).val) := by
    intro b i x hx
    exact (contMDiffAt_pi_module_iff.mp ((a.smoothField s g x b hx.2).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)) i).contMDiffWithinAt
  refine ⟨⟨_,hs⟩,sub_eq_zero.mpr ?_⟩
  apply Subtype.ext
  funext x
  rw [D.point]
  exact sub_eq_zero.mp (a.field g s x).property

def rep : Representation ℂ G D.sections where
  toFun g := {
    toFun := a.translate g
    map_add' s t := Subtype.ext (Subtype.ext (funext fun x =>
      congrArg Subtype.val (map_add ((a.act g x).comp (D.project _))
        (s.val.val _) (t.val.val _))))
    map_smul' r s := Subtype.ext (Subtype.ext (funext fun x =>
      congrArg Subtype.val (map_smul ((a.act g x).comp (D.project _)) r (s.val.val _)))) }
  map_one' := by
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change (a.act 1 x (D.project _ (s.val.val _))).val = s.val.val x
    rw [a.unit (fun y => D.project y (s.val.val y))]
    exact (D.point s.val x).symm.trans (congrFun (congrArg Subtype.val (show D.e.act s.val = s.val from
      sub_eq_zero.mp s.property)) x)
  map_mul' g h := by
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change (a.act (g*h) x (D.project _ (s.val.val _))).val =
      (a.act g x (D.project _ (a.field h s _).val)).val
    rw [project_val,← a.mul (fun y => D.project y (s.val.val y))]
    rfl
end SummandAction

open scoped NNReal
private lemma extendRep {S V : Type} [AddCommGroup S] [Module ℂ S]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (i : S →ₗ[ℂ] V) (hd : DenseRange i) (ρ : Representation ℂ G S)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ g s, ‖i (ρ g s)‖ ≤ C * ‖i s‖)
    (hc : ∀ s, Continuous fun g => i (ρ g s)) :
    ∃ R : G →* (V →L[ℂ] V), Continuous (fun p : G × V => R p.1 p.2) ∧
      ∀ g s, R g (i s) = i (ρ g s) := by
  obtain ⟨C,hC,hb⟩ := hb
  let f (g : G) : S →ₗ[ℂ] V := i.comp (ρ g)
  let r (g : G) : V →L[ℂ] V := LinearMap.extendOfNorm (𝕜 := ℂ) (𝕜₂ := ℂ) (E := S) (σ₁₂ := RingHom.id ℂ) (f g) i
  have eq (g : G) (s : S) : r g (i s) = i (ρ g s) :=
    LinearMap.extendOfNorm_eq (E := S) (σ₁₂ := RingHom.id ℂ) (f := f g) hd ⟨C,hb g⟩ s
  let R : G →* (V →L[ℂ] V) := {
    toFun := r
    map_one' := by
      apply ContinuousLinearMap.ext
      intro x
      refine hd.induction_on x (isClosed_eq (r 1).continuous continuous_id) ?_
      intro s
      simp [eq]
    map_mul' := by
      intro g h
      apply ContinuousLinearMap.ext
      intro x
      refine hd.induction_on x
        (isClosed_eq (r (g*h)).continuous ((r g).continuous.comp (r h).continuous)) ?_
      intro s
      simp [eq] }
  have cont : Continuous (fun p : G × V => R p.1 p.2) := by
    apply continuous_prod_of_dense_continuous_lipschitzWith' _ (⟨C,hC⟩ : ℝ≥0) hd
    · intro g
      exact (r g).lipschitzWith_of_opNorm_le ((r g).opNorm_le_bound hC
        (LinearMap.norm_extendOfNorm_apply_le (E := S) (σ₁₂ := RingHom.id ℂ) (f := f g) hd C (hb g)))
    · rintro _ ⟨s,rfl⟩
      exact (hc s).congr fun g => (eq g s).symm
  exact ⟨R,cont,eq⟩

lemma ZeroSpace.promote (unit : unitarizeSpec)
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    [ContMDiffSMul I M.model ∞ G M] (X : ZeroSpace ν D)
    (a : SummandAction (G := G) I D)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ g s, ‖X.inc (a.rep g s)‖ ≤ C * ‖X.inc s‖)
    (hc : ∀ s, Continuous fun g => X.inc (a.rep g s)) :
    ∃ Y : InvariantSpace ν a, Y.toZeroSpace = X := by
  obtain ⟨R,cont,eq⟩ := extendRep (S := D.sections) X.inc X.dense a.rep hb hc
  obtain ⟨U⟩ := unit R cont
  exact ⟨⟨X,a.rep,fun _ _ _ => rfl,R,cont,eq,U⟩,rfl⟩

open D01_01 D01_01.Compression D01_02.Completion

theorem fullAction : Spec.fullAction := by
  intro L H G _ _ _ _ _ _ M _ I E a
  have h : Forget.Regular E E (fun _ => LinearMap.id) :=
    fun i j v k => (E.transition j i v k).mono (fun _ hx => ⟨hx.2,hx.1⟩)
  let e := Multiplication.differential _ h
  have he (x : M) : e.symbol x 0 = LinearMap.id := by
    have hm : e.symbolMatrix x 0 = LinearMap.toMatrix'
        (Multiplication.localMap (D := E) (T := E) (fun _ => LinearMap.id) x x) := by
      ext i j : 1
      simp [e,DifferentialOperator.symbolMatrix,Multiplication.differential,
        RCLike.re_to_complex,RCLike.im_to_complex]
    ext v
    simp [DifferentialOperator.symbol,hm,Multiplication.localMap]
  have hp (s : E.sections) (x : M) : (e.act s).val x = e.symbol x 0 (s.val x) := by
    rw [he]; rfl
  have hi (x : M) (v : E.fiber x) : e.symbol x 0 (e.symbol x 0 v) = e.symbol x 0 v := by
    rw [he]; rfl
  let D : Psi.Summand M := ⟨E,e,hp,hi⟩
  let act (g : G) (x : M) : D.fiber (g⁻¹ • x) →ₗ[ℂ] D.fiber x :=
    ((a.act g x).comp (D.fiber _).subtype).codRestrict _ (fun v => by
      apply sub_eq_zero.mpr
      change e.symbol x 0 _ = _
      rw [he])
  refine ⟨e,hp,hi,LinearMap.ext fun _ => Subtype.ext rfl,he,⟨act,?_,?_,?_⟩,fun _ _ _ => rfl⟩
  · exact fun s x => Subtype.ext (a.unit (fun y => (s y).val) x)
  · exact fun s g k x => Subtype.ext (a.mul (fun y => (s y).val) g k x)
  · intro i j v g x hx hy
    apply (a.regular i j v g x hx hy).congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro p
    change E.coord i p.2 (a.act p.1 p.2 (e.symbol _ 0 _)) = _
    rw [he]; rfl

lemma ZeroSpace.exists_model (hm : Closed M) (ν : Sobolev.DensityMeasure d)
    (D : Psi.Summand M) (U : Sobolev.Partition D.B Set.univ) (Z : Sobolev.Scale.Model d U 0) :
    ∃ X : ZeroSpace ν D, X.partition = U ∧ HEq X.model Z := by
  obtain ⟨W⟩ := Sobolev.Scale.model_exists (d := d) hm U (-0)
  obtain ⟨c⟩ := C01_04.dualData hm ν (partitionMetric U) Z W
  have hp := LocalCalculus.differential hm D.e
  rw [Nat.cast_zero] at hp
  obtain ⟨p,_,he⟩ := project hm ν Z hp (fun s => by
    apply Subtype.ext; funext x; rw [D.point,D.point,D.idem])
  have eq (s) : p.op (c.j s) = c.j (D.e.act s) :=
    ((c.hj.2.2 _ _).mp (he s _ ((c.hj.2.2 s _).mpr rfl))).symm
  let i := p.retract.toLinearMap.comp (c.j.comp D.sections.subtype)
  have iv (s : D.sections) : (i s).val = c.j s.val := by
    change p.op (c.j s.val) = _
    rw [eq,show D.e.act s.val = s.val from sub_eq_zero.mp s.property]
  have hd : DenseRange i := by
    have sur : Function.Surjective p.retract := fun x => ⟨x.val,p.retract_val x⟩
    apply (sur.denseRange.comp c.hj.2.1 p.retract.continuous).mono
    rintro _ ⟨s,rfl⟩
    exact ⟨D.proj s,Subtype.ext ((iv _).trans (eq s).symm)⟩
  exact ⟨⟨U,Z,c.j,c.hj,p.fixed,p.fixed.subtypeₗᵢ,p.retract,p.retract_val,eq,i,iv,hd⟩,rfl,HEq.rfl⟩

namespace ZeroSpace
variable (X : ZeroSpace ν D) (Y : ZeroSpace ν T)

lemma bounded (hm : Closed M) {P : D.Op T} {σ : D.Symb T} (hp : Principal 0 P σ) :
    ∃ A : X.V →L[ℂ] Y.V, ∀ s, A (X.inc s) = Y.inc (P s) := by
  obtain ⟨K,hK⟩ := realizeAction hm ν X.model Y.model hp
  refine ⟨Y.ret.comp (K.comp X.incl.toContinuousLinearMap),fun s => ?_⟩
  have eq := (Y.smooth.2.2 _ _).mp (hK s.val _ ((X.smooth.2.2 _ _).mpr (X.agrees s).symm))
  change Y.ret (K (X.incl (X.inc s))) = _
  rw [← eq,Y.retr]
  change Y.inc (T.proj (P (D.proj s.val)).val) = _
  rw [proj_val,proj_val]

lemma ellipticLift (hm : Closed M) {P : D.Op D} {σ : D.Symb D} (hp : Principal 0 P σ)
    (hi : ∀ x ξ, ξ ≠ 0 → Function.Injective (σ x ξ))
    {A : X.V →L[ℂ] X.V} (ha : ∀ s, A (X.inc s) = X.inc (P s)) :
    IsFredholm (X.liftEnd A) ∧ ∀ x v, A x = X.inc v → ∃ u, X.inc u = x := by
  let Q := (LinearMap.id : Psi.Action D.B D.B) - (D.e.act - extendOp P)
  have ep : Psi.Elliptic 0 Q := by
    have hd := LocalCalculus.differential hm D.e
    rw [Nat.cast_zero] at hd
    have hq : Psi.PrincipalSymbol 0 (D.e.act - extendOp P) (D.e.symbol - extendSym σ) :=
      LocalTriple.principalSub hm hd hp (fun _ _ _ => rfl)
    refine ⟨fun x ξ => LinearMap.id - (D.e.symbol x ξ - extendSym σ x ξ),
      LocalTriple.principalSub hm (principalId hm _) hq (fun _ _ _ => rfl),?_⟩
    intro x ξ hn
    have he : D.e.symbolMatrix x ξ = D.e.symbolMatrix x 0 := by
      ext i j : 1
      simp [DifferentialOperator.symbolMatrix]
    have es : D.e.symbol x ξ = D.p x := by unfold p DifferentialOperator.symbol; rw [he]
    dsimp only
    rw [es]
    exact complement_bijective _ (hi x ξ hn)
  have extn : Psi.ExtendsAction ν X.model X.model Q (X.liftEnd A) := by
    intro s x hx
    rw [← (X.smooth.2.2 s x).mp hx]
    apply (X.smooth.2.2 _ _).mpr
    change X.coord (s - (D.e.act s - (P (D.proj s)).val)) =
      X.coord s - X.incl (X.ret (X.coord s) - A (X.ret (X.coord s)))
    rw [map_sub,map_sub,map_sub,X.right,X.retr,ha,X.agrees]
  constructor
  · have aux : ∀ W : Sobolev.Scale.Model d X.partition (0+0),
        ∃ K, Psi.ExtendsAction ν W X.model Q K ∧ IsFredholm K := by
      intro W
      obtain ⟨K,hK,hf,_⟩ := C01_04.fredholmMap hm ep ν W X.model
      exact ⟨K,hK,hf⟩
    rw [add_zero] at aux
    obtain ⟨K,hK,hf⟩ := aux X.model
    rwa [EllipticRegularity.uniqueExtension hm extn hK]
  · intro x v hv
    have ev : X.coord v.val = X.liftEnd A (X.incl x) := by rw [X.lift_incl,hv,X.agrees]
    obtain ⟨s,hs⟩ := smoothAtZero hm X.model ep extn (X.incl x) v.val
      ((X.smooth.2.2 _ _).mpr ev)
    exact ⟨D.proj s,by rw [← X.retr,(X.smooth.2.2 _ _).mp hs,X.left]⟩
end ZeroSpace

theorem regularRealization : Spec.regularRealization := by
  intro L H G _ _ _ _ _ _ M hm _ I D T d ν a b X Y P σ hp hi hc
  let h := partitionMetric X.partition
  let k := partitionMetric Y.partition
  obtain ⟨Q,τ,hq,hadj,_⟩ := LocalCalculus.adjoint hm d h k hp
  have hB := (LocalCalculus.compression hm T D hq).1
  have ht (x) (ξ : Cotangent M x) (hn : ξ ≠ 0) :
      Function.Bijective (restrictSym T D τ x ξ) :=
    adjoint_bijective h k (σ x ξ) (hi x ξ hn) (τ x ξ) (hadj x ξ hn)
  obtain ⟨A,hA⟩ := X.toZeroSpace.bounded Y.toZeroSpace hm hp
  obtain ⟨B,hB'⟩ := Y.toZeroSpace.bounded X.toZeroSpace hm hB
  have hl := LocalCalculus.imageComposition hm hp hB
  have hr := LocalCalculus.imageComposition hm hB hp
  rw [add_zero] at hl hr
  obtain ⟨fl,reg⟩ := X.toZeroSpace.ellipticLift hm hl
    (fun x ξ hn => (ht x ξ hn).1.comp (hi x ξ hn).1)
    (A := B.comp A) (fun s => by rw [ContinuousLinearMap.comp_apply,hA,hB']; rfl)
  have fr := (Y.toZeroSpace.ellipticLift hm hr
    (fun x ξ hn => (hi x ξ hn).1.comp (ht x ξ hn).1)
    (A := A.comp B) (fun s => by rw [ContinuousLinearMap.comp_apply,hB',hA]; rfl)).1
  obtain ⟨R,hR⟩ := X.build Y hc A hA (X.toZeroSpace.fred Y.toZeroSpace A B fl fr)
    (fun x v hx => reg x (compress T D Q v) (by rw [ContinuousLinearMap.comp_apply,hx,hB']))
  exact ⟨A,R,hA,hR⟩

namespace Energy
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
local instance baseMeas (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

lemma coercive {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (U : V ≃L[ℂ] V) (h : U.toContinuousLinearMap.IsPositive) (x : V) :
    ‖x‖ ^ 2 ≤ (‖U.symm.toContinuousLinearMap‖ + 1) * (inner ℂ (U x) x).re := by
  let C := ‖U.symm.toContinuousLinearMap‖ + 1
  have hc : 0 < C := by unfold C; positivity
  have he : inner ℂ (U x) (U.symm x) = inner ℂ x x :=
    (h.inner_left_eq_inner_right x (U.symm x)).trans (by simp)
  have ht := h.re_inner_nonneg_left ((C : ℂ) • x - U.symm x)
  change 0 ≤ (inner ℂ (U _) _).re at ht
  rw [map_sub,map_smul,U.apply_symm_apply,inner_sub_left,inner_sub_right,inner_sub_right,
    inner_smul_left,inner_smul_left,inner_smul_right,inner_smul_right,he,inner_self_eq_norm_sq_to_K] at ht
  simp [← Complex.ofReal_pow] at ht
  have hb : (inner ℂ x (U.symm x)).re ≤ ‖x‖ * (‖U.symm.toContinuousLinearMap‖ * ‖x‖) :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (U.symm.toContinuousLinearMap.le_opNorm _) (norm_nonneg _)))
  apply le_of_mul_le_mul_left _ hc
  unfold C at *
  nlinarith [sq_nonneg ‖x‖]

variable {E : SmoothBundle M ℂ}
def q (h : E.Metric) (x : M) (v : E.fiber x) := (h.h x v v).re

lemma q_nonneg (h : E.Metric) (x : M) (v : E.fiber x) : 0 ≤ q h x v := by
  by_cases hv : v = 0
  · have hz : h.h x 0 0 = 0 := by simpa using h.linear x 0 0 0
    simp [q,hv,hz]
  exact (h.positive x v hv).le

lemma q_cont (h : E.Metric) (s : E.sections) :
    Continuous (fun x => q h x (s.val x)) :=
  Complex.continuous_re.comp (contMDiffOn_univ.mp (h.smooth _ isOpen_univ _ _ s.property s.property)).continuous

def mass (ν : Sobolev.DensityMeasure d) (h : E.Metric) (s : E.sections) :=
  ∫ x, q h x (s.val x) ∂ν.μ

lemma pair_mass [CompactSpace M] (ν : Sobolev.DensityMeasure d) [IsFiniteMeasure ν.μ]
    (h : E.Metric) (s : E.sections) :
    Sobolev.l2Pair ν h univ s.val s.val = (mass ν h s : ℂ) := by
  unfold Sobolev.l2Pair mass
  rw [Measure.restrict_univ,← integral_complex_ofReal]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => (Complex.conj_eq_iff_re.mp (h.hermitian x (s.val x) (s.val x)).symm).symm

lemma mass_bounds [CompactSpace M] (ν : Sobolev.DensityMeasure d) [IsFiniteMeasure ν.μ]
    (h : E.Metric) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (U : V ≃L[ℂ] V) (j : E.sections →ₗ[ℂ] V) (hd : DenseRange j)
    (he : ∀ s, inner ℂ (U (j s)) (j s) = Sobolev.l2Pair ν h univ s.val s.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ s, ‖j s‖ ^ 2 ≤ C * mass ν h s ∧ mass ν h s ≤ C * ‖j s‖ ^ 2 := by
  let F := fun x => inner ℂ (U x) x
  have hf : Continuous F := U.continuous.inner continuous_id
  have hu : U.toContinuousLinearMap.IsPositive := by
    apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
    intro x
    refine hd.induction_on x (IsClosed.inter
      (isClosed_eq (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hf)) hf)
      (isClosed_le continuous_const (Complex.continuous_re.comp hf))) ?_
    intro s
    change ((F (j s)).re : ℂ) = F (j s) ∧ 0 ≤ (F (j s)).re
    unfold F
    rw [he,pair_mass,Complex.ofReal_re]
    exact ⟨rfl,integral_nonneg fun x => q_nonneg _ _ _⟩
  refine ⟨max (‖U.symm.toContinuousLinearMap‖ + 1) ‖U.toContinuousLinearMap‖,by positivity,fun s => ?_⟩
  have e := he s
  rw [pair_mass] at e
  have h₁ := coercive U hu (j s)
  rw [e,Complex.ofReal_re] at h₁
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (integral_nonneg fun x => q_nonneg _ _ _)),?_⟩
  have h₂ := (Complex.re_le_norm _).trans (norm_inner_le_norm (U (j s)) (j s))
  rw [e,Complex.ofReal_re] at h₂
  rw [sq,← mul_assoc]
  exact h₂.trans (mul_le_mul_of_nonneg_right ((U.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) (norm_nonneg _))

lemma comparison (hm : Closed M) [IsFiniteMeasure ν.μ] (X : ZeroSpace ν D)
    (h : D.B.Metric) :
    ∃ C : ℝ, 0 < C ∧ ∀ s, ‖X.inc s‖ ^ 2 ≤ C * mass ν h s.val ∧
      mass ν h s.val ≤ C * ‖X.inc s‖ ^ 2 := by
  let := hm.1
  have aux : ∃ U : X.model.V ≃L[ℂ] X.model.V, ∀ s,
      inner ℂ (U (X.coord s)) (X.coord s) = Sobolev.l2Pair ν h univ s.val s.val := by
    have hdual := Sobolev.Scale.model_dual hm h X.partition ν X.model
    rw [neg_zero] at hdual
    obtain ⟨U,hu⟩ := hdual X.model
    refine ⟨U,fun s => ?_⟩
    have hs := (X.smooth.2.2 s _).mpr rfl
    simpa only [Equiv.apply_symm_apply] using hu _ _ s s hs hs
  obtain ⟨U,hu⟩ := aux
  obtain ⟨C,hC,hb⟩ := mass_bounds ν h U X.coord X.smooth.2.1 hu
  exact ⟨C,hC,fun s => by simpa only [← X.agrees s,X.incl.norm_map] using hb s.val⟩

open Sobolev Sobolev.Scale D01_02.Density
open scoped ENNReal NNReal
lemma chart_measure (hm : Closed M) (ν : DensityMeasure d) (b : M)
    (s : Set M) (hs : MeasurableSet s) (hb : s ⊆ (Sobolev.chart b).source) :
    ν.μ s = ∫⁻ y in Sobolev.chart b '' s, D01_02.Density.weight d b y := by
  let c := Sobolev.chart b
  have ht := measurableImage (openTarget hm) b s hs hb
  have eq : c ⁻¹' (c '' s) ∩ c.source = s := by
    ext x
    exact ⟨fun ⟨⟨y,hy,h⟩,hx⟩ => c.injOn (hb hy) hx h ▸ hy,fun hx => ⟨⟨_,hx,rfl⟩,hb hx⟩⟩
  have e := congrArg (fun μ : Measure (Sobolev.X M) => μ (c '' s)) (ν.formula b)
  change Measure.map (Sobolev.chart b) (ν.μ.restrict c.source) (c '' s) = ((volume.restrict c.target).withDensity (D01_02.Density.weight d b)) (c '' s) at e
  rw [Measure.map_apply_of_aemeasurable ((continuousOn_extChartAt b).aemeasurable
    (isOpen_extChartAt_source b).measurableSet) ht,Measure.restrict_apply'
    (isOpen_extChartAt_source b).measurableSet,eq,withDensity_apply _ ht,
    Measure.restrict_restrict_of_subset (c.mapsTo.mono_left hb).image_subset] at e
  exact e

lemma finite (hm : Closed M) (ν : DensityMeasure d) : IsFiniteMeasure ν.μ := by
  let := hm.1
  have loc (x : M) : ∃ K ∈ 𝓝 x, ν.μ K < ⊤ := by
    obtain ⟨K,hk,hs,hc⟩ := LocallyCompactSpace.local_compact_nhds x _ ((isOpen_extChartAt_source (I := M.model) x).mem_nhds (mem_extChartAt_source x))
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn ((rho_smooth d x).continuousOn.mono hs)
    refine ⟨K,hk,?_⟩
    rw [chart_measure hm ν x K hc.isClosed.measurableSet hs]
    apply lt_of_le_of_lt (b := ∫⁻ _ in Sobolev.chart x '' K, ENNReal.ofReal C)
    · apply setLIntegral_mono' (measurableImage (openTarget hm) x K hc.isClosed.measurableSet hs)
      rintro _ ⟨z,hz,rfl⟩
      unfold D01_02.Density.weight
      rw [(Sobolev.chart x).left_inv (hs hz)]
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC z hz))
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (hc.image_of_continuousOn ((continuousOn_extChartAt x).mono hs)).measure_lt_top
  choose K hk hc using loc
  obtain ⟨t,ht⟩ := finite_cover_nhds hk
  constructor
  rw [← ht]
  exact (measure_biUnion_finset_le (μ := ν.μ) t K).trans_lt (ENNReal.sum_lt_top.mpr fun i _ => hc i)

variable [IsTopologicalGroup G] [LieGroup I ∞ G] [ContMDiffSMul I M.model ∞ G M]
include I
private lemma partial_cont {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : G × V → V} {p : G × V}
    (h : ContMDiffAt (I.prod 𝓘(ℝ,V)) 𝓘(ℝ,V) ∞ f p) :
    ContinuousAt (fun q : G × V => (fderiv ℝ (fun x => f (q.1,x)) q.2).det) p := by
  have h' : ContMDiffAt ((I.prod 𝓘(ℝ,V)).prod 𝓘(ℝ,V)) 𝓘(ℝ,V) ∞
      (fun q : (G × V) × V => f (q.1.1,q.2)) (p,p.2) :=
    h.comp _ ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd)
  have e := ContMDiffAt.mfderiv (fun (q : G × V) x => f (q.1,x)) Prod.snd h'
    (contMDiffAt_snd (n := ∞)) (by simp)
  simp only [mfderiv_eq_fderiv] at e
  apply ContinuousLinearMap.continuous_det.continuousAt.comp
    (f := fun q : G × V => fderiv ℝ (fun x => f (q.1,x)) q.2)
  rw [← inTangentCoordinates_model_space (I := 𝓘(ℝ,V)) (I' := 𝓘(ℝ,V))
    Prod.snd f (fun q : G × V => fderiv ℝ (fun x => f (q.1,x)) q.2) p]
  exact e.continuousAt

lemma local_distortion (hm : Closed M) (ν : DensityMeasure d) (g : G) (x : M) :
    ∃ U ∈ 𝓝 (g,x), ∃ C : ℝ≥0, ∀ k : G, ∀ s : Set M, MeasurableSet s →
      (∀ z ∈ s, (k,z) ∈ U) →
      ν.μ ((fun z => k⁻¹ • z) ⁻¹' s) ≤ C * ν.μ s := by
  let y := g • x
  let c := Sobolev.chart x
  let b := Sobolev.chart y
  let f := fun p : G × Sobolev.X M => b (p.1 • c.symm p.2)
  let J := fun p : G × M => fderiv ℝ (fun t => f (p.1,t)) (c p.2)
  have act : ContMDiff (I.prod M.model) M.model ∞ (fun p : G × M => p.1 • p.2) :=
    contMDiff_smul
  have sm (k : G) (z : M) (hz : z ∈ c.source) (hw : k • z ∈ b.source) :
      ContMDiffAt (I.prod 𝓘(ℝ,Sobolev.X M)) 𝓘(ℝ,Sobolev.X M) ∞ f (k,c z) := by
    have hi := (contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      ((openTarget hm x).mem_nhds (c.map_source hz))
    have hb : ContMDiffAt M.model 𝓘(ℝ,Sobolev.X M) ∞ b (k • c.symm (c z)) := by
      rw [c.left_inv hz]
      apply contMDiffOn_extChartAt.contMDiffAt
      simpa only [extChartAt_source] using (isOpen_extChartAt_source (I := M.model) y).mem_nhds hw
    exact hb.comp (k,c z) (f := fun p : G × Sobolev.X M => p.1 • c.symm p.2) ((act _).comp (k,c z) (contMDiffAt_fst.prodMk (hi.comp (k,c z) contMDiffAt_snd)))
  have hx : x ∈ c.source := mem_extChartAt_source x
  have hy : g • x ∈ b.source := mem_extChartAt_source y
  have nx := (isOpen_extChartAt_source (I := M.model) x).mem_nhds hx
  have ny := (isOpen_extChartAt_source (I := M.model) y).mem_nhds hy
  let R := fun p : G × M => |(J p).det| * rho d y (p.1 • p.2) / rho d x p.2
  have cr : ContinuousAt R (g,x) := by
    have cj : ContinuousAt (fun p : G × M => (J p).det) (g,x) :=
      (partial_cont (sm g x hx hy)).comp (x := (g,x)) (f := fun p : G × M => (p.1,c p.2))
        (continuousAt_fst.prodMk (((continuousOn_extChartAt x).continuousAt nx).comp continuousAt_snd))
    exact (cj.abs.mul (((rho_smooth d y).continuousOn.continuousAt ny).comp (x := (g,x)) (f := fun p : G × M => p.1 • p.2) (act.continuous.continuousAt))).div
      (((rho_smooth d x).continuousOn.continuousAt nx).comp (x := (g,x)) (f := Prod.snd) continuousAt_snd) (rho_pos d x hx).ne'
  let C := (R (g,x) + 1).toNNReal
  have hn : ∀ᶠ p in 𝓝 (g,x), p.2 ∈ c.source ∧ p.1 • p.2 ∈ b.source ∧ R p ≤ C :=
    (continuousAt_snd.eventually (show ∀ᶠ z in 𝓝 x, z ∈ c.source from nx)).and ((act.continuous.continuousAt.eventually (show ∀ᶠ z in 𝓝 (g • x), z ∈ b.source from ny)).and
      (cr.eventually (eventually_lt_nhds (show R (g,x) < (C : ℝ) from
        lt_of_lt_of_le (lt_add_one _) (Real.le_coe_toNNReal _))) |>.mono fun _ h => le_of_lt h))
  refine ⟨{p : G × M | p.2 ∈ c.source ∧ p.1 • p.2 ∈ b.source ∧ R p ≤ C},hn,C,fun k s hs h => ?_⟩
  let t := (fun z : M => k⁻¹ • z) ⁻¹' s
  have ht : MeasurableSet t := hs.preimage ((act.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
  have hs' : s ⊆ c.source := fun z hz => (h z hz).1
  have ht' : t ⊆ b.source := by
    intro z hz
    simpa using (h _ hz).2.1
  have eq (z) (hz : z ∈ s) : f (k,c z) = b (k • z) := congrArg (fun w => b (k • w)) (c.left_inv (hs' hz))
  have image : b '' t = (fun u => f (k,u)) '' (c '' s) := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,⟨_,hz,rfl⟩,by dsimp only; rw [eq _ hz,smul_inv_smul]⟩
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨k • z,show k⁻¹ • (k • z) ∈ s by simpa, (eq _ hz).symm⟩
  have inj : InjOn (fun u => f (k,u)) (c '' s) := by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ e
    dsimp only at e
    rw [eq z hz,eq w hw] at e
    exact congrArg c (MulAction.injective k (b.injOn (h z hz).2.1 (h w hw).2.1 e))
  have der : ∀ u ∈ c '' s, HasFDerivWithinAt (fun u => f (k,u))
      (fderiv ℝ (fun u => f (k,u)) u) (c '' s) u := by
    rintro _ ⟨z,hz,rfl⟩
    have hd : ContMDiffAt 𝓘(ℝ,Sobolev.X M) 𝓘(ℝ,Sobolev.X M) ∞
        (fun u => f (k,u)) (c z) :=
      (sm k z (hs' hz) (h z hz).2.1).comp _ (contMDiffAt_const.prodMk contMDiffAt_id)
    exact (contMDiffAt_iff_contDiffAt.mp hd).differentiableAt (by simp) |>.hasFDerivAt.hasFDerivWithinAt
  have me := measurableImage (openTarget hm) x s hs hs'
  rw [chart_measure hm ν y t ht ht',chart_measure hm ν x s hs hs',image,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume me der inj,
    ← lintegral_const_mul' _ _ (by simp)]
  apply setLIntegral_mono' me
  rintro _ ⟨z,hz,rfl⟩
  unfold D01_02.Density.weight
  rw [eq _ hz,b.left_inv (h z hz).2.1,c.left_inv (hs' hz),← ENNReal.ofReal_mul (abs_nonneg _)]
  have hh := ENNReal.ofReal_le_ofReal ((div_le_iff₀ (rho_pos d x (hs' hz))).mp
    (show |(J (k,z)).det| * rho d y (k • z) / rho d x z ≤ C from (h z hz).2.2))
  rwa [ENNReal.ofReal_mul (by positivity : 0 ≤ (C : ℝ)),ENNReal.ofReal_coe_nnreal] at hh

lemma distortion [CompactSpace G] (hm : Closed M) (ν : DensityMeasure d) :
    ∃ C : ℝ≥0, ∀ k : G, Measure.map (fun z : M => k⁻¹ • z) ν.μ ≤ C • ν.μ := by
  let := hm.1
  choose U hu C h using fun p : G × M => local_distortion (I := I) hm ν p.1 p.2
  obtain ⟨t,ht⟩ := finite_cover_nhds_interior (U := U) hu
  refine ⟨∑ p ∈ t, C p, fun k => Measure.le_iff.mpr fun s hs => ?_⟩
  let f := fun z : M => k⁻¹ • z
  have hf : Continuous f := (contMDiff_smul (I := I) (I' := M.model) (G := G)
    (n := ∞)).continuous.comp (continuous_const.prodMk continuous_id)
  let V := fun p => s ∩ (fun z : M => (k,z)) ⁻¹' interior (U p)
  have sub : f ⁻¹' s ⊆ ⋃ p ∈ t, f ⁻¹' V p := by
    intro z hz
    have m : (k,f z) ∈ ⋃ p ∈ t, interior (U p) := by rw [ht]; trivial
    obtain ⟨p,hp,hz'⟩ := mem_iUnion₂.mp m
    exact mem_iUnion₂.mpr ⟨p,hp,hz,hz'⟩
  rw [Measure.map_apply hf.measurable hs,Measure.smul_apply,ENNReal.smul_def,
    ENNReal.ofNNReal_finsetSum,smul_eq_mul,Finset.sum_mul]
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun p _ => ?_))
  have mv : MeasurableSet (V p) :=
    hs.inter (isOpen_interior.preimage (continuous_const.prodMk continuous_id)).measurableSet
  exact (h p k (V p) mv (fun _ hz => interior_subset hz.2)).trans
    (mul_le_mul_right (measure_mono inter_subset_left) _)

omit I
open JointExpansions.AN19 (fiberPair)
private lemma continuousSumAt {Z V ι : Type} [TopologicalSpace Z] [TopologicalSpace V] [AddCommMonoid V] [ContinuousAdd V] {f : ι → Z → V} {z : Z} (s : Finset ι) (h : ∀ i ∈ s, ContinuousAt (f i) z) : ContinuousAt (fun w => ∑ i ∈ s, f i w) z := tendsto_finsetSum _ h
lemma energy_cont {Z : Type} [TopologicalSpace Z] {u : Z → M}
    (h : E.Metric) (v : ∀ z, E.fiber (u z)) (c : M) {z : Z}
    (hz : u z ∈ E.patch c) (hu : ContinuousAt u z)
    (hv : ContinuousAt (fun w => E.coord c (u w) (v w)) z) :
    ContinuousAt (fun w => q h (u w) (v w)) z := by
  have hg (i j : Fin E.rank) :
      ContinuousAt (fun w => gramAt h c (u w) i j) z := by
    have hs (l : Fin E.rank) : E.SectionOn (E.patch c) (basisField E c l) := by
      intro b k
      rw [inter_comm]
      exact E.transition b c _ k
    exact ((h.smooth _ (E.opened c) _ _ (hs j) (hs i)).continuousOn.continuousAt
      ((E.opened c).mem_nhds hz)).comp hu
  have eq : (fun w => q h (u w) (v w)) = fun w =>
      (fiberPair (gramAt h c (u w)) (E.coord c (u w) (v w)) (E.coord c (u w) (v w))).re := by
    funext w
    exact congrArg Complex.re (gram_eval h c (u w) (v w) (v w)).symm
  rw [eq]
  apply Complex.continuous_re.continuousAt.comp
  unfold fiberPair Matrix.mulVec dotProduct
  have hv' := continuousAt_pi.mp hv
  exact continuousSumAt _ fun i _ => (hv' i).star.mul
    (continuousSumAt _ fun j _ => (hg i j).mul (hv' j))

lemma q_scale (h : E.Metric) (x : M) (v : E.fiber x) (r : ℝ) :
    q h x ((r : ℂ) • v) = r ^ 2 * q h x v := by
  unfold q
  rw [h.linear,h.hermitian x ((r : ℂ) • v) v,h.linear]
  simp [sq,mul_assoc]

variable [CompactSpace G]
include I
abbrev back (p : G × M) := p.1⁻¹ • p.2

lemma back_cont : Continuous (back (M := M) (G := G)) :=
  (contMDiff_smul (I := I) (G := G) (I' := M.model) (n := ∞)).continuous.comp
    (continuous_fst.inv.prodMk continuous_snd)

lemma fiber_bound (hm : Closed M) (a : SummandAction (G := G) I D)
    (h : D.B.Metric) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : G × M) (v : D.B.fiber (back p)),
      q h p.2 (a.act p.1 p.2 (D.project _ v)).val ≤ C * q h (back p) v := by
  let := hm.1
  let F := Fin D.B.rank → ℂ
  let A (p : G × M) := (D.fiber p.2).subtype.comp ((a.act p.1 p.2).comp (D.project _))
  have bc : Continuous (back (M := M) (G := G)) := back_cont (I := I)
  have loc (p : G × M) : ∃ K ∈ 𝓝 p, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K,
      ∀ v : D.B.fiber (back t), q h t.2 (A t v) ≤ C * q h (back t) v := by
    let b := p.2
    let c := back p
    let W : Set (G × M) := Prod.snd ⁻¹' D.B.patch b ∩ back ⁻¹' D.B.patch c
    obtain ⟨K,hk,hs,hK⟩ := LocallyCompactSpace.local_compact_nhds p W
      ((((D.B.opened b).preimage continuous_snd).inter
        ((D.B.opened c).preimage bc)).mem_nhds ⟨D.B.covers b,D.B.covers c⟩)
    let v := fun w : (G × M) × F => (D.B.coord c (back w.1)).symm w.2
    let num := fun w : (G × M) × F => q h w.1.2 (A w.1 (v w))
    let den := fun w : (G × M) × F => q h (back w.1) (v w)
    let S := K ×ˢ Metric.sphere (0 : F) 1
    have pos (w) (hw : w ∈ S) : 0 < den w := by
      apply h.positive
      intro he
      have he' : w.2 = 0 := (D.B.coord c (back w.1)).symm.injective
        (he.trans (map_zero _).symm)
      have hz := hw.2
      simp [he'] at hz
    have cont : ContinuousOn (fun w => num w / den w) S := by
      intro w hw
      have ht := hs hw.1
      have cn : ContinuousAt num w := by
        apply energy_cont (u := fun z : (G × M) × F => z.1.2) h
          (fun z => A z.1 (v z)) b ht.1 (continuous_snd.comp continuous_fst).continuousAt
        let e := Pi.basisFun ℂ (Fin D.B.rank)
        have eq : (fun z : (G × M) × F => D.B.coord b z.1.2 (A z.1 (v z))) =
            fun z => ∑ j, z.2 j • a.localAct b c z.1 (e j) := by
          funext z
          have he := congrArg (a.localAct b c z.1) (e.sum_repr z.2)
          simpa [e,A,v,SummandAction.localAct,back] using! he.symm
        rw [eq]
        exact continuousSumAt _ fun j _ =>
          ((continuous_apply j).comp continuous_snd).continuousAt.smul
            ((a.regular b c (e j) _ _ ht.1 ht.2).continuousAt.comp (f := Prod.fst) (x := w) continuousAt_fst)
      have cd : ContinuousAt den w := by
        apply energy_cont (u := fun z : (G × M) × F => back z.1) h v c ht.2
          (bc.comp continuous_fst).continuousAt
        simpa [v] using (continuousAt_snd (p := w))
      exact (cn.div cd (pos w hw).ne').continuousWithinAt
    obtain ⟨C,hC⟩ := (hK.prod (isCompact_sphere (0 : F) 1)).exists_bound_of_continuousOn cont
    refine ⟨K,hk,|C|,abs_nonneg _,fun t ht z => ?_⟩
    by_cases hz : z = 0
    · subst z
      have zero (x : M) : q h x 0 = 0 := by
        have hh : h.h x 0 0 = 0 := by simpa using h.linear x 0 0 0
        simp [q,hh]
      rw [map_zero,zero,zero,mul_zero]
    let u := D.B.coord c (back t) z
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr (fun e => hz
      ((D.B.coord c (back t)).injective (e.trans (map_zero _).symm)))
    let w : (G × M) × F := (t,((‖u‖⁻¹ : ℝ) : ℂ) • u)
    have hw : w ∈ S := ⟨ht,by simp [w,Metric.mem_sphere,norm_smul,hn.ne']⟩
    have hi := (div_le_iff₀ (pos w hw)).mp ((le_abs_self _).trans
      ((hC w hw).trans (le_abs_self _)))
    have ev : v w = ((‖u‖⁻¹ : ℝ) : ℂ) • z := by simp only [v,w,u,map_smul,LinearEquiv.symm_apply_apply]
    change q h t.2 (A t (v w)) ≤ |C| * q h (back t) (v w) at hi
    rw [ev,map_smul,q_scale,q_scale,mul_left_comm |C|] at hi
    exact le_of_mul_le_mul_left hi (by positivity)
  choose K hk C hc hb using loc
  obtain ⟨s,hs⟩ := finite_cover_nhds hk
  refine ⟨∑ i ∈ s, C i,Finset.sum_nonneg fun i _ => hc i,fun p v => ?_⟩
  obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp (show p ∈ ⋃ i ∈ s, K i by rw [hs]; trivial)
  exact (hb i p hp v).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hc j) hi) (q_nonneg _ _ _))

lemma translatedMass (hm : Closed M) (a : SummandAction (G := G) I D)
    (ν : DensityMeasure d) [IsFiniteMeasure ν.μ] (h : D.B.Metric) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g s, mass ν h (a.rep g s).val ≤ B * mass ν h s.val := by
  let := hm.1
  obtain ⟨C,hC⟩ := distortion (I := I) (G := G) hm ν
  obtain ⟨K,hK,hb⟩ := fiber_bound hm a h
  refine ⟨K * C, by positivity,fun g s => ?_⟩
  let f : M → M := fun x => g⁻¹ • x
  let w := fun x => q h x (s.val.val x)
  have hf : Continuous f := (back_cont (I := I) (M := M) (G := G)).comp
    (continuous_const.prodMk continuous_id)
  have hw : Continuous w := q_cont h s.val
  have le : (∫ x, w (f x) ∂ν.μ) ≤ C * mass ν h s.val := by
    rw [← integral_map hf.aemeasurable hw.aestronglyMeasurable]
    have hh := integral_mono_measure (f := w) (hC g)
      (Eventually.of_forall fun x => q_nonneg h x (s.val.val x))
      (hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    rw [integral_smul_nnreal_measure] at hh
    exact hh
  rw [mul_assoc]
  refine le_trans (b := ∫ x, K * w (f x) ∂ν.μ) ?_ (by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left le hK)
  exact integral_mono
    ((q_cont h (a.rep g s).val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((continuous_const.mul (hw.comp hf)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (fun x => hb (g,x) (s.val.val _))

lemma mass_cont [SecondCountableTopology G] (hm : Closed M)
    (a : SummandAction (G := G) I D) (ν : DensityMeasure d) [IsFiniteMeasure ν.μ]
    (h : D.B.Metric) (s : D.sections) (g : G) :
    Tendsto (fun k => mass ν h (a.rep k s - a.rep g s).val) (𝓝 g) (𝓝 0) := by
  let := hm.1
  let w := fun p : G × M => q h p.2 ((a.rep p.1 s - a.rep g s).val.val p.2)
  have hw : Continuous w := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨k,x⟩
    apply energy_cont (u := Prod.snd) h
      (fun p : G × M => (a.rep p.1 s - a.rep g s).val.val p.2) x (D.B.covers x) continuousAt_snd
    have ht := (a.smoothField s k x x (D.B.covers x)).continuousAt
    have ht' := (a.smoothField s g x x (D.B.covers x)).continuousAt.comp
      (f := fun p : G × M => (g,p.2)) (x := (k,x)) (continuousAt_const.prodMk continuousAt_snd)
    change ContinuousAt (fun p : G × M => D.B.coord x p.2
      ((a.field p.1 s p.2).val - (a.field g s p.2).val)) (k,x)
    simp only [map_sub]
    exact ht.sub ht'
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  have zero (x : M) : w (g,x) = 0 := by
    have hz : h.h x 0 0 = 0 := by simpa using h.linear x 0 0 0
    simp [w,q,hz]
  have hg : (∫ x, w (g,x) ∂ν.μ) = 0 := by simp [zero]
  rw [← hg]
  exact tendsto_integral_filter_of_dominated_convergence (μ := ν.μ)
    (F := fun k x => w (k,x)) (fun _ => C)
    (Eventually.of_forall fun _ => (hw.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun k => Eventually.of_forall fun x => hC (k,x) (mem_univ _))
    (integrable_const C) (Eventually.of_forall fun x =>
      (hw.comp (continuous_id.prodMk continuous_const)).continuousAt)

lemma estimates [SecondCountableTopology G] (hm : Closed M) (a : SummandAction (G := G) I D)
    (X : ZeroSpace ν D) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ g s, ‖X.inc (a.rep g s)‖ ≤ C * ‖X.inc s‖) ∧
      ∀ s, Continuous fun g => X.inc (a.rep g s) := by
  let := finite hm ν
  let h := partitionMetric X.partition
  obtain ⟨C,hC,hb⟩ := comparison hm X h
  obtain ⟨B,hB,ht⟩ := translatedMass hm a ν h
  constructor
  · refine ⟨Real.sqrt (C * (B * C)),Real.sqrt_nonneg _,fun g s => ?_⟩
    have le := (hb (a.rep g s)).1.trans (mul_le_mul_of_nonneg_left
      ((ht g s).trans (mul_le_mul_of_nonneg_left (hb s).2 hB)) hC.le)
    have e := Real.sqrt_le_sqrt le
    rwa [Real.sqrt_sq (norm_nonneg _),← mul_assoc B,← mul_assoc C,Real.sqrt_mul (by positivity),
      Real.sqrt_sq (norm_nonneg _)] at e
  · intro s
    apply continuous_iff_continuousAt.mpr
    intro g
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have he := ((mass_cont hm a ν h s g).const_mul C).sqrt
    rw [mul_zero,Real.sqrt_zero] at he
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) he
    rw [← map_sub]
    exact Real.le_sqrt_of_sq_le (hb _).1
end Energy

theorem invariantSpace : Spec.invariantSpace := by
  intro unit L H G _ _ _ I _ _ _ _ _ _ _ M hm _ _ D a d ν U Z
  obtain ⟨X,hU,hZ⟩ := ZeroSpace.exists_model hm ν D U Z
  obtain ⟨hb,hc⟩ := Energy.estimates hm a X
  obtain ⟨Y,hy⟩ := X.promote unit a hb hc
  exact ⟨Y,by rw [hy]; exact hU,by rw [hy]; exact hZ⟩


variable [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
  [ContMDiffSMul I M.model ∞ G M]

/-- A common density can be chosen before choosing either projected bundle. -/
lemma commonDensity (unit : unitarizeSpec) (hm : Closed M) (I : ModelWithCorners ℝ L H)
    [LieGroup I ∞ G] [ContMDiffSMul I M.model ∞ G M] :
    ∃ (d : PositiveDensity M) (ν : Sobolev.DensityMeasure d),
      ∀ (D : Psi.Summand M) (a : SummandAction (G := G) I D), Nonempty (InvariantSpace ν a) := by
  let _ := hm.1
  obtain ⟨g⟩ := OrderSymbolClass.metric_exists hm
  let δ := D01_02.Density.ofMetric g
  obtain ⟨μ⟩ := D01_02.Density.existsMeasure δ (Sobolev.Scale.openTarget hm)
    (fun ha hb => Sobolev.Scale.rho_change δ ha hb)
  refine ⟨δ,μ,fun D a => ?_⟩
  obtain ⟨U⟩ := Sobolev.Scale.partition_exists hm D.B
  obtain ⟨Z⟩ := Sobolev.Scale.model_exists (d := δ) hm U 0
  obtain ⟨X,_⟩ := invariantSpace unit I hm a μ U Z
  exact ⟨X⟩

/-- For the identity projection the parent section model can be taken
on an equivalent copy of the given Sobolev space. -/
lemma fullSectionModel (unit : unitarizeSpec) (hm : Closed M) {E : SmoothBundle M ℂ}
    (a : BundleAction (G := G) I E) (ν : Sobolev.DensityMeasure d)
    (U : Sobolev.Partition E Set.univ) (Z : Sobolev.Scale.Model d U 0) :
    ∃ (Y : SectionModel a) (e : Z.V ≃L[ℂ] Y.V) (j : E.sections →ₗ[ℂ] Z.V),
      C01_04.SmoothCoordinates ν Z j ∧ ∀ s, Y.inc s = e (j s) := by
  obtain ⟨e,hp,hi,he,hs,b,hb⟩ := fullAction a
  let D : Psi.Summand M := ⟨E,e,hp,hi⟩
  obtain ⟨X,hU,hZ⟩ := invariantSpace unit I hm b ν U Z
  subst U
  obtain rfl := eq_of_heq hZ
  have hr (s : E.sections) : (D.proj s).val = s := DFunLike.congr_fun he s
  have right (x : X.model.V) : X.incl (X.ret x) = x := by
    refine X.smooth.2.1.induction_on x (isClosed_eq
      (X.incl.continuous.comp X.ret.continuous) continuous_id) ?_
    intro s
    exact (X.right s).trans (congrArg X.coord (hr s))
  let L : X.model.V ≃L[ℂ] X.V := {
    toLinearMap := X.ret.toLinearMap
    invFun := X.incl
    left_inv := right
    right_inv := X.left
    continuous_toFun := X.ret.continuous
    continuous_invFun := X.incl.continuous }
  let F := L.trans X.unitary.e
  let i := F.toLinearEquiv.toLinearMap.comp X.coord
  have eq (s : E.sections) : i s = X.embed (D.proj s) :=
    congrArg X.unitary.e (X.toZeroSpace.retr s)
  refine ⟨⟨X.unitary.V,i,F.injective.comp X.smooth.1,
    F.surjective.denseRange.comp X.smooth.2.1 F.continuous,X.unitary.u,
    X.unitary.continuous,?_⟩,F,X.coord,X.smooth,fun _ => rfl⟩
  intro g s
  let t := X.rep g (D.proj s)
  refine ⟨t.val,fun x => ?_,?_⟩
  · have h := X.translates g (D.proj s) x
    rw [hb] at h
    refine h.trans (congrArg (a.act g x) ?_)
    change e.symbol _ 0 ((D.proj s).val.val _) = _
    rw [hr,hs]
    rfl
  · change X.unitary.u g (i s) = i t.val
    rw [eq,eq,proj_val,← X.equivEmbed]
end IndexGeometry.GEO12.Equivariant
