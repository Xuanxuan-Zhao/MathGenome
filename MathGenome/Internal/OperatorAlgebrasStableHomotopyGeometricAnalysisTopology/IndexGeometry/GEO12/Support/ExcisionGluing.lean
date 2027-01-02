import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ExcisionGluing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD01_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalTriple
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ForgetBundle

noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.RelativeKSpec IndexGeometry.TOP05.BundleKSpec
open scoped unitInterval Manifold ContDiff Topology
namespace IndexGeometry.GEO12.Excision
open D01_02 SymbolSpec LocalTripleSpec Psi Psi.Summand
open Support.SymbolTriples.Perturb Support.SymbolTriples.Base
open LocalTriple.MatrixModel
set_option maxHeartbeats 1400000

variable {U M N : Manifold} {C : SymbolSpec.Model M} {D : SymbolSpec.Model N}
  [TopologicalSpace (Covectors U)] [T2Space (Covectors U)] [LocallyCompactSpace (Covectors U)]
  {B : Ambient M C} {i : Inclusion U M} {z : compactSupport 0 (Covectors U)}

namespace First
variable (p : First B i z)

lemma bij (x : M) (hx : x ∉ p.a.K) : Function.Bijective (p.b x) := by
  let q := Support.SymbolTriples.zero C x
  have h : πd C q ∈ p.a.Kᶜ := hx
  let e := ((p.l.iso x).symm.trans (p.H.e (⟨q,Or.inr h⟩,1))).trans (p.r.iso x)
  have he : ⇑(p.b x) = ⇑e := by
    funext w
    obtain ⟨v,rfl⟩ := (p.l.iso x).surjective w
    exact (p.exterior q h v).trans (congrArg (fun t =>
      p.r.iso x (p.H.e (⟨q,Or.inr h⟩,1) t)) ((p.l.iso x).symm_apply_apply v).symm)
  rw [he]
  exact e.bijective

lemma rays (x : M) (ξ : Cotangent M x) (hn : ξ ≠ 0) (t : ℝ) (ht : 0 < t) :
    p.sym x (t • ξ) = p.sym x ξ := by
  have h := D01_01.Radial.principal_zero p.leading x ξ hn t ht
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  have e := DFunLike.congr_fun h v.val
  change (p.sym x _ (p.S.project x v.val)).val = (p.sym x _ (p.S.project x v.val)).val at e
  rwa [LocalTriple.project_fixed] at e

def mult (x : M) : p.a.E.Fiber x →ₗ[ℂ] V p.a.n :=
  (p.r.iso x).symm.toLinearMap.comp ((p.b x).comp (p.l.iso x).toLinearMap)

lemma mult_bij (x : M) (hx : x ∉ p.a.K) : Function.Bijective (p.mult x) :=
  (p.r.iso x).symm.bijective.comp ((p.bij x hx).comp (p.l.iso x).bijective)

open Classical in
def inv (x : M) : V p.a.n →ₗ[ℂ] p.a.E.Fiber x :=
  if h : x ∉ p.a.K then (LinearEquiv.ofBijective (p.mult x) (p.mult_bij x h)).symm.toLinearMap
  else 0

lemma left (x : M) (hx : x ∉ p.a.K) (v) : p.inv x (p.mult x v) = v := by
  rw [inv,dite_eq_left hx]
  exact (LinearEquiv.ofBijective _ (p.mult_bij x hx)).symm_apply_apply v

lemma right (x : M) (hx : x ∉ p.a.K) (v) : p.mult x (p.inv x v) = v := by
  rw [inv,dite_eq_left hx]
  exact (LinearEquiv.ofBijective _ (p.mult_bij x hx)).apply_symm_apply v
end First

lemma smoothChart {E : SymbolSpec.B M} {S : Psi.Summand M} (l : Coordinates E S)
    (s : S.sections) (k) : ScalarOn M Set.univ (fun x => l.chart x (s.val.val x) k) := by
  apply contMDiffOn_univ.mpr
  intro a
  have hc (j) : ScalarOn M (S.B.patch a) (fun x => S.B.coord a x (s.val.val x) j) :=
    ContMDiffOn.mono (s.val.property a j) (fun _ h => ⟨trivial,h⟩)
  have hs := Forget.Proof.smoothEval _ hc (fun x => (LinearMap.proj k).comp
    ((l.chart x).toLinearMap.comp (S.B.coord a x).symm.toLinearMap)) (fun v => l.regular a v k)
  apply (hs.contMDiffAt ((S.B.opened a).mem_nhds (S.B.covers a))).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun x =>
    congrArg (fun w => l.chart x w k) ((S.B.coord a x).symm_apply_apply _).symm

namespace First
variable (p : First B i z)

lemma smoothMult (v : Vec p.l.P) (k) :
    ScalarOn M Set.univ (fun x => p.mult x (p.l.P.r x v) k) := by
  let s : p.S.sections := p.S.proj ⟨fun x => (p.l.chart x).symm v,fun a j =>
    ContMDiffOn.mono (p.l.inverse a v j) Set.inter_subset_right⟩
  have h := Forget.Proof.smoothEval _ (smoothChart p.r (p.P s))
    (fun x => (LinearMap.proj k).comp (p.r.P.r x)) (fun w => p.inverseFrame w k)
  apply h.congr
  intro x _
  have hs : s.val.val x = (p.l.iso x (p.l.P.r x v)).val := by
    have e := p.l.proj x ((p.l.chart x).symm v)
    rw [LinearEquiv.apply_symm_apply] at e
    rw [e]
    exact p.S.point _ _
  change _ = p.r.P.r x (p.r.chart x ((p.P s).val.val x)) k
  rw [p.multiply,hs,LocalTriple.project_fixed]
  let w := p.b x (p.l.iso x (p.l.P.r x v))
  have hw : p.r.chart x w.val = p.r.P.i x ((p.r.iso x).symm w) := by
    rw [← p.r.incl,LinearEquiv.apply_symm_apply]
  change _ = p.r.P.r x (p.r.chart x w.val) k
  rw [hw,p.r.P.left]
  rfl

def mat (x : M) : Vec p.l.P →L[ℂ] V p.a.n :=
  ((p.mult x).comp (p.l.P.r x)).toContinuousLinearMap

lemma smoothInv (v : V p.a.n) (y : M) (hy : y ∉ p.a.K) :
    ContMDiffAt M.model 𝓘(ℝ,Vec p.l.P) ∞ (fun x => p.l.P.i x (p.inv x v)) y := by
  let P := p.l.P
  let Q := LocalTriple.standard M p.a.n
  have h : Sm p.mat := assemble P Q _ p.smoothMult
  let R : Mat Q P := ((P.i y).comp (p.inv y)).toContinuousLinearMap
  let T : Mat P Q →ₗ[ℝ] Mat P P := {
    toFun t := R.comp t
    map_add' := by intro t r; ext w : 1; exact map_add R (t w) (r w)
    map_smul' := by intro k t; ext w : 1; exact map_smul (R.restrictScalars ℝ) k (t w) }
  let K : M → Mat P P := fun x => 1 - proj P x + T (p.mat x)
  have ck : Sm K := (contMDiff_const.sub (smooth_proj P)).add
    (T.toContinuousLinearMap.contMDiff.comp h)
  have ky : K y = 1 := by
    ext w : 1
    change w - P.i y (P.r y w) + P.i y (p.inv y (p.mult y (P.r y w))) = w
    rw [p.left y hy,sub_add_cancel]
  have ci : ContDiffAt ℝ ∞ Ring.inverse (K y) := by
    rw [ky]
    exact contDiffAt_ringInverse ℝ (1 : (Mat P P)ˣ)
  let J : Mat P P →ₗ[ℝ] Vec P := {
    toFun t := t (R v)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  apply (J.toContinuousLinearMap.contMDiff.contMDiffAt.comp y
    (ci.comp_contMDiffAt (ck y))).congr_of_eventuallyEq
  filter_upwards [ck.continuous.continuousAt.eventually
    (Units.isOpen.eventually_mem (show IsUnit (K y) by rw [ky]; exact isUnit_one)),
    p.a.compact.isClosed.isOpen_compl.mem_nhds hy] with x hx hx'
  let w := P.i x (p.inv x v)
  have e : K x w = R v := by
    change w - P.i x (P.r x (P.i x (p.inv x v))) +
      R (p.mult x (P.r x (P.i x (p.inv x v)))) = _
    rw [P.left,p.right x hx']
    rw [show P.i x (p.inv x v) = w from rfl,sub_self,zero_add]
  change w = Ring.inverse (K x) (R v)
  rw [← e]
  exact congrArg (fun t : Mat P P => t w) (Ring.inverse_mul_cancel _ hx).symm
end First

/-- The inner cutoff β is one near the core. Its support lies where the outer cutoff α is one. -/
structure Collar (p : First B i z) where
  α : M → ℝ
  β : M → ℝ
  sa : Sm α
  sb : Sm β
  one : ∀ x ∈ p.a.K, ∀ᶠ y in 𝓝 x, β y = 1
  nested : ∀ x, β x ≠ 0 → α x = 1
  L : Set M
  compact : IsCompact L
  sub : L ⊆ Set.range i.f
  away : ∀ x ∉ L, α x = 0

namespace Collar
variable {p : First B i z}

lemma existsCollar (p : First B i z) (hm : Closed M) : Nonempty (Collar p) := by
  let := hm.1
  obtain ⟨K,b,hk,_,hs,hb,_,hb1,hb0⟩ :=
    LocalTriple.buffer p.compact i.embedding.isOpen_range p.inside
  obtain ⟨L,a,hl,_,hu,ha,_,ha1,ha0⟩ :=
    LocalTriple.buffer hk i.embedding.isOpen_range hs
  exact ⟨⟨a,b,contMDiffOn_univ.mp ha,contMDiffOn_univ.mp hb,
    fun x h => Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp (p.core h)) hb1,
    fun x h => ha1 x (Classical.byContradiction fun hn => h (hb0 x hn)),L,hl,hu,ha0⟩⟩

variable (c : Collar p)
open Gluing Gluing.Descent

abbrev size (p : First B i z) := p.a.n + p.l.P.n

/-- The first block carries multiplication. The second retains the domain in the core. -/
def enc (x : M) : p.a.E.Fiber x →ₗ[ℂ] V (size p) :=
  (concat p.a.n p.l.P.n).toLinearEquiv.toLinearMap.comp
    ((p.mult x).prod ((c.α x : ℂ) • p.l.P.i x))

def dec (x : M) : V (size p) →ₗ[ℂ] p.a.E.Fiber x :=
  ((1 - c.β x : ℂ) • (p.inv x).comp (LinearMap.fst ℂ _ _) +
    (c.β x : ℂ) • (p.l.P.r x).comp (LinearMap.snd ℂ _ _)).comp
      (concat p.a.n p.l.P.n).symm.toLinearEquiv.toLinearMap

lemma split (x : M) (v) : c.dec x (c.enc x v) = v := by
  let e := concat p.a.n p.l.P.n
  let w := (p.mult x v,(c.α x : ℂ) • p.l.P.i x v)
  change (1 - c.β x : ℂ) • p.inv x (e.symm (e w)).1 +
    (c.β x : ℂ) • p.l.P.r x (e.symm (e w)).2 = _
  rw [e.symm_apply_apply]
  dsimp only [w]
  by_cases h : x ∈ p.a.K
  · have hb := (c.one x h).self_of_nhds
    rw [c.nested x (by rw [hb]; exact one_ne_zero),hb]
    simp [p.l.P.left]
  rw [p.left x h]
  by_cases hb : c.β x = 0
  · simp [hb]
  rw [c.nested x hb,Complex.ofReal_one,one_smul,p.l.P.left,sub_smul,one_smul,sub_add_cancel]

lemma first (x : M) (v) : baseOut p.a.n p.l.P.n (c.enc x v) = p.mult x v :=
  congrArg Prod.fst ((concat p.a.n p.l.P.n).symm_apply_apply
    (p.mult x v,(c.α x : ℂ) • p.l.P.i x v))

def projection (x : M) := (c.enc x).comp (c.dec x)

lemma far (x : M) (hx : x ∉ c.L) (v) :
    c.projection x v = baseIn p.a.n p.l.P.n (baseOut p.a.n p.l.P.n v) := by
  have ha := c.away x hx
  have hb : c.β x = 0 := by
    by_contra h
    exact zero_ne_one (ha.symm.trans (c.nested x h))
  have hk : x ∉ p.a.K := fun h => zero_ne_one (hb.symm.trans (c.one x h).self_of_nhds)
  let e := concat p.a.n p.l.P.n
  have d : c.dec x v = p.inv x (e.symm v).1 := by
    change (1 - c.β x : ℂ) • p.inv x (e.symm v).1 +
      (c.β x : ℂ) • p.l.P.r x (e.symm v).2 = _
    simp [hb]
  change e (p.mult x (c.dec x v),(c.α x : ℂ) • p.l.P.i x (c.dec x v)) = e ((e.symm v).1,0)
  rw [d,p.right x hk,ha,Complex.ofReal_zero,zero_smul]

lemma encSmooth (v : Vec p.l.P) : Sm (fun x => c.enc x (p.l.P.r x v)) := by
  have h : Sm (fun x => p.mult x (p.l.P.r x v)) :=
    contMDiff_pi_module_iff.mpr fun k => contMDiffOn_univ.mp (p.smoothMult v k)
  have g : Sm (fun x => p.l.P.i x (p.l.P.r x v)) :=
    contMDiff_pi_module_iff.mpr fun k => contMDiffOn_univ.mp (p.l.P.regular v k)
  let e := (concat p.a.n p.l.P.n).toContinuousLinearMap.restrictScalars ℝ
  apply (e.contMDiff.comp (h.prodMk_space (c.sa.smul g))).congr
  intro x
  exact congrArg (fun w => e (p.mult x (p.l.P.r x v),w)) (Complex.coe_smul _ _)

lemma decSmooth (v : V (size p)) : Sm (fun x => p.l.P.i x (c.dec x v)) := by
  let w := (concat p.a.n p.l.P.n).symm v
  have h : Sm (fun x => (1 - c.β x) • p.l.P.i x (p.inv x w.1)) := by
    intro x
    by_cases hx : x ∈ p.a.K
    · apply (contMDiffAt_const (c := (0 : Vec p.l.P))).congr_of_eventuallyEq
      filter_upwards [c.one x hx] with y hy
      rw [hy,sub_self,zero_smul]
    exact (contMDiffAt_const.sub (c.sb x)).smul (p.smoothInv w.1 x hx)
  have g : Sm (fun x => p.l.P.i x (p.l.P.r x w.2)) :=
    contMDiff_pi_module_iff.mpr fun k => contMDiffOn_univ.mp (p.l.P.regular w.2 k)
  apply (h.add (c.sb.smul g)).congr
  intro x
  change p.l.P.i x ((1 - c.β x : ℂ) • p.inv x w.1 + (c.β x : ℂ) • p.l.P.r x w.2) = _
  rw [map_add,map_smul,map_smul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.coe_smul,Complex.coe_smul]
  rfl

lemma smooth (v : V (size p)) : Sm (fun x => c.projection x v) := by
  apply contMDiff_pi_module_iff.mpr
  intro k
  apply contMDiffOn_univ.mp
  have h := Forget.Proof.smoothEval _ (fun l => contMDiffOn_univ.mpr
    (contMDiff_pi_module_iff.mp (c.decSmooth v) l))
    (fun x => (LinearMap.proj k).comp ((c.enc x).comp (p.l.P.r x)))
    (fun w => contMDiffOn_univ.mpr (contMDiff_pi_module_iff.mp (c.encSmooth w) k))
  apply h.congr
  intro x _
  change _ = c.enc x (p.l.P.r x (p.l.P.i x (c.dec x v))) k
  rw [p.l.P.left]
  rfl

variable (j : Inclusion U N)
/-- Extend the projection, which is constant off a compact subset of the overlap. -/
def moved : N → V (size p) →ₗ[ℂ] V (size p) :=
  Function.extend j.f (c.projection ∘ i.f)
    (fun _ => (baseIn p.a.n p.l.P.n).comp (baseOut p.a.n p.l.P.n))

lemma onImage (x : U) : c.moved j (j.f x) = c.projection (i.f x) :=
  j.embedding.injective.extend_apply _ _ x

lemma offImage (y : N) (hy : y ∉ Set.range j.f) :
    c.moved j y = (baseIn p.a.n p.l.P.n).comp (baseOut p.a.n p.l.P.n) :=
  Function.extend_apply' _ _ y hy

lemma idem (y : N) (v) : c.moved j y (c.moved j y v) = c.moved j y v := by
  by_cases h : y ∈ Set.range j.f
  · obtain ⟨x,rfl⟩ := h
    simp only [onImage,projection,LinearMap.comp_apply,split]
  simp only [offImage _ _ _ h,LinearMap.comp_apply,base_left]

lemma movedSmooth (hj : InverseSmooth j) (v : V (size p)) :
    Sm (fun y => c.moved j y v) := by
  intro y
  by_cases h : y ∈ Set.range j.f
  · obtain ⟨x,rfl⟩ := h
    let _ : Nonempty U := ⟨x⟩
    let g := Function.invFun j.f
    have hg : Function.LeftInverse g j.f := Function.leftInverse_invFun j.embedding.injective
    have a : Sm (fun t => c.projection (i.f t) v) := (c.smooth v).comp i.smooth
    apply ((a (g (j.f x))).comp _ (hj hg x)).congr_of_eventuallyEq
    filter_upwards [j.embedding.isOpen_range.mem_nhds (Set.mem_range_self x)] with t ht
    obtain ⟨u,rfl⟩ := ht
    simp only [onImage,Function.comp_apply,hg u]
  have hc : IsCompact (i.f ⁻¹' c.L) := by
    rw [i.embedding.isEmbedding.isCompact_iff,Set.image_preimage_eq_of_subset c.sub]
    exact c.compact
  have hn : y ∉ j.f '' (i.f ⁻¹' c.L) := fun e => h (Set.image_subset_range _ _ e)
  apply (contMDiffAt_const (c := baseIn p.a.n p.l.P.n (baseOut p.a.n p.l.P.n v))).congr_of_eventuallyEq
  filter_upwards [(hc.image j.embedding.continuous).isClosed.isOpen_compl.mem_nhds hn] with t ht
  by_cases e : t ∈ Set.range j.f
  · obtain ⟨u,rfl⟩ := e
    rw [onImage]
    exact c.far _ (fun hu => ht ⟨u,hu,rfl⟩) v
  rw [offImage _ _ _ e]
  rfl

lemma realize (hj : InverseSmooth j) :
    ∃ (E : SymbolSpec.B N) (P : SymbolSpec.Summand E) (e : Vec P ≃ₗ[ℂ] V (size p)),
      (∀ y v, e (P.i y (P.r y (e.symm v))) = c.moved j y v) := by
  let f := fun y => projOf (c.moved j y) (c.idem j y)
  have cf : Continuous f := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro k l
    exact (continuous_apply k).comp (c.movedSmooth j hj (Pi.single l 1)).continuous
  obtain ⟨E,A,hA⟩ := image (⟨f,cf⟩ : C(N,Proj (size p)))
  have h (y : N) (v) : A.i y (A.p y v) = c.moved j y v :=
    (hA y v).trans (projOf_eval _ (c.idem j y) v)
  let P : SymbolSpec.Summand E := {
    n := size p
    i := A.i
    r := A.p
    left := A.left
    embed := A.ci _ (Transport.proj_cont E) E.vector (Transport.taut E)
    retract := A.cp _ continuous_fst Prod.snd continuous_snd
    regular := by
      intro v k
      exact (contMDiffOn_univ.mpr
        (contMDiff_pi_module_iff.mp (c.movedSmooth j hj v) k)).congr
          (fun y _ => congrFun (h y v) k) }
  exact ⟨E,P,LinearEquiv.refl _ _,h⟩
end Collar

section Pair
variable {E : SymbolSpec.B M} {F : SymbolSpec.B N}
  {S : Psi.Summand M} {T : Psi.Summand N} {j : Inclusion U N}
  (l : Coordinates E S) (r : Coordinates F T)

def Tests (i : Inclusion U M) (j : Inclusion U N)
    (f : ∀ x, E.Fiber (i.f x) →ₗ[ℂ] F.Fiber (j.f x)) :=
  ∀ v, Sm (fun x => r.P.i (j.f x) (f x (l.P.r (i.f x) v)))

variable {l r}
lemma Tests.along {f : ∀ x, E.Fiber (i.f x) →ₗ[ℂ] F.Fiber (j.f x)}
    (h : Tests l r i j f) : Along (single E) (single F) (base i) (base j) (fun x => f x) := by
  intro Z _ q v hv
  let A (x : U) := ((r.P.i _).comp ((f x).comp (l.P.r _))).toContinuousLinearMap
  have ha : Continuous A := continuous_clm_apply.mpr fun w => (h w).continuous
  have cv : Continuous (fun t => l.P.i (i.f (q t)) (v t)) := l.P.embed.comp hv
  apply (r.P.retract.comp (((base j).comp q).continuous.prodMk
    ((ha.comp q.continuous).clm_apply cv))).congr
  intro t
  change F.point _ (r.P.r _ (r.P.i _ (f (q t) (l.P.r _ (l.P.i _ (v t))))) ) = _
  erw [l.P.left,r.P.left]

def convertMap (l : Coordinates E S) (r : Coordinates F T)
    (i : Inclusion U M) (j : Inclusion U N)
    (f : ∀ x, E.Fiber (i.f x) →ₗ[ℂ] F.Fiber (j.f x)) (x : U) :
    S.fiber (i.f x) →ₗ[ℂ] T.fiber (j.f x) :=
  (r.iso _).toLinearMap.comp ((f x).comp (l.iso _).symm.toLinearMap)

lemma Tests.regular {f : ∀ x, E.Fiber (i.f x) →ₗ[ℂ] F.Fiber (j.f x)}
    (h : Tests l r i j f) : Excision.Regular i j S T (convertMap l r i j f) := by
  intro a b v k
  let W := Set.univ ∩ (i.f ⁻¹' S.B.patch a ∩ j.f ⁻¹' T.B.patch b)
  let w x := l.chart (i.f x) ((S.B.coord a (i.f x)).symm v)
  have hw (t) : ScalarOn U W (fun x => w x t) :=
    (l.regular a v t).comp i.smooth.contMDiffOn (fun _ hx => hx.2.1)
  let m x := (r.P.i _).comp ((f x).comp (l.P.r _))
  have hm (t) : ScalarOn U W (fun x => m x (w x) t) :=
    Forget.Proof.smoothEval w hw (fun x => (LinearMap.proj t).comp (m x))
      (fun u => (contMDiff_pi_module_iff.mp (h u) t).contMDiffOn)
  let d x := (LinearMap.proj k).comp ((T.B.coord b (j.f x)).toLinearMap.comp
    (r.chart (j.f x)).symm.toLinearMap)
  have hd (u) : ScalarOn U W (fun x => d x u) :=
    (r.inverse b u k).comp j.smooth.contMDiffOn (fun _ hx => hx.2.2)
  apply (Forget.Proof.smoothEval _ hm d hd).congr
  intro x _
  let y := (S.B.coord a (i.f x)).symm v
  change T.B.coord b _ (r.iso _ (f x ((l.iso _).symm (S.project _ y)))).val k =
    T.B.coord b _ ((r.chart _).symm (r.P.i _ (f x (l.P.r _ (l.chart _ y))))) k
  rw [← l.proj,LinearEquiv.symm_apply_apply,← r.incl,LinearEquiv.symm_apply_apply]

def makePair (l : Coordinates E S) (r : Coordinates F T)
    (i : Inclusion U M) (j : Inclusion U N)
    (e : ∀ x, E.Fiber (i.f x) ≃ₗ[ℂ] F.Fiber (j.f x))
    (h : Tests l r i j (fun x => (e x).toLinearMap))
    (g : Tests r l j i (fun x => (e x).symm.toLinearMap)) :
    FiberPair i j l r where
  f := convertMap l r i j (fun x => (e x).toLinearMap)
  g := convertMap r l j i (fun x => (e x).symm.toLinearMap)
  fg := by intro x v; simp [convertMap]
  gf := by intro x v; simp [convertMap]
  forward := h.regular
  backward := g.regular
  top := ⟨e,h.along,g.along⟩
  compat := by intro x v; simp [convertMap]; rfl
end Pair

open Gluing.Descent
structure Realized {p : First B i z} (c : Collar p) (j : Inclusion U N) where
  E : SymbolSpec.B N
  P : SymbolSpec.Summand E
  e : Vec P ≃ₗ[ℂ] V (Collar.size p)
  eq : ∀ y v, e (P.i y (P.r y (e.symm v))) = c.moved j y v

namespace Realized
variable {p : First B i z} {c : Collar p} {j : Inclusion U N} (a : Realized c j)

def emb (y : N) := a.e.toLinearMap.comp (a.P.i y)
def ret (y : N) := (a.P.r y).comp a.e.symm.toLinearMap
lemma retract (y : N) (v) : a.ret y (a.emb y v) = v := by
  simp [ret,emb,a.P.left]
lemma proj_eq (y : N) (v) : a.emb y (a.ret y v) = c.moved j y v := a.eq y v
lemma fix (y : N) (v) : c.moved j y (a.emb y v) = a.emb y v := by
  rw [← a.proj_eq,a.retract]

def equiv (x : U) : p.a.E.Fiber (i.f x) ≃ₗ[ℂ] a.E.Fiber (j.f x) where
  __ := (a.ret _).comp (c.enc _)
  invFun v := c.dec _ (a.emb _ v)
  left_inv := by
    intro v
    change c.dec _ (a.emb _ (a.ret _ (c.enc _ v))) = _
    rw [a.proj_eq,c.onImage]
    simp only [Collar.projection,LinearMap.comp_apply,c.split]
  right_inv := by
    intro v
    change a.ret _ (c.projection (i.f x) (a.emb _ v)) = _
    rw [← c.onImage j x,a.fix,a.retract]

lemma equiv_apply (x : U) (v) : a.emb _ (a.equiv x v) = c.enc _ v := by
  change a.emb _ (a.ret _ (c.enc _ v)) = _
  rw [a.proj_eq,c.onImage]
  exact congrArg (c.enc _) (c.split _ v)

abbrev l := coordinates a.P
abbrev standard (p : First B i z) (N : Manifold) := LocalTriple.standard N p.a.n
abbrev r (p : First B i z) (N : Manifold) := coordinates (standard p N)

def domain : FiberPair i j p.l a.l := makePair _ _ _ _ a.equiv (by
  intro v
  let L := a.e.symm.toLinearMap.toContinuousLinearMap.restrictScalars ℝ
  apply (L.contMDiff.comp ((c.encSmooth v).comp i.smooth)).congr
  intro x
  apply a.e.injective
  exact (a.equiv_apply x _).trans (a.e.apply_symm_apply _).symm) (by
  intro v
  apply ((c.decSmooth (a.e v)).comp i.smooth).congr
  intro x
  change p.l.P.i _ (c.dec _ (a.emb _ (a.P.r _ v))) = p.l.P.i _ (c.dec _ (a.e v))
  have hh : a.emb (j.f x) (a.P.r _ v) = c.projection (i.f x) (a.e v) := by
    rw [← c.onImage j x,← a.proj_eq]
    exact congrArg (fun w => a.emb (j.f x) (a.P.r _ w)) (a.e.symm_apply_apply v).symm
  rw [hh,Collar.projection,LinearMap.comp_apply,c.split])

def target (p : First B i z) (j : Inclusion U N) : FiberPair i j p.r (r p N) :=
  makePair _ _ _ _ (fun _ => LinearEquiv.refl ℂ (V p.a.n))
    (by
      intro v
      have h : Sm (fun (x : M) (k : Fin p.a.n) => p.r.P.r x v k) :=
        contMDiff_pi_module_iff.mpr fun k => contMDiffOn_univ.mp (p.inverseFrame v k)
      exact h.comp i.smooth)
    (fun v => (show Sm (fun x => p.r.P.i x v) from contMDiff_pi_module_iff.mpr
      fun k => contMDiffOn_univ.mp (p.frame v k)).comp i.smooth)

abbrev S' := imageBundle a.P
abbrev T' (p : First B i z) (N : Manifold) := imageBundle (standard p N)
def first : Vec a.P →L[ℂ] V p.a.n :=
  ((baseOut p.a.n p.l.P.n).comp a.e.toLinearMap).toContinuousLinearMap
def b (x : N) : a.S'.fiber x →ₗ[ℂ] (T' p N).fiber x :=
  ((T' p N).project x).comp (a.first.toLinearMap.comp (a.S'.fiber x).subtype)

def op : a.S'.Op (T' p N) :=
  compress _ _ (multiplication (fun _ => a.first) contMDiff_const).act

lemma op_value (s : a.S'.sections) (x : N) :
    (a.op s).val.val x = (a.b x (a.S'.project x (s.val.val x))).val := by
  have e : a.S'.p x (s.val.val x) = s.val.val x := by
    rw [← a.S'.point]
    exact congrArg (fun y => y.val x) (show a.S'.e.act s.val = s.val from sub_eq_zero.mp s.property)
  let A := multiplication (M := N) (fun _ => a.first) contMDiff_const
  refine ((T' p N).point (A.act s.val) x).trans ?_
  change (T' p N).p x (a.first (s.val.val x)) =
    (T' p N).p x (a.first (a.S'.p x (s.val.val x)))
  rw [e]

lemma principal (hn : Closed N) : Principal 0 a.op (fun x _ => a.b x) := by
  let A := multiplication (M := N) (fun _ => a.first) contMDiff_const
  have h := LocalCalculus.imageDifferential hn a.S' (T' p N) A
  rw [Nat.cast_zero] at h
  have e : A.symbol = fun x (_ : Cotangent N x) => a.first.toLinearMap :=
    funext fun x => funext fun ξ => multiplication_symbol _ _ x ξ
  erw [e] at h
  exact h

def out (y : N) := (baseOut p.a.n p.l.P.n).comp (a.emb y)

lemma b_apply (y : N) (v) : a.b y (a.l.iso y v) = (r p N).iso y (a.out y v) := by
  change (T' p N).project y (a.first (((coordinates a.P).iso y v).val)) = _
  rw [LocalTriple.Construction.incl]
  rfl

lemma mult_eq (x : U) (v) :
    a.b (j.f x) (a.domain.f x v) = (target p j).f x (p.b _ v) := by
  obtain ⟨w,rfl⟩ := (p.l.iso _).surjective v
  rw [a.domain.compat]
  erw [a.b_apply]
  change (r p N).iso _ (baseOut p.a.n p.l.P.n (a.emb _ (a.equiv x w))) = _
  rw [a.equiv_apply,c.first]
  exact ((target p j).compat x (p.mult _ w)).symm.trans
    (congrArg ((target p j).f x) ((p.r.iso _).apply_symm_apply _))

lemma out_bij (y : N) (hy : y ∉ core p j) : Function.Bijective (a.out y) := by
  by_cases h : y ∈ Set.range j.f
  · obtain ⟨x,rfl⟩ := h
    have hk : i.f x ∉ p.a.K := fun e => hy ⟨x,e,rfl⟩
    have e : ⇑(a.out (j.f x)) = p.mult (i.f x) ∘ (a.equiv x).symm := by
      funext v
      obtain ⟨w,rfl⟩ := (a.equiv x).surjective v
      simp only [out,LinearMap.comp_apply,a.equiv_apply,c.first,Function.comp_apply,
        LinearEquiv.symm_apply_apply]
    rw [e]
    exact (p.mult_bij _ hk).comp (a.equiv x).symm.bijective
  let g := fun v => a.ret y (baseIn p.a.n p.l.P.n v)
  have l : Function.LeftInverse g (a.out y) := by
    intro v
    have e := a.fix y v
    rw [c.offImage j y h] at e
    exact (congrArg (a.ret y) e).trans (a.retract y v)
  have t : Function.RightInverse g (a.out y) := by
    intro v
    simp only [g,out,LinearMap.comp_apply,a.proj_eq,c.offImage j y h,base_left]
  exact ⟨l.injective,t.surjective⟩

lemma invertible (y : N) (hy : y ∉ core p j) : Function.Bijective (a.b y) := by
  have e : ⇑(a.b y) = (r p N).iso y ∘ a.out y ∘ (a.l.iso y).symm := by
    funext v
    obtain ⟨w,rfl⟩ := (a.l.iso y).surjective v
    change _ = (r p N).iso y (a.out y ((a.l.iso y).symm (a.l.iso y w)))
    rw [LinearEquiv.symm_apply_apply,a.b_apply]
  rw [e]
  exact ((r p N).iso y).bijective.comp ((a.out_bij y hy).comp (a.l.iso y).symm.bijective)
end Realized

section Top
variable {Z : Type} [TopologicalSpace Z] {E : SymbolSpec.B N} {n : ℕ}
  (P : SymbolSpec.Summand E) (x : C(Z,N)) (f : ∀ t, E.Fiber (x t) →ₗ[ℂ] V n)
  (hf : ∀ t, Function.Bijective (f t))
  (hc : ∀ v, Continuous (fun t => f t (P.r (x t) v)))

include hc hf in
lemma contInverse (v : V n) :
    Continuous (fun t => P.i (x t) ((LinearEquiv.ofBijective (f t) (hf t)).symm v)) := by
  let g t := (LinearEquiv.ofBijective (f t) (hf t)).symm
  let A := fun t => ((f t).comp (P.r (x t))).toContinuousLinearMap
  have ca : Continuous A := continuous_clm_apply.mpr hc
  apply continuous_iff_continuousAt.mpr
  intro t
  let R := ((P.i (x t)).comp (g t).toLinearMap).toContinuousLinearMap
  let K : Z → Mat P P := fun s => 1 - proj P (x s) + R.comp (A s)
  have ck : Continuous K := (continuous_const.sub
    ((smooth_proj P).continuous.comp x.continuous)).add (continuous_const.clm_comp ca)
  have kt : K t = 1 := by
    ext w : 1
    change w - P.i _ (P.r _ w) + P.i (x t) (g t (f t (P.r _ w))) = w
    rw [show g t (f t (P.r _ w)) = P.r (x t) w from
      (LinearEquiv.ofBijective _ (hf t)).symm_apply_apply _,sub_add_cancel]
  have u : IsUnit (K t) := kt.symm ▸ isUnit_one
  have ci : ContinuousAt Ring.inverse (K t) := NormedRing.inverse_continuousAt u.unit
  apply ((ci.comp ck.continuousAt).clm_apply (continuousAt_const (y := R v))).congr
  filter_upwards [ck.continuousAt.eventually (Units.isOpen.eventually_mem u)] with s hs
  let w := P.i (x s) (g s v)
  have e : K s w = R v := by
    change w - P.i _ (P.r _ (P.i _ (g s v))) + R (f s (P.r _ (P.i _ (g s v)))) = _
    rw [P.left,show f s (g s v) = v from (LinearEquiv.ofBijective _ (hf s)).apply_symm_apply _,
      show P.i (x s) (g s v) = w from rfl,sub_self,zero_add]
  change Ring.inverse (K s) (R v) = w
  rw [← e]
  exact congrArg (fun m : Mat P P => m w) (Ring.inverse_mul_cancel _ hs)

include hc hf in
def identify (hc : ∀ v, Continuous (fun t => f t (P.r (x t) v))) : Identification (single E) (single (LocalTripleSpec.trivial N n)) x x where
  e t := LinearEquiv.ofBijective _ (hf t)
  cont := by
    intro T _ b v hv
    let A := fun t => ((f t).comp (P.r (x t))).toContinuousLinearMap
    have ca : Continuous A := continuous_clm_apply.mpr hc
    have cv : Continuous (fun t => P.i (x (b t)) (v t)) := P.embed.comp hv
    apply (BundleGroup.trivialGood n _ (x.comp b).continuous _).mpr
    apply ((ca.comp b.continuous).clm_apply cv).congr
    intro t
    exact congrArg (f _) (P.left _ _)
  back := by
    intro T _ b v hv
    let A := fun t => ((P.i (x t)).comp
      (LinearEquiv.ofBijective _ (hf t)).symm.toLinearMap).toContinuousLinearMap
    have ca : Continuous A := continuous_clm_apply.mpr (contInverse P x f hf hc)
    have cv := (BundleGroup.trivialGood n _ (x.comp b).continuous v).mp hv
    apply (P.retract.comp ((x.comp b).continuous.prodMk
      ((ca.comp b.continuous).clm_apply cv))).congr
    intro t
    exact congrArg (E.point _) (P.left _ _)
end Top

def pushEquiv (i : Inclusion U M) (x : U) : Cotangent U x ≃ₗ[ℝ] Cotangent M (i.f x) :=
  (LinearEquiv.ofBijective (mfderiv U.model M.model i.f x).toLinearMap
    (i.regular x)).symm.dualMap

lemma push_ne (i : Inclusion U M) (x : U) {ξ : Cotangent U x} (h : ξ ≠ 0) :
    push i x ξ ≠ 0 := fun e => h ((pushEquiv i x).injective (e.trans (map_zero _).symm))

lemma extendDependent {X Y : Type} (j : X → Y) (hj : Function.Injective j)
    (F : Y → Type) (s : ∀ x, F (j x)) (b : ∀ y, F y) :
    ∃ f : ∀ y, F y, (∀ x, f (j x) = s x) ∧ ∀ y ∉ Set.range j, f y = b y := by
  classical
  let f := fun y => if h : y ∈ Set.range j then Eq.ndrec (motive := F) (s h.choose) h.choose_spec
    else b y
  refine ⟨f,fun x => ?_,fun y hy => dite_eq_right hy⟩
  let h : j x ∈ Set.range j := ⟨x,rfl⟩
  dsimp only [f]
  rw [dite_eq_left h]
  have aux (u : X) (e : j u = j x) : Eq.ndrec (motive := F) (s u) e = s x := by
    obtain rfl := hj e
    rfl
  exact aux _ _

namespace Realized
variable {p : First B i z} {c : Collar p} {j : Inclusion U N} (a : Realized c j)

def localSym (x : U) (ξ : Cotangent U x) : a.E.Fiber (j.f x) →ₗ[ℂ] V p.a.n :=
  (p.r.iso (i.f x)).symm.toLinearMap.comp ((p.sym _ (push i x ξ)).comp
    ((p.l.iso _).toLinearMap.comp (a.equiv x).symm.toLinearMap))

abbrev Field := ∀ y : N, Cotangent N y → a.E.Fiber y →ₗ[ℂ] V p.a.n

lemma fieldExists : ∃ s : a.Field,
    (∀ x ξ, s (j.f x) (push j x ξ) = a.localSym x ξ) ∧
    (∀ y ∉ core p j, ∀ η, η ≠ 0 → s y η = a.out y) ∧
    ∀ y η, η ≠ 0 → Function.Bijective (s y η) := by
  obtain ⟨s,hs,ho⟩ := extendDependent j.f j.embedding.injective
    (fun y => Cotangent N y → a.E.Fiber y →ₗ[ℂ] V p.a.n)
    (fun x η => a.localSym x ((pushEquiv j x).symm η)) (fun y _ => a.out y)
  have he (x) (ξ : Cotangent U x) : s (j.f x) (push j x ξ) = a.localSym x ξ := by
    rw [hs]
    exact congrArg (a.localSym x) ((pushEquiv j x).symm_apply_apply ξ)
  refine ⟨s,he,?_,?_⟩
  · intro y hy η hn
    by_cases h : y ∈ Set.range j.f
    · obtain ⟨x,rfl⟩ := h
      obtain ⟨ξ,rfl⟩ := (pushEquiv j x).surjective η
      have hk : i.f x ∉ p.a.K := fun e => hy ⟨x,e,rfl⟩
      have hξ : ξ ≠ 0 := fun e => hn (e ▸ (pushEquiv j x).map_zero)
      change s _ (push j x ξ) = _
      rw [he,localSym,p.outside _ hk _ (push_ne i x hξ)]
      apply LinearMap.ext
      intro v
      obtain ⟨w,rfl⟩ := (a.equiv x).surjective v
      simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
        out]
      change p.mult _ w = baseOut p.a.n p.l.P.n (a.emb _ (a.equiv x w))
      rw [a.equiv_apply,c.first]
    rw [ho y h]
  · intro y η hn
    by_cases h : y ∈ Set.range j.f
    · obtain ⟨x,rfl⟩ := h
      obtain ⟨ξ,rfl⟩ := (pushEquiv j x).surjective η
      have hξ : ξ ≠ 0 := fun e => hn (e ▸ (pushEquiv j x).map_zero)
      change Function.Bijective (s _ (push j x ξ))
      rw [he]
      exact (p.r.iso _).symm.bijective.comp ((p.elliptic _ _ (push_ne i x hξ)).comp
        ((p.l.iso _).bijective.comp (a.equiv x).symm.bijective))
    rw [ho y h]
    exact a.out_bij y (fun e => h (Set.image_subset_range _ _ e))

lemma out_cont (v : Vec a.P) : Continuous (fun y => a.out y (a.P.r y v)) :=
  a.first.continuous.comp ((smooth_proj a.P).continuous.clm_apply continuous_const)

end Realized

open LocalTriple.Rays
open RadialSeams (direction)
open Support.BundlePairs
namespace Realized
variable {p : First B i z} {c : Collar p} {j : Inclusion U N} (a : Realized c j)

/-- Normalize on the first sphere only after lifting the common covector. The order-zero
ray identity then recovers the original value from the end of the homotopy. -/
lemma localContinuous {Z : Type} [TopologicalSpace Z] (hi : Continuous (lift C i))
    (q : C(Z,Covectors U)) (hq : ∀ t, (q t).2 ≠ 0)
    (cx : Continuous (fun t => (q t).1)) (v : Vec a.P) :
    Continuous (fun t => a.localSym (q t).1 (q t).2 (a.P.r _ v) : Z → V p.a.n) := by
  let η := fun t => push i (q t).1 (q t).2
  have hn (t) : η t ≠ 0 := push_ne i _ (hq t)
  let d := fun t => direction C _ (η t) (hn t)
  have cd : Continuous d := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    let k := fun t => lift C i (q t)
    have ck : Continuous k := hi.comp q.continuous
    have cr : Continuous (fun t => (Real.sqrt (Thom.normSq C.V C.g (k t)))⁻¹) :=
      ((norm_cont C.g).comp ck).sqrt.inv₀ fun t =>
        (Real.sqrt_pos.mpr (RadialSeams.positive C _ (η t) (hn t))).ne'
    exact scale_cont C.V _ k cr ck
  let b : C(Z,U) := ⟨fun t => (q t).1,cx⟩
  let u := fun t => (a.equiv (b t)).symm (a.P.r (j.f (b t)) v)
  have cu : Continuous (fun t => p.a.E.point (i.f (b t)) (u t)) :=
    a.domain.top.back b (fun t => a.P.r _ v)
      (a.P.retract.comp (((base j).comp b).continuous.prodMk continuous_const))
  let w : C(Z,edge C p.a.K × I) := ⟨fun t => (⟨(d t).val,Or.inl (d t).property⟩,1),
    (cd.subtype_val.subtype_mk _).prodMk continuous_const⟩
  let result : Z → V p.a.n := fun t => p.H.e (w t) (u t)
  have cv : Continuous result :=
    (BundleGroup.trivialGood p.a.n _ ((base i).comp b).continuous _).mp (p.H.cont w u cu)
  apply cv.congr
  intro t
  have h := p.boundary (d t) (u t)
  let r := (Real.sqrt (RadialSeams.square C _ (η t)))⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (RadialSeams.positive C _ _ (hn t)))
  have e : ray C (d t) = r • η t := by
    change C.dual _ (r • (C.dual _).symm (η t)) = _
    rw [map_smul,LinearEquiv.apply_symm_apply]
  change p.sym (i.f (b t)) (ray C (d t)) (p.l.iso _ (u t)) =
    p.r.iso _ (p.H.e (w t) (u t)) at h
  erw [e,p.rays _ _ (hn t) r hr] at h
  exact ((p.r.iso _).symm_apply_eq.mpr h).symm

variable (D : SymbolSpec.Model N) (s : a.Field)

def value (d : SymbolSpec.S D) (v : Vec a.P) : V p.a.n :=
  s (πs D d) (ray D d) (a.P.r _ v)

lemma preimage (d : SymbolSpec.S D) (h : πs D d ∈ Set.range j.f) :
    ∃ q : Covectors U, lift D j q = d.val.val := by
  obtain ⟨⟨⟨n,⟨⟨y,hy⟩,w⟩⟩,_⟩,_⟩ := d
  subst n
  obtain ⟨x,hx⟩ := h
  change j.f x = y at hx
  subst y
  obtain ⟨ξ,rfl⟩ := ((pushEquiv j x).trans (D.dual _).symm).surjective w
  exact ⟨⟨x,ξ⟩,rfl⟩

lemma eval_lift (he : ∀ x ξ, s (j.f x) (push j x ξ) = a.localSym x ξ)
    (d : SymbolSpec.S D) (q : Covectors U) (h : lift D j q = d.val.val) (v : Vec a.P) :
    q.2 ≠ 0 ∧ a.value D s d v = a.localSym q.1 q.2 (a.P.r _ v) := by
  obtain ⟨⟨w,hw⟩,hd⟩ := d
  change lift D j q = w at h
  subst w
  let t : SymbolSpec.S D := ⟨⟨lift D j q,hw⟩,hd⟩
  have e : ray D t = push j q.1 q.2 := (D.dual _).apply_symm_apply _
  refine ⟨fun h0 => ray_ne D t (e.trans ?_),?_⟩
  · exact (congrArg (pushEquiv j q.1) h0).trans (map_zero _)
  · change s (j.f q.1) (ray D t) (a.P.r _ v) = _
    rw [e,he]

lemma value_cont (hi : Continuous (lift C i)) (hj : Topology.IsOpenEmbedding (lift D j))
    (he : ∀ x ξ, s (j.f x) (push j x ξ) = a.localSym x ξ)
    (ho : ∀ y ∉ core p j, ∀ η, η ≠ 0 → s y η = a.out y) (v : Vec a.P) :
    Continuous (fun d => a.value D s d v) := by
  let W := πs D ⁻¹' Set.range j.f
  have ow : IsOpen W := j.embedding.isOpen_range.preimage (πs D).continuous
  have hh : ∀ d : W, ∃ q : Covectors U, lift D j q = d.val.val.val :=
    fun d => preimage D d.val d.property
  choose q hq using hh
  have cq : Continuous q := hj.isEmbedding.continuous_iff.mpr (by
    rw [show lift D j ∘ q = fun d => d.val.val.val from funext hq]
    exact continuous_subtype_val.subtype_val.subtype_val)
  have cx : Continuous (fun d => (q d).1) := j.embedding.isEmbedding.continuous_iff.mpr
    ((Transport.proj_cont D.V).comp (hj.continuous.comp cq))
  have hW : ContinuousOn (fun d => a.value D s d v) W := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply (a.localContinuous hi ⟨q,cq⟩ (fun d =>
      (a.eval_lift D s he d.val (q d) (hq d) v).1) cx v).congr
    exact fun d => (a.eval_lift D s he d.val (q d) (hq d) v).2.symm
  have hk : IsCompact (i.f ⁻¹' p.a.K) := by
    rw [i.embedding.isEmbedding.isCompact_iff,Set.image_preimage_eq_of_subset p.a.sub]
    exact p.a.compact
  have closed : IsClosed (core p j) := (hk.image j.embedding.continuous).isClosed
  apply continuous_iff_continuousAt.mpr
  intro d
  by_cases h : d ∈ W
  · exact hW.continuousAt (ow.mem_nhds h)
  have hd : πs D d ∉ core p j := fun e => h (Set.image_subset_range _ _ e)
  apply ((a.out_cont v).comp (πs D).continuous).continuousAt.congr
  filter_upwards [(πs D).continuous.continuousAt.eventually
    (closed.isOpen_compl.eventually_mem hd)] with t ht
  exact DFunLike.congr_fun (ho _ ht _ (ray_ne D t)).symm _

def sym : a.S'.Symb (T' p N) := fun y η =>
  ((r p N).iso y).toLinearMap.comp ((s y η).comp (a.l.iso y).symm.toLinearMap)

lemma sym_apply (y : N) (η : Cotangent N y) (v) :
    a.sym s y η (a.l.iso y v) = (r p N).iso y (s y η v) := by
  change (r p N).iso y (s y η ((a.l.iso y).symm (a.l.iso y v))) = _
  rw [LinearEquiv.symm_apply_apply]

lemma sym_eq (he : ∀ x ξ, s (j.f x) (push j x ξ) = a.localSym x ξ)
    (x : U) (ξ : Cotangent U x) (v) :
    a.sym s (j.f x) (push j x ξ) (a.domain.f x v) =
      (target p j).f x (p.sym _ (push i x ξ) v) := by
  obtain ⟨w,rfl⟩ := (p.l.iso _).surjective v
  rw [a.domain.compat]
  change a.sym s _ _ (a.l.iso (j.f x) (a.equiv x w)) = _
  rw [a.sym_apply,he]
  let t := p.sym _ (push i x ξ) (p.l.iso _ w)
  change (r p N).iso _ ((p.r.iso _).symm
    (p.sym _ _ (p.l.iso _ ((a.equiv x).symm (a.equiv x w))))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact ((target p j).compat x ((p.r.iso _).symm t)).symm.trans
    (congrArg ((target p j).f x) ((p.r.iso _).apply_symm_apply t))

include a in
lemma assembleGlued (hn : Closed N) (hi : Continuous (lift C i))
    (hj : Topology.IsOpenEmbedding (lift D j)) : Nonempty (Glued p D j) := by
  obtain ⟨s,he,ho,hb⟩ := a.fieldExists
  let seam : Seam D a.E (LocalTripleSpec.trivial N p.a.n) :=
    identify a.P (πs D) (fun d => s _ (ray D d))
      (fun d => hb _ _ (ray_ne D d)) (a.value_cont D s hi hj he ho)
  let ext : Identification (single a.E) (single (LocalTripleSpec.trivial N p.a.n))
      (inc (core p j)ᶜ) (inc (core p j)ᶜ) :=
    identify a.P (inc (core p j)ᶜ) (fun y => a.out y.val)
      (fun y => a.out_bij _ y.property)
      (fun v => (a.out_cont v).comp continuous_subtype_val)
  refine ⟨⟨a.E,a.S',T' p N,a.l,r p N,a.sym s,seam,a.b,a.op,
    a.op_value,a.principal hn,a.domain,target p j,fun _ _ => rfl,a.mult_eq,
    fun x ξ _ => a.sym_eq s he x ξ,?_,fun d v => a.sym_apply s _ _ v,?_,
    a.invertible,ext,fun y v => a.b_apply y.val v⟩⟩
  · intro y η hη
    exact ((r p N).iso y).bijective.comp ((hb y η hη).comp (a.l.iso y).symm.bijective)
  · intro y hy η hη
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := (a.l.iso _).surjective v
    rw [a.sym_apply,ho _ hy _ hη,a.b_apply]
end Realized

/-- Glue the stabilized data across the second embedding, preserving both fiber actions. -/
theorem glue : glueSpec := by
  intro U M N _ _ _ hm hn C D B R i j hi hj e f he hf si sj _ _ _ _ z p
  obtain ⟨c⟩ := Collar.existsCollar p hm
  obtain ⟨E,P,t,h⟩ := c.realize j sj
  let a : Realized c j := ⟨E,P,t,h⟩
  exact a.assembleGlued D hn hi.continuous hj
end IndexGeometry.GEO12.Excision
