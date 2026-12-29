import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.AnalyticKernel
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_OKA

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05 FourVolumes.AN05.Operations
open Filter Topology
universe u
namespace JointExpansions.AN19
open KernelSpec AnalyticSpec
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

section
variable {Y : TopCat.{u}} {R : Rings Y} {U : Opens Y} {r s : ℕ}

lemma finiteSolutions (g : coherent (reg R)) (a : Fin r → Vec R U s) :
    finiteKernel a := by
  intro x hx
  obtain ⟨V,h,hv,p,b,hb,gen⟩ := simultaneous g a Finset.univ x hx
  refine ⟨V,h,hv,p,b,fun j => LinearMap.mem_ker.mpr (funext fun i =>
    hb j i (Finset.mem_univ i)), ?_⟩
  intro y _ W k t ht hy
  exact gen W k t (fun i _ => congrFun (LinearMap.mem_ker.mp ht) i) y hy

lemma persistSolutions (g : coherent (reg R)) (a : Fin r → Vec R U s) :
    persists a := by
  intro V h p b _ x hx span
  obtain ⟨D,k,hd,m,t,ht,gen⟩ :=
    finiteSolutions g (fun j => restrictTuple R h (a j)) x hx
  have each (i : Fin m) : ∃ W : Opens Y, ∃ l : W ≤ D, x ∈ W ∧
      ∃ c, mix b (l.trans k) c = restrictTuple R l (t i) := by
    apply span D k (t i) _ hd
    rw [solutions, LinearMap.mem_ker, ← mixShrink a h k]
    exact LinearMap.mem_ker.mp (ht i)
  obtain ⟨W,l,hw,c,hc⟩ := common hd (fun T => Vec R T p)
    (fun i T q v => mix b (q.trans k) v = restrictTuple R q (t i))
    (by
      intro i T q v hv Z j
      exact ⟨restrictTuple R j v, by rw [← mixRes b (q.trans k) j, hv, rt]⟩) each
  refine ⟨W,l.trans k,hw,?_⟩
  intro y hy Z j v hv hz
  let L := Z ⊓ W
  have i : L ≤ Z := inf_le_left
  have o : L ≤ W := inf_le_right
  have mem : restrictTuple R i v ∈ solutions (fun j => restrictTuple R h (a j))
      ((o.trans l).trans k) := by
    rw [solutions, LinearMap.mem_ker, mixShrink, ← mixRes a (j.trans h) i,
      LinearMap.mem_ker.mp hv]
    exact funext fun _ => map_zero _
  obtain ⟨T,q,hyT,u,hu⟩ := gen y (l hy) L (o.trans l) _ mem ⟨hz,hy⟩
  refine ⟨T,q.trans i,hyT,mix c (q.trans o) u,?_⟩
  rw [← mixMix b (l.trans k) (q.trans o) c u, funext hc, mixShrink, hu, rt]
end

private def euclidean (k : ℕ) : ComplexAtlas (ambient k) where
  hausdorff := inferInstanceAs (T2Space (Cn k))
  charts m := {e | m = k ∧ HEq e (OpenPartialHomeomorph.refl (Cn k))}
  cover _ := ⟨k,_,⟨rfl,HEq.rfl⟩,trivial⟩
  change := by
    rintro i j e d ⟨rfl,he⟩ ⟨rfl,hd⟩
    obtain rfl := eq_of_heq he
    obtain rfl := eq_of_heq hd
    exact (holomorphicMapIff (show IsOpen (Set.univ ∩ id ⁻¹' (Set.univ : Set (Cn j)))
      from isOpen_univ.inter (isOpen_univ.preimage continuous_id))).mpr
        (differentiable_id.differentiableOn)

variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
  {d n : ℕ} (e : coordinateChart A d) {V : Opens X}
open scoped Classical

private def pullCoeff (a : Scalars O.ring V) (z : Cn (d+n)) : ℂ :=
  if h : e.val.symm (KernelSpec.base z) ∈ V then
    O.eval V a ⟨_,h⟩ else 0

private lemma pullDiff (a : Scalars O.ring V) (z : Cn (d+n))
    (hz : KernelSpec.base z ∈ e.val.target) (hv : e.val.symm (KernelSpec.base z) ∈ V) :
    DifferentiableAt ℂ (pullCoeff O e (n := n) a) z := by
  obtain ⟨g,⟨r,c,hg⟩,W,hw,eq⟩ := ((O.image V _).mp ⟨a,rfl⟩)
    ⟨_,hv⟩ d e.val e.property (e.val.map_target hz)
  change HasPolydiscSeries g c (e.val (e.val.symm (KernelSpec.base z))) r at hg
  rw [e.val.right_inv hz] at hg
  have hr : KernelSpec.base z ∈ polydisc (KernelSpec.base z) r :=
    fun j => by simpa using r.property j
  have db : DifferentiableAt ℂ (@KernelSpec.base d n) z := by
    unfold KernelSpec.base
    fun_prop
  have ct := (e.val.continuousAt_symm hz).comp db.continuousAt
  apply (((Power.base hg).df hr).1.differentiableAt.comp z db).congr_of_eventuallyEq
  filter_upwards [db.continuousAt (e.val.open_target.mem_nhds hz),
    ct (V.isOpen.mem_nhds hv), ct (W.isOpen.mem_nhds hw)] with w ht hV hW
  unfold pullCoeff
  change e.val.symm (KernelSpec.base w) ∈ V at hV
  rw [dite_eq_left hV]
  exact (eq ⟨_,hV⟩ hW).trans (congrArg g (e.val.right_inv ht))

private lemma polyDiff (p : polynomialOn O n V) (z : Cn (d+n))
    (hz : KernelSpec.base z ∈ e.val.target) (hv : e.val.symm (KernelSpec.base z) ∈ V) :
    ∃ f : Cn (d+n) → ℂ, DifferentiableAt ℂ f z ∧
      ∀ w : Cn (d+n), ∀ h : e.val.symm (KernelSpec.base w) ∈ V,
        evaluateSymbol (specializePolynomial O ⟨_,h⟩ p) (fiber w) = f w := by
  let _ := AnalyticSpec.holomorphicCommRing O V
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨_, pullDiff O e a z hz hv, ?_⟩
    intro w h
    simp [evaluateSymbol, specializePolynomial, pullCoeff, h]
  | add p q hp hq =>
    obtain ⟨f,hf,ef⟩ := hp
    obtain ⟨g,hg,eg⟩ := hq
    refine ⟨fun w => f w + g w, hf.add hg, ?_⟩
    intro w h
    dsimp only
    rw [← ef w h, ← eg w h, map_add, evaluateSymbol, map_add]
    rfl
  | mul_X p i hp =>
    obtain ⟨f,hf,ef⟩ := hp
    refine ⟨fun w => f w * fiber w i, hf.mul (by unfold fiber; fun_prop), ?_⟩
    intro w h
    dsimp only
    rw [← ef w h, map_mul, evaluateSymbol, map_mul]
    simp only [specializePolynomial, MvPolynomial.map_X, MvPolynomial.eval_X]
    rfl

private lemma extendSymbol (H : HolomorphicRingSheaf (euclidean (d+n)))
    (a : ↥(symbolRing O n (chartDomain e))) :
    ∃ b : Scalars H.ring (cylinder e n), ∀ z : cylinder e n,
      H.eval _ b z = evaluateSymbol (a.val (point e z)) (fiber z.val) := by
  let U := cylinder e n
  let F : Cn (d+n) → ℂ := fun w => if h : w ∈ U then
    evaluateSymbol (a.val (point e (n := n) ⟨w,h⟩)) (fiber w) else 0
  have diff : DifferentiableOn ℂ F (U : Set (Cn (d+n))) := by
    intro z hz
    let x : U := ⟨z,hz⟩
    obtain ⟨V,hv,i,p,hp⟩ := a.property (point e x)
    obtain ⟨f,hf,eq⟩ := polyDiff O e p z hz hv
    apply DifferentiableAt.differentiableWithinAt
    apply hf.congr_of_eventuallyEq
    have cb : Continuous (@KernelSpec.base d n) := by unfold KernelSpec.base; fun_prop
    have ct := (e.val.continuousAt_symm (show KernelSpec.base z ∈ e.val.target from hz)).comp
      (cb.continuousAt (x := z))
    filter_upwards [U.isOpen.mem_nhds hz, ct (V.isOpen.mem_nhds hv)] with w hw hv'
    change w ∈ U at hw
    unfold F
    rw [dite_eq_left hw, ← eq w hv', hp]
    rfl
  have hol := (holomorphicIff (show IsOpen (U : Set (Cn (d+n))) from U.isOpen)).mpr diff
  have pred : (holomorphicPredicate (euclidean (d+n))).pred (U := U) (fun z => F z.val) := by
    intro z m E hE _
    change m = d+n ∧ HEq E (OpenPartialHomeomorph.refl (Cn (d+n))) at hE
    obtain ⟨rfl,he⟩ := hE
    obtain rfl := eq_of_heq he
    obtain ⟨r,_,c,hc⟩ := hol z.val z.property
    exact ⟨F,⟨r,c,hc⟩,U,z.property,fun _ _ => rfl⟩
  obtain ⟨b,hb⟩ := (H.image U _).mpr pred
  refine ⟨b,fun z => ?_⟩
  exact (congrFun hb z).trans (dite_eq_left z.property)

theorem analyticKernel : KernelSpec.analyticKernelType.{u} := by
  intro X A O d n r s e src tgt a _
  refine ⟨euclidean (d+n),⟨rfl,HEq.rfl⟩,fun H => ?_⟩
  choose b hb using fun (j : Fin r) (i : Fin s) => extendSymbol O e H (a i j)
  have g := Oka.okaManifold H
  exact ⟨b,hb,⟨finiteSolutions g b,fun _ _ _ t _ => finiteSolutions g t⟩,
    persistSolutions g b⟩

end JointExpansions.AN19
