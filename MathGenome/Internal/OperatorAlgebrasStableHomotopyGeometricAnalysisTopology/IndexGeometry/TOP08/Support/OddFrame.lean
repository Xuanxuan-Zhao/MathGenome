import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OddMovieGluing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OddCylinderChart
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPrism
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.DiscreteSubset
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MonomorphismObstruction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HObCo
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MiddleImmersion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddFrame
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.OddFrame
open OddSpec
open scoped ContDiff Topology
variable {j : ℕ} {θ : ℝ → ℝ} {R : ℝ}
set_option maxHeartbeats 800000

private lemma den (s : ℝ) (z : V j) : 0 < (1+s^2) * ∏ i, (1+z i ^ 2) := by
  apply mul_pos (by positivity)
  exact Finset.prod_pos fun _ _ => by positivity

private lemma smoothA (h : Cutoff θ) (hr : 2 < R) :
    ContDiff ℝ ∞ (fun x : Sheet j => weight θ R x.1 x.2) := by
  unfold weight OddSpec.sq
  apply ContDiff.div
  · apply h.1.comp
    have r : 0 < R := by linarith
    fun_prop (disch := positivity)
  · fun_prop
  · exact fun x => (den _ _).ne'

private def slope (θ : ℝ → ℝ) (R s : ℝ) (z : V j) :=
  deriv θ (OddSpec.sq s z / R^2) * (2*s/R^2) / ((1+s^2) * ∏ i, (1+z i ^ 2)) -
    weight θ R s z * (2*s/(1+s^2))

private lemma slope_eq (h : Cutoff θ) (s : ℝ) (z : V j) :
    HasDerivAt (fun u => weight θ R u z) (slope θ R s z) s := by
  have a : HasDerivAt (fun u => u^2) (2*s) s := by simpa using hasDerivAt_pow 2 s
  have b := ((h.1.differentiable (by simp) (OddSpec.sq s z / R^2)).hasDerivAt).comp s
    ((a.add_const (∑ i, z i ^ 2)).div_const (R^2))
  have c := (a.const_add 1).mul_const (∏ i, (1+z i ^ 2))
  convert b.div c (den s z).ne' using 1
  · rfl
  unfold slope weight
  have hp : 0 < ∏ i, (1+z i ^ 2) := Finset.prod_pos fun _ _ => by positivity
  dsimp [OddSpec.sq]
  field_simp

private lemma smoothK (h : Cutoff θ) (hr : 2 < R) :
    ContDiff ℝ ∞ (fun p : Param j => kink θ R p.1 p.2) := by
  have ha := smoothA (j := j) h hr
  have hb : ContDiff ℝ ∞ (fun p : Param j => weight θ R p.2.1 p.2.2) :=
    ha.comp contDiff_snd
  unfold kink
  fun_prop

private lemma diffK (h : Cutoff θ) (hr : 2 < R) (t : ℝ) (x : Sheet j) :
    DifferentiableAt ℝ (kink θ R t) x :=
  ((smoothK (j := j) h hr).comp (contDiff_const (c := t) |>.prodMk contDiff_id)).differentiable
    (by simp) x

private lemma col (h : Cutoff θ) (hr : 2 < R) (t s : ℝ) (z : V j) :
    column θ R (t,s,z) =
      let a := weight θ R s z
      let d := slope θ R s z
      (1-2*t*(a+s*d), t*d, (t*(a+s*d)) • z) := by
  have b := slope_eq (R := R) h s z
  have c := hasDerivAt_id' s
  have e := ((c.sub (((c.const_mul (2*t)).mul b))).prodMk (hasDerivAt_const s z)).prodMk
    ((b.const_mul t).prodMk (((c.const_mul t).mul b).smul_const z))
  have g := (diffK h hr t (s,z)).hasFDerivAt.comp_hasDerivAt s
    (c.prodMk (hasDerivAt_const s z))
  have eq := g.unique e
  simp only [column,eq,mul_one,mul_add,mul_assoc]

private lemma weight_zero (h : Cutoff θ) : weight θ R 0 (0 : V j) = 1 := by
  simp [weight,OddSpec.sq,h.2.2.2.1 0 zero_le_one]

private lemma atCenter (h : Cutoff θ) (hr : 2 < R) : column θ R (center j) = 0 := by
  rw [center,col h hr]
  norm_num [slope,weight_zero h]

private lemma only (h : Cutoff θ) (hr : 2 < R) (p : Param j) (hp : column θ R p = 0) :
    p = center j := by
  rcases p with ⟨t,s,z⟩
  rw [col h hr] at hp
  simp only [Prod.mk_eq_zero] at hp
  obtain ⟨e,b,c⟩ := hp
  have hn : t * (weight θ R s z + s * slope θ R s z) ≠ 0 := by
    intro he
    linarith
  have ht := left_ne_zero_of_mul hn
  have hd := (mul_eq_zero.mp b).resolve_left ht
  have ha : 0 < weight θ R s z := by
    rw [hd,mul_zero,add_zero] at hn
    exact lt_of_le_of_ne (div_nonneg (h.2.1 _) (den s z).le) (Ne.symm (right_ne_zero_of_mul hn))
  have hs : s = 0 := by
    by_contra hs
    have h₁ := h.2.2.1.deriv_nonpos (x := OddSpec.sq s z / R^2)
    have h₂ : deriv θ (OddSpec.sq s z / R^2) * (2*s/R^2) /
        ((1+s^2) * ∏ i, (1+z i ^ 2)) * s ≤ 0 := by
      rw [div_mul_eq_mul_div,mul_assoc,div_mul_eq_mul_div,mul_assoc]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg h₁ (div_nonneg
          (mul_nonneg (by norm_num) (mul_self_nonneg _)) (sq_nonneg _))) (den _ _).le
    have h₃ : 0 < weight θ R s z * (2*s/(1+s^2)) * s := by
      rw [mul_assoc,div_mul_eq_mul_div,mul_assoc,← pow_two]
      positivity
    unfold slope at hd
    exact (not_lt_of_ge h₂) (by rw [sub_eq_zero.mp hd]; exact h₃)
  have hz := (smul_eq_zero.mp c).resolve_left hn
  subst z s
  rw [weight_zero h,zero_mul,add_zero,mul_one] at e
  exact Prod.ext (by dsimp [center]; linarith) rfl

private lemma block (h : Cutoff θ) (hr : 2 < R) (p : Param j) (v : Sheet j) :
    (fderiv ℝ (kink θ R p.1) p.2 v).1.2 = v.2 := by
  have e := (diffK h hr p.1 p.2).hasFDerivAt.fst.snd.unique
    (hasFDerivAt_id (𝕜 := ℝ) p.2).snd
  exact DFunLike.congr_fun e v

private lemma defect (h : Cutoff θ) (hr : 2 < R) (p : Param j) :
    ¬ Function.Injective (fderiv ℝ (kink θ R p.1) p.2) ↔ p = center j := by
  let D := fderiv ℝ (kink θ R p.1) p.2
  have iff : D (1,0) = 0 ↔ column θ R p = 0 := by
    change D (1,0) = 0 ↔ ((D (1,0)).1.1,(D (1,0)).2) = (0,0)
    constructor
    · intro he; rw [he]; rfl
    · intro he
      have e₁ := congrArg Prod.fst he
      have e₂ := congrArg Prod.snd he
      exact Prod.ext (Prod.ext e₁ (block h hr p (1,0))) e₂
  constructor
  · intro hn
    apply only h hr p
    rw [← iff]
    by_contra he
    apply hn
    intro v w e
    have hd : D (v-w) = 0 := by rw [map_sub,sub_eq_zero.mpr (show D v = D w from e)]
    have hz : (v-w).2 = 0 := (block h hr p _).symm.trans (congrArg (fun a : Target j => a.1.2) hd)
    have eq : v-w = (v-w).1 • ((1,0) : Sheet j) := Prod.ext (by simp) (by simp [hz])
    rw [eq,map_smul] at hd
    exact sub_eq_zero.mp (Prod.ext ((smul_eq_zero.mp hd).resolve_right he) hz)
  · rintro rfl hi
    have e := hi ((iff.mpr (atCenter h hr)).trans (map_zero D).symm)
    simp at e

private lemma evenDiff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E → ℝ) (ha : DifferentiableAt ℝ a 0) (he : ∀ x, a (-x) = a x) :
    HasFDerivAt a (0 : E →L[ℝ] ℝ) 0 := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).neg
  have h' := ha.hasFDerivAt
  have eq := (HasFDerivAt.comp (0 : E) (g := a) (g' := fderiv ℝ a 0)
    (by simpa using h') h)
  rw [show a ∘ (-id) = a from funext he] at eq
  have e := eq.unique h'
  have ez : fderiv ℝ a 0 = 0 := by
    ext x
    have ex := DFunLike.congr_fun e x
    simp at ex ⊢
    linarith
  rwa [ez] at h'

private lemma jac (h : Cutoff θ) (hr : 2 < R) :
    DifferentiableAt ℝ (column θ R) (center j) ∧
    ∀ v : Param j, fderiv ℝ (column θ R) (center j) v = (-2*v.1,-v.2.1,(1/2 : ℝ) • v.2.2) := by
  let A := fun x : Sheet j => weight θ R x.1 x.2
  have ha := evenDiff A ((smoothA h hr).differentiable (by simp) 0)
    (by intro x; simp [A,weight,OddSpec.sq])
  have dθ : deriv θ 0 = 0 := by
    have e : θ =ᶠ[𝓝 (0 : ℝ)] fun _ => 1 :=
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)).mono fun x hx => h.2.2.2.1 x (le_of_lt hx)
    rw [e.deriv_eq]
    simp
  let B := fun p : Param j =>
    deriv θ (OddSpec.sq p.2.1 p.2.2 / R^2) * (2/R^2) /
      ((1+p.2.1^2) * ∏ i, (1+p.2.2 i ^ 2)) - A p.2 * (2/(1+p.2.1^2))
  have hb : DifferentiableAt ℝ B (center j) := by
    have hd := (h.1.of_le (show 2 ≤ (∞ : WithTop ℕ∞) by simp)).differentiable_deriv_two
    have had : Differentiable ℝ A := (smoothA h hr).differentiable (by simp)
    have r : 0 < R := by linarith
    unfold B OddSpec.sq
    fun_prop (disch := first | exact (den _ _).ne' | positivity)
  have sd (p : Param j) : slope θ R p.2.1 p.2.2 = B p * p.2.1 := by
    unfold slope B A
    ring
  have e : column (j := j) θ R = fun p : Param j =>
      (1-2*p.1*(A p.2+p.2.1*(B p*p.2.1)), p.1*(B p*p.2.1),
        (p.1*(A p.2+p.2.1*(B p*p.2.1))) • p.2.2) := by
    funext p
    rw [col h hr p.1 p.2.1 p.2.2,sd p]
  have c := hasFDerivAt_id (𝕜 := ℝ) (center j)
  have a := ha.comp (center j) c.snd
  have d := hb.hasFDerivAt.mul c.snd.fst
  have m := a.add (c.snd.fst.mul d)
  have l := (((c.fst.const_mul 2).mul m).const_sub 1).prodMk
    ((c.fst.mul d).prodMk ((c.fst.mul m).smul c.snd.snd))
  rw [e]
  refine ⟨l.differentiableAt,fun v => ?_⟩
  erw [l.fderiv]
  simp [center,smul_eq_mul,A,weight_zero h,B,dθ,OddSpec.sq]

theorem localKink : OddSpec.localKink := by
  intro j θ h R hr
  refine ⟨smoothK h hr,?_,block h hr,defect h hr,atCenter h hr,jac h hr⟩
  rintro ⟨t,s,z⟩ (ht|he)
  · change t = 0 at ht
    simp [kink,ht]
  · have r : 0 < R := by linarith
    have e := h.2.2.2.2 _ ((le_div_iff₀ (show 0 < R^2 by positivity)).mpr he)
    simp [kink,weight,e]

end IndexGeometry.TOP08.OddFrame

open scoped Manifold unitInterval
open Set IndexGeometry.GEO12
namespace IndexGeometry.TOP08.OddFrame
open MiddleSpec NormalSpec NormalMapSpec PDSpec OddSpec CoveringSpec
open P202.Topology.MappingCylinder JointTopology.Homotopy.HRel.Spec
set_option maxHeartbeats 1600000
variable {k n : ℕ} {X : TopCat.{0}} {A : NormalSpec.Oriented X}
    {R : Representative (2*k) A} {S : Sphere k}

def slice (F : Family R (I × S.P)) (t : I) : Family R S.P :=
  ⟨⟨fun x => F.u (t,x),F.u.continuous.comp (continuous_const.prodMk continuous_id)⟩,
   ⟨fun y => F.disk (y.1,t,y.2), F.disk.continuous.comp
     (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩, fun x => F.rim (t,x)⟩

theorem frameSlice (tr : MiddleSpec.transport) (hk : 3 ≤ k) (F : Family R (I × S.P))
    (hc : ∀ t x y, F.disk (0,t,x) = F.disk (0,t,y))
    {r : ℕ} (T : Triv R F r (fun x y => x.1 = y.1))
    {L : I × S.P → Columns R} {H : PathGL (B := I × S.P) R}
    (act : Actual R F L) (st : Stable T L H) (t : I)
    (hi : Immersion S.P R.M (slice (S := S) F t).u)
    (cmp : Compares R S hk (slice (S := S) F t).u (fun x => L (t,x))) :
    Framed R S hk (slice (S := S) F t) := by
  let G := slice (S := S) F t
  let U : Triv R G r (fun _ _ => True) :=
    { size := T.size
      basis := fun y => T.basis (y.1,t,y.2)
      cont := fun i => (T.cont i).comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
      reference := T.reference
      standard := T.standard
      positive := fun y => T.positive (y.1,t,y.2)
      constant := fun x y _ i => T.constant (t,x) (t,y) rfl i
      tail := fun x => T.tail (t,x)
      matchRim := fun x => T.matchRim (t,x) }
  have a : Actual R G (fun x => L (t,x)) :=
    ⟨act.1.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd),
      fun x => act.2 (t,x)⟩
  have b : Stable U (fun x => L (t,x)) (fun y => H (y.1,t,y.2)) :=
    ⟨st.1.comp ((continuous_fst.fst.prodMk
      (continuous_const.prodMk continuous_fst.snd)).prodMk continuous_snd),
      fun x => st.2.1 (t,x), fun x => st.2.2 (t,x)⟩
  obtain ⟨J,cj,ij,j0,j1⟩ := cmp
  obtain ⟨D,K,_,_,_,_,w⟩ := tr hk R S G (hc t) hi r U _ _ a b J cj ij j0 j1
  exact ⟨r,U,D 1,K 1,(w 1).1,(w 1).2.1, fun x v => ((w 1).2.2 x v).trans (j1 x v)⟩

/-- Correct the sheets successively while retaining the other members of the family. -/
theorem frameAll {C : Type} (u : C → S.P → R.M)
    (good : Fin n → C → Prop) (fr : C → Prop)
    (c : Fin n → C) (hc : ∀ i, good i (c i)) (pos : Position S.P R.M (fun i => u (c i)))
    (step : ∀ b : Fin n → C, (∀ i, good i (b i)) → Position S.P R.M (fun i => u (b i)) →
      ∀ i, ∃ d, good i d ∧ fr d ∧ Position S.P R.M (fun l => u (Function.update b i d l))) :
    ∃ b : Fin n → C, (∀ i, good i (b i)) ∧ Position S.P R.M (fun i => u (b i)) ∧ ∀ i, fr (b i) := by
  suffices ∀ s : Finset (Fin n), ∃ b : Fin n → C, (∀ i, good i (b i)) ∧
      Position S.P R.M (fun i => u (b i)) ∧ ∀ i ∈ s, fr (b i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨c,hc,pos,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨b,hb,pb,fb⟩ := ih
    obtain ⟨d,gd,fd,pd⟩ := step b hb pb i
    refine ⟨Function.update b i d,?_,pd,?_⟩
    · intro l
      by_cases e : l = i
      · subst l; simpa using gd
      · simpa [e] using hb l
    · intro l hl
      by_cases e : l = i
      · subst l; simpa using fd
      · simpa [e] using fb l ((Finset.mem_insert.mp hl).resolve_left e)
end IndexGeometry.TOP08.OddFrame

namespace IndexGeometry.TOP08.OddFrame
open MiddleSpec NormalSpec NormalMapSpec PDSpec OddSpec CoveringSpec MiddleImmersion
open P202.Topology.MappingCylinder JointTopology.Homotopy.HRel.Spec
set_option maxHeartbeats 2000000
variable {k n : ℕ} {X : TopCat.{0}} {A : NormalSpec.Oriented X}
    {R : Representative (2*k) A} {S : Sphere k}

theorem familyComparison (hk : 3 ≤ k) (F : Family R (I × S.P))
    (hc : ∀ t x y, F.disk (0,t,x) = F.disk (0,t,y)) :
    ∃ r, ∃ T : Triv R F r (fun x y => x.1 = y.1), ∃ L H, Actual R F L ∧ Stable T L H := by
  let : CompactSpace S.P := S.closed.1
  obtain ⟨r,⟨T⟩⟩ := (MiddleImmersion.cylinder hk R S F hc).1
  have emb : Topology.IsEmbedding
      (Prod.map (Subtype.val : I → ℝ) (Prod.map (Subtype.val : I → ℝ) S.e)) :=
    Topology.IsEmbedding.subtypeVal.prodMap (Topology.IsEmbedding.subtypeVal.prodMap S.smooth.2.1)
  have dim : Module.finrank ℝ (ℝ × ℝ × V (k+1)) ≤ 2*k := by
    simp [V,Module.finrank_prod]
    omega
  obtain ⟨L,H,a,s,_⟩ := descend hk T isClosed_empty (Extension.bottom _) _ emb dim
    (fun _ => 0) (fun _ => T.reference) continuousOn_const
    (fun _ hx => hx.elim) (fun _ hx => hx.elim) (fun _ hx => hx.elim)
  exact ⟨r,T,L,H,a,s⟩

private theorem preserve {j : ℕ} {U W : TopCat.{0}} (u v : U ⟶ W) (h : TopCat.Homotopy u v)
    (z : Absolute U j) (x : Absolute W j) (hj : 0 < j) :
    degreeOne u z x → degreeOne v z x := by
  cases j with
  | zero => omega
  | succ l => exact homotopicPush u v h

theorem framedOfToggle (flip : OddSpec.toggle) : OddSpec.framedRepresent := by
  intro k hk ho X _ A R _ hc Y _ _ p hp U g n a ha
  obtain ⟨S,c,deg,pos⟩ := MiddleImmersion.represent k hk R hc Y p hp n a ha
  let Cores := Core S.P U Y g
  let u := fun d : Cores => (projectCore R p d).u
  let good := fun i (d : Cores) => degreeOne (TopCat.ofHom d.u) S.z (a i)
  let fr := fun d : Cores => Framed R S hk (projectCore R p d)
  refine ⟨S,frameAll (R := R) (S := S) (fun d => u d) good fr c deg pos ?_⟩
  intro b hb pb i
  obtain ⟨v,h,pv,_,toggleEnd⟩ := flip hk ho R S (fun l => u (b l)) pb i
  obtain ⟨w,K,hK⟩ := liftMove R.f p hp (b i).u v h
  obtain ⟨D,_,dc,dr⟩ := MiddleImmersion.collar (b i) w K
  let d (t : I) : Cores :=
    ⟨⟨fun x => K (t,x),K.continuous.comp (continuous_const.prodMk continuous_id)⟩,
     ⟨fun q => D (t,q),D.continuous.comp (continuous_const.prodMk continuous_id)⟩,
     fun x y => (dc t x).trans (((b i).centre x y).trans (dc t y).symm),dr t⟩
  have gd (t : I) : good i (d t) := by
    let J : (b i).u.Homotopy (d t).u :=
      ⟨⟨fun q => K (q.1*t,q.2),by fun_prop⟩,fun x => by simp,fun x => by simp [d]⟩
    exact preserve _ _ J S.z (a i) (by omega) (hb i)
  let F : Family R (I × S.P) :=
    ⟨(first R.f p).comp K.toContinuousMap,
      ⟨fun q => p (D (q.2.1,q.1,q.2.2)),by fun_prop⟩,
      fun y => (congrArg p (dr y.1 y.2)).trans (K y).property.symm⟩
  have ce (t : I) (x y : S.P) : F.disk (0,t,x) = F.disk (0,t,y) :=
    congrArg p ((d t).centre x y)
  obtain ⟨r,T,L,H,act,st⟩ := familyComparison (S := S) hk F ce
  have cmp := toggleEnd F (fun y => hK y.1 y.2) L act
  have e0 : u (d 0) = u (b i) := ContinuousMap.ext fun x =>
    (hK 0 x).trans (h.apply_zero x)
  have e1 : u (d 1) = v := ContinuousMap.ext fun x =>
    (hK 1 x).trans (h.apply_one x)
  have finish (t : I)
      (pt : Position S.P R.M (fun l => u (Function.update b i (d t) l)))
      (ct : Compares R S hk (u (d t)) (fun x => L (t,x))) : fr (d t) := by
    have hi : Immersion S.P R.M (u (d t)) := by
      simpa only [Function.update_self] using (pt.1 i).1
    exact frameSlice (S := S) MiddleImmersion.transport hk F ce T act st t hi ct
  by_cases e : Compares R S hk (u (b i)) (fun x => L (0,x))
  · have pt : Position S.P R.M (fun l => u (Function.update b i (d 0) l)) := by
      convert pb using 1
      funext l
      by_cases hl : l = i <;> simp [hl,e0]
    exact ⟨d 0,gd 0,finish 0 pt (by rw [e0]; exact e),pt⟩
  · have pt : Position S.P R.M (fun l => u (Function.update b i (d 1) l)) := by
      convert pv using 1
      funext l
      by_cases hl : l = i <;> simp [hl,e1]
    exact ⟨d 1,gd 1,finish 1 pt (by rw [e1]; exact cmp.mpr e),pt⟩
end IndexGeometry.TOP08.OddFrame

namespace IndexGeometry.TOP08.OddFrame
open OddSpec
open scoped ContDiff Topology
variable {j : ℕ} {θ : ℝ → ℝ} {R : ℝ}
set_option maxHeartbeats 1000000

private lemma half (h : Cutoff θ) (hr : 2 < R) (s : ℝ) :
    weight θ R s (0 : V j) = 1/2 ↔ s^2 = 1 := by
  have r : 1 < R^2 := by nlinarith
  simp only [weight,OddSpec.sq,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,Finset.sum_const_zero,add_zero,Finset.prod_const_one,mul_one]
  rw [div_eq_iff (show 1+s^2 ≠ 0 by positivity)]
  have e : ∀ a : ℝ, a ≤ 1 → θ (a/R^2) = 1 := fun a ha =>
    h.2.2.2.1 _ ((div_le_iff₀ (by linarith : 0 < R^2)).mpr (by linarith))
  constructor
  · intro he
    have b : θ (s^2/R^2) ≤ 1 :=
      (h.2.2.1 (show 0 ≤ s^2/R^2 by positivity)).trans_eq (h.2.2.2.1 0 zero_le_one)
    have := e (s^2) (by linarith)
    linarith
  · intro he
    rw [e _ he.le,he]
    norm_num

theorem kinkPair (h : Cutoff θ) (hr : 2 < R) (x y : Sheet j) (ne : x ≠ y)
    (eq : kink θ R 1 x = kink θ R 1 y) :
    ∃ s : ℝ, s^2 = 1 ∧ x = (s,0) ∧ y = (-s,0) := by
  rcases x with ⟨s,z⟩
  rcases y with ⟨t,w⟩
  simp only [kink,Prod.mk.injEq,one_mul,mul_one] at eq
  obtain ⟨⟨e,rfl⟩,a,b⟩ := eq
  have hn : s ≠ t := fun he => ne (by rw [he])
  rw [← a] at e b
  have ha : weight θ R s z = 1/2 := by
    have he : (s-t)*(1-2*weight θ R s z) = 0 := by linarith
    linarith [(mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn)]
  rw [ha] at b
  have hz : z = 0 := (smul_eq_zero.mp (show (s*(1/2 : ℝ)-t*(1/2)) • z = 0 by
    rw [sub_smul,b,sub_self])).resolve_left (by intro he; apply hn; linarith)
  subst z
  have hs := (half h hr s).mp ha
  have ht := (half h hr t).mp (a.symm.trans ha)
  exact ⟨s,hs,rfl,Prod.ext (by dsimp; linarith [(mul_eq_zero.mp
    (show (s-t)*(s+t) = 0 by nlinarith)).resolve_left (sub_ne_zero.mpr hn)]) rfl⟩

private lemma zColumn (h : Cutoff θ) (hr : 2 < R) (s : ℝ) (hs : s^2 = 1) (z : V j) :
    fderiv ℝ (kink θ R 1) (s,0) (0,z) = ((0,z),0,(s/2) • z) := by
  have d := evenDiff (fun w : V j => weight θ R s w)
    (((smoothA h hr).comp ((contDiff_const (c := s)).prodMk contDiff_id)).differentiable
      (by simp) 0) (by intro w; simp [weight,OddSpec.sq])
  have i := hasFDerivAt_id (𝕜 := ℝ) (0 : V j)
  have a := (((d.const_mul (2*1*s)).const_sub s).prodMk i).prodMk
    ((d.const_mul 1).prodMk ((d.const_mul (1*s)).smul i))
  have b := (diffK h hr 1 (s,0)).hasFDerivAt.comp (0 : V j) ((hasFDerivAt_const s _).prodMk i)
  have e := DFunLike.congr_fun (b.unique a) z
  simpa [((half h hr s).mpr hs),div_eq_mul_inv] using e

private lemma pairDerivative (h : Cutoff θ) (hr : 2 < R) (s : ℝ) (hs : s^2 = 1)
    (u : ℝ) (z : V j) :
    fderiv ℝ (kink θ R 1) (s,0) (u,z) = ((u,z),-s*u/2,(s/2) • z) := by
  have ht : deriv θ (OddSpec.sq s (0 : V j) / R^2) = 0 := by
    have hx : OddSpec.sq s (0 : V j) / R^2 < 1 := by
      rw [show OddSpec.sq s (0 : V j) = 1 by simp [OddSpec.sq,hs]]
      exact (div_lt_iff₀ (by nlinarith : 0 < R^2)).mpr (by nlinarith)
    have e : θ =ᶠ[𝓝 (OddSpec.sq s (0 : V j) / R^2)] fun _ => 1 :=
      (gt_mem_nhds hx).mono fun x hx => h.2.2.2.1 _ (le_of_lt hx)
    rw [e.deriv_eq]
    simp
  have hd : slope θ R s (0 : V j) = -s/2 := by
    rw [slope,ht,(half h hr s).mpr hs,hs]
    ring
  have a : column θ R (1,s,(0 : V j)) = (1,-s/2,0) := by
    rw [col h hr,hd,(half h hr s).mpr hs]
    simp
    nlinarith
  have b : fderiv ℝ (kink θ R 1) (s,(0 : V j)) (1,0) = ((1,0),-s/2,0) := by
    have e := congrArg Prod.fst a
    have f := congrArg Prod.snd a
    exact Prod.ext (Prod.ext e (block h hr (1,s,0) (1,0))) f
  rw [show (u,z) = u • ((1,0) : Sheet j) + (0,z) by ext <;> simp, map_add,map_smul,b,
    zColumn h hr s hs]
  simp
  ring

theorem kinkTransverse (h : Cutoff θ) (hr : 2 < R) (x y : Sheet j) (ne : x ≠ y)
    (eq : kink θ R 1 x = kink θ R 1 y) (q : Target j) :
    ∃ v w, fderiv ℝ (kink θ R 1) x v - fderiv ℝ (kink θ R 1) y w = q := by
  obtain ⟨s,hs,rfl,rfl⟩ := kinkPair h hr x y ne eq
  rcases q with ⟨⟨a,z⟩,b,w⟩
  refine ⟨(a/2-s*b,(1/2 : ℝ) • z + s • w),(-a/2-s*b,(-1/2 : ℝ) • z + s • w),?_⟩
  rw [pairDerivative h hr s hs,pairDerivative h hr (-s) (by simpa using hs)]
  ext i <;> simp [smul_eq_mul] <;> ring_nf <;> simp [hs]

theorem existsCutoff : ∃ θ, Cutoff θ := by
  refine ⟨fun x => Real.smoothTransition ((4-x)/3),?_,fun _ => Real.smoothTransition.nonneg _,
    fun _ _ h => Real.smoothTransition.monotone (by linarith),
    fun _ hx => Real.smoothTransition.one_of_one_le (by linarith),
    fun _ hx => Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  apply Real.smoothTransition.contDiff.comp
  fun_prop

end IndexGeometry.TOP08.OddFrame

namespace IndexGeometry.TOP08.OddFrame
open JointTopology.Bundles JointTopology.Homotopy
open P202.Cellular P202Specs.Topology HObCo.Spec C1_5.Spec
open P202.Topology.DiskBoundaryFilling
open MonoSpec MonoCells Metric Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {X B E F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {N j n r : ℕ} {f : C(X,B)} {p : C(E,B)} {P : Set X}
  {u v : LiftOn f p Pᶜ} {a : C(Disk n,X)} {c : LocalChart p (Injections N j)}

private lemma nearDisk {R : X → Prop}
    (h : ∀ᶠ y in 𝓝 (a (HObCo.Spec.center n)), R y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : Disk n, ‖t.val‖ < δ → R (a t) := by
  obtain ⟨δ,hδ,b⟩ := Metric.mem_nhds_iff.mp ((a.continuous.tendsto _).eventually h)
  exact ⟨δ,hδ,fun t ht => b (show t ∈ ball (HObCo.Spec.center n) δ from
    mem_ball.mpr (show dist t.val 0 < δ by rwa [dist_zero_right]))⟩

private lemma commonLink
    (same : ∀ᶠ y in 𝓝 (a (HObCo.Spec.center n)), ∀ hy : y ∈ Pᶜ,
      u.map ⟨y,hy⟩ = v.map ⟨y,hy⟩) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      ∀ k l, SmallLink u a c ρ k → SmallLink v a c ρ l → k = l := by
  obtain ⟨δ,hδ,b⟩ := nearDisk same
  refine ⟨δ,hδ,?_⟩
  rintro ρ hρ lt k l ⟨e,_,m,em,km,hm⟩ ⟨e',_,m',em',lm,hm'⟩
  ext1 z
  rw [km,lm]
  obtain ⟨t,ht,hc,eq,rw₁⟩ := hm z
  obtain ⟨s,hs,hc',eq',rw₂⟩ := hm' z
  obtain rfl : t = s := Subtype.ext (eq.trans eq'.symm)
  have h := b t (by rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos hρ,
    mem_sphere_zero_iff_norm.mp z.property,mul_one]; exact lt) ht
  have me : m z = m' z := rw₁.trans ((congrArg (fun q => (c.trivialization q).2)
    (Subtype.ext h)).trans rw₂.symm)
  rw [me]
  exact Subtype.ext ((em _).trans (em' _).symm)

private lemma regularLink {d : C(Disk (r+3),X)}
    (hc : f (d (HObCo.Spec.center _)) ∈ c.baseSet)
    {U : Set X} (w : LiftOn f p U) (hu : U ∈ 𝓝 (d (HObCo.Spec.center _))) (ext : Extends w u)
    (Q : HObChange.Spec.Orientation (r+2)) (χ : Parities r f p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      ∀ k, SmallLink u d c ρ k → bit Q χ (d (HObCo.Spec.center _)) k = 0 := by
  obtain ⟨δ,hδ,h⟩ := nearDisk (a := d) (R := fun y => y ∈ U ∧ f y ∈ c.baseSet)
    (inter_mem hu (f.continuous.continuousAt.preimage_mem_nhds (c.isOpen_baseSet.mem_nhds hc)))
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  rintro ρ hρ lt k ⟨e,_,m,_,km,hm⟩
  have norm (t : Disk (r+3)) : ‖ρ • t.val‖ ≤ ρ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp t.property)
  let g : C(Disk (r+3),Disk (r+3)) :=
    ⟨fun t => ⟨ρ • t.val,mem_closedBall_zero_iff.mpr ((norm t).trans (lt_min_iff.mp lt).2.le)⟩,
      by fun_prop⟩
  have inside (t) := h (g t) ((norm t).trans_lt (lt_min_iff.mp lt).1)
  let q : C(Disk (r+3),U) := ⟨fun t => ⟨d (g t),(inside t).1⟩,by fun_prop⟩
  let b : C(Disk (r+3),p ⁻¹' c.baseSet) :=
    ⟨fun t => ⟨w.map (q t),by change p (w.map (q t)) ∈ c.baseSet; rw [w.over]; exact (inside t).2⟩,
      by fun_prop⟩
  let l := (⟨fun t => e (c.trivialization (b t)).2, by fun_prop⟩ :
    C(Disk (r+3),HTransport.Spec.Fiber p (f (d (HObCo.Spec.center _)))))
  have he (z) : l (boundaryInclusion _ z) = k z := by
    rw [km]
    obtain ⟨t,ht,ht',eq,me⟩ := hm z
    have eq' : g (boundaryInclusion _ z) = t := Subtype.ext eq.symm
    rw [me]
    exact congrArg (fun y => e (c.trivialization y).2) (Subtype.ext
      (ext (q _) ⟨d t,ht⟩ (congrArg d eq')))
  let pres : CubeSpherePresentation (r+1) :=
    ⟨Q.q,Q.pole,Q.quotient.surjective,fun z => (Q.boundary z).mpr,
      fun z t eq => (Q.injective z t eq).imp_right fun hz =>
        ⟨(Q.boundary z).mp hz,(Q.boundary t).mp (eq.symm.trans hz)⟩⟩
  have eq := (HObCo.bounds_iff pres k).mp ⟨l,he⟩
  exact (congrArg (fun a => χ _ _ (Additive.ofMul a)) eq).trans (map_zero _)

/-- The other punctures can be arbitrary. The links there cancel in the
comparison since the two sections agree on their punctured neighborhoods. -/
theorem changeOneLink [CWStructure X] {A : Subcomplex X} [Fintype P]
    {mark : P ↪ Relative A (r+3)} {embed : X → F}
    {s t : LiftOn f p (HObCo.Spec.stage A (r+3))}
    {Q : HObChange.Spec.Orientation (r+2)} {χ : Parities r f p} {b b' : ZMod 2}
    (centres : ∀ x, characteristic X (r+3) (mark x).val (HObCo.Spec.center _) = x.val)
    (hu : LinkFormula N j embed mark s u Q χ b)
    (hv : LinkFormula N j embed mark t v Q χ b')
    (charts : P → LocalChart p (Injections N j)) (hc : ∀ x, f x.val ∈ (charts x).baseSet)
    (i : P) {U : Set X} (w : LiftOn f p U) (hw : U ∈ 𝓝 i.val) (he : Extends w u)
    (drop : DropAt (r+3) embed v i.val (charts i))
    (same : ∀ x : P, x ≠ i → ∀ᶠ y in 𝓝 x.val, ∀ hy : y ∈ Pᶜ,
      u.map ⟨y,hy⟩ = v.map ⟨y,hy⟩) :
    b' = b + 1 := by
  classical
  let d := fun x : P => characteristic X (r+3) (mark x).val
  let y := fun x : P => d x (HObCo.Spec.center _)
  have sizes (x : P) : ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ε → ∀ k l,
      SmallLink u (d x) (charts x) ρ k → SmallLink v (d x) (charts x) ρ l →
      bit Q χ (y x) k = 0 ∧ x = i ∨ k = l ∧ x ≠ i := by
    by_cases eq : x = i
    · subst x
      obtain ⟨ε,hε,h⟩ := regularLink (d := d i) (c := charts i)
        (by rw [show d i (HObCo.Spec.center _) = i.val from centres i]; exact hc i) w
        (by rw [show d i (HObCo.Spec.center _) = i.val from centres i]; exact hw) he Q χ
      exact ⟨ε,hε,fun ρ a b k _ e _ => Or.inl ⟨h ρ a b k e,rfl⟩⟩
    · obtain ⟨ε,hε,h⟩ := commonLink (a := d x) (c := charts x) (u := u) (v := v)
        (by rw [show d x (HObCo.Spec.center _) = x.val from centres x]; exact same x eq)
      exact ⟨ε,hε,fun ρ a b k l e g => Or.inr ⟨h ρ a b k l e g,eq⟩⟩
  choose ε pos good using sizes
  obtain ⟨δ,hδ,m⟩ := hu charts hc
  obtain ⟨η,hη,m'⟩ := hv charts hc
  let ρ := fun x => min (min (δ x) (η x)) (ε x)/2
  have hρ (x) : 0 < ρ x ∧ ρ x < δ x ∧ ρ x < η x ∧ ρ x < ε x := by
    have h := lt_min (lt_min (hδ x) (hη x)) (pos x)
    have g := lt_min_iff.mp (half_lt_self h)
    exact ⟨half_pos h,(lt_min_iff.mp g.1).1,(lt_min_iff.mp g.1).2,g.2⟩
  obtain ⟨k,hk,ek⟩ := m ρ (fun x => ⟨(hρ x).1,(hρ x).2.1⟩)
  obtain ⟨l,hl,el⟩ := m' ρ (fun x => ⟨(hρ x).1,(hρ x).2.2.1⟩)
  rw [ek,el,← show (∑ x : P, if x = i then (1 : ZMod 2) else 0) = 1 by simp,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases good x (ρ x) (hρ x).1 (hρ x).2.2.2 _ _ (hk x).1 (hl x).1 with ⟨z,rfl⟩|⟨eq,ne⟩
  · rw [ite_eq_left rfl,z,zero_add]
    exact (hl x).2.2 drop
  · rw [ite_eq_right ne,add_zero,eq]


theorem flipExtension [FirstCountableTopology B] [ParacompactSpace B] [T2Space B]
    {embed : X → F} {D : Set X} (h : OnPair N j r embed D)
    (fin : P.Finite) (dis : Disjoint P D)
    (V : OrdinaryBundle (Injections N j) B E) (f : C(X,B)) :
    let p : C(E,B) := ⟨V.proj,V.continuous_proj⟩
    ∀ (s t : LiftOn f p D) (u v : LiftOn f p Pᶜ), Extends s u → Extends t v →
      ∀ (i : P) {U : Set X} (w : LiftOn f p U), U ∈ 𝓝 i.val → Extends w u →
      (∃ c : LocalChart p (Injections N j), f i.val ∈ c.baseSet ∧ DropAt (r+3) embed v i.val c) →
      (∀ x : P, x ≠ i → ∀ᶠ y in 𝓝 x.val, ∀ hy : y ∈ Pᶜ,
        u.map ⟨y,hy⟩ = v.map ⟨y,hy⟩) →
      (Fills t ↔ ¬ Fills s) := by
  classical
  intro p s t u v su tv i U w hw he drop same
  let := fin.fintype
  obtain ⟨cw,A,_,mark,_,cen,_,all⟩ := h P fin dis
  obtain ⟨L,a,ct,R,W,Q,e,χ,ev,_,_,_,_,_,obs⟩ := all V f i.val
  obtain ⟨α,_,_,_,ha,ka⟩ := obs s
  obtain ⟨β,_,_,_,hb,kb⟩ := obs t
  obtain ⟨_,_,_,lu⟩ := (ka u su).1
  obtain ⟨_,_,_,lv⟩ := (kb v tv).1
  obtain ⟨c,hc,hd⟩ := drop
  choose b bmem using fun x : P => V.covers (f x.val)
  let charts : P → LocalChart p (Injections N j) := Function.update b i c
  have cover (x : P) : f x.val ∈ (charts x).baseSet := by
    by_cases eq : x = i
    · subst x; simpa [charts] using hc
    · simpa [charts,eq] using (bmem x).2
  have eq := changeOneLink cen lu lv charts cover i w hw he (by simpa [charts] using hd) same
  rw [ha,hb,eq]
  exact (show ∀ x : ZMod 2, x + 1 = 0 ↔ ¬ x = 0 by decide) _

end IndexGeometry.TOP08.OddFrame

namespace IndexGeometry.TOP08.OddFrame
open OddSpec MonoSpec
open JointTopology.Bundles.Stages (Ambient)
open scoped ContDiff Topology
set_option maxHeartbeats 1200000
variable {j N n : ℕ} {θ : ℝ → ℝ} {R : ℝ}

def jet (θ : ℝ → ℝ) (R : ℝ) (p : Param j) : Sheet j →L[ℝ] Target j :=
  fderiv ℝ (kink θ R p.1) p.2

private theorem jetDiff (h : Cutoff θ) (hr : 2 < R) :
    Differentiable ℝ (jet (j := j) θ R) := by
  let g := fun p : Param j => kink (j := j) θ R p.1
  have hg : ContDiff ℝ ∞ (Function.uncurry g) :=
    (smoothK h hr).comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact (hg.fderiv (contDiff_snd (n := 1)) (by simp)).differentiable one_ne_zero

private theorem jetCenter (h : Cutoff θ) (hr : 2 < R) (x : Sheet j) :
    jet θ R (center j) x = ((0,x.2),0) := by
  let A := fun x : Sheet j => weight θ R x.1 x.2
  have ha := evenDiff A ((smoothA h hr).differentiable (by simp) 0)
    (by intro y; simp [A,weight,OddSpec.sq])
  have i := hasFDerivAt_id (𝕜 := ℝ) (0 : Sheet j)
  have d := ((i.fst.sub ((i.fst.const_mul (2*(1/2 : ℝ))).mul ha)).prodMk i.snd).prodMk
    ((ha.const_mul (1/2)).prodMk (((i.fst.const_mul (1/2)).mul ha).smul i.snd))
  unfold jet OddSpec.center
  erw [d.fderiv]
  norm_num [A,weight_zero h]

private theorem jetMotion (h : Cutoff θ) (hr : 2 < R) (v : Param j) :
    fderiv ℝ (jet θ R) (center j) v (1,0) =
      ((-2*v.1,0),-v.2.1,(1/2 : ℝ) • v.2.2) := by
  have d := (jetDiff h hr (center j)).hasFDerivAt.clm_apply
    (hasFDerivAt_const ((1,0) : Sheet j) (center j))
  have b := d.fst.snd
  have c := d.fst.fst.prodMk d.snd
  have be : (fun y : Param j => (jet θ R y (1,0)).1.2) = fun _ => 0 :=
    funext fun y => block h hr y (1,0)
  change HasFDerivAt (fun y => (jet θ R y (1,0)).1.2) _ _ at b
  rw [be] at b
  have ez := DFunLike.congr_fun (b.unique (hasFDerivAt_const (0 : V j) _)) v
  have ec := (DFunLike.congr_fun c.fderiv.symm v).trans ((jac h hr).2 v)
  simp only [ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,zero_apply,Prod.mk.injEq] at ec ez
  exact Prod.ext (Prod.ext ec.1 ez) ec.2

theorem kinkRank (h : Cutoff θ) (hr : 2 < R) (a : Ambient ℝ n ≃L[ℝ] Param j)
    (b : Sheet j ≃L[ℝ] Source j) (e : Target j ≃L[ℝ] Ambient ℝ N) :
    RankTransverse (fun x => b.arrowCongr e (jet θ R (center j + a x))) := by
  let D := b.arrowCongr e
  let A := fun x => D (jet θ R (center j + a x))
  have diff : Differentiable ℝ A := D.differentiable.comp
    ((jetDiff h hr).comp ((differentiable_const _).add a.differentiable))
  have zero (w) : A 0 w = e ((0,(b.symm w).2),0) := by
    change e (jet θ R (center j + a 0) (b.symm w)) = _
    rw [map_zero,add_zero,jetCenter h hr]
  refine ⟨Filter.Eventually.of_forall (fun x => (diff x).continuousAt),diff _,?_,?_⟩
  · let g := e.toLinearEquiv.toLinearMap.comp
      ((LinearMap.inl ℝ (Sheet j) (Sheet j)).comp (LinearMap.inr ℝ ℝ (V j)))
    have inj : Function.Injective g := fun _ _ eq => congrArg (fun y : Target j => y.1.2) (e.injective eq)
    have eq : imageSpace (A 0) = LinearMap.range g := by
      ext y
      constructor
      · rintro ⟨w,rfl⟩
        exact ⟨(b.symm w).2,(zero w).symm⟩
      · rintro ⟨z,rfl⟩
        exact ⟨b (0,z),by change A 0 _ = _; rw [zero,b.symm_apply_apply]; rfl⟩
    change Module.finrank ℝ (imageSpace (A 0)) = j
    rw [eq,← (LinearEquiv.ofInjective g inj).finrank_eq]
    simp [V]
  intro w hw ker y
  change A 0 w = 0 at ker
  rw [zero] at ker
  have hz : (b.symm w).2 = 0 := congrArg (fun q : Target j => q.1.2)
    (e.injective (ker.trans (map_zero e).symm))
  let s := (b.symm w).1
  have ew : b.symm w = s • ((1,0) : Sheet j) := Prod.ext (by simp [s]) (by simp [hz])
  have hs : s ≠ 0 := by
    intro z
    rw [z,zero_smul] at ew
    exact hw (b.symm.injective (ew.trans (map_zero _).symm))
  have ad := a.hasFDerivAt.const_add (center j) (x := 0)
  have jd := (jetDiff h hr (center j + a 0)).hasFDerivAt.comp 0 ad
  have dd := D.hasFDerivAt.comp 0 jd
  have motion (v : Param j) :
      fderiv ℝ A 0 (a.symm v) w = e (s • ((-2*v.1,0),-v.2.1,(1/2 : ℝ) • v.2.2)) := by
    unfold A
    erw [dd.fderiv]
    change e (fderiv ℝ (jet θ R) (center j + a 0) (a (a.symm v)) (b.symm w)) = _
    rw [map_zero,add_zero,a.apply_symm_apply,ew,map_smul,jetMotion h hr]
  obtain ⟨⟨⟨t,z⟩,u,q⟩,rfl⟩ := e.surjective y
  refine ⟨a.symm (-t/(2*s),-u/s,(2/s) • q),b (0,z),?_⟩
  change A 0 _ = _ - fderiv ℝ A 0 _ w
  rw [zero,b.symm_apply_apply,motion,← map_sub]
  apply congrArg e
  ext i <;> simp [smul_eq_mul] <;> field_simp <;> ring

end IndexGeometry.TOP08.OddFrame

namespace IndexGeometry.TOP08.OddFrame
open JointTopology.Bundles JointTopology.Bundles.Stages JointTopology.Homotopy
open HObCo.Spec MonoSpec OddSpec
open scoped Topology
set_option maxHeartbeats 1600000

/-- A movie with an inserted local kink reverses the extension test. The two
partial comparisons are allowed to share arbitrary old singularities. -/
theorem kinkMovie {r : ℕ} (hk : 3 ≤ r+2) (ho : Odd (r+2))
    {θ : ℝ → ℝ} {R : ℝ} (h : Cutoff θ) (hr : 2 < R)
    {B E : Type} [TopologicalSpace B] [TopologicalSpace E]
    [FirstCountableTopology B] [ParacompactSpace B] [T2Space B]
    (V : OrdinaryBundle (Injections (2*(r+2)) (r+1)) B E)
    (f : C(Movie (r+2),B)) (P : Set (Movie (r+2))) (fin : P.Finite)
    (dis : Disjoint P {x | Ends x}) :
    let p : C(E,B) := ⟨V.proj,V.continuous_proj⟩
    let emb := fun x : Movie (r+2) => ((x.1 : ℝ),x.2.val)
    ∀ (s t : LiftOn f p {x | Ends x}) (u v : LiftOn f p Pᶜ), Extends s u → Extends t v →
      ∀ (i : P) {U : Set (Movie (r+2))} (w : LiftOn f p U), U ∈ 𝓝 i.val → Extends w u →
      (∀ x : P, x ≠ i → ∀ᶠ y in 𝓝 x.val, ∀ hy : y ∈ Pᶜ,
        u.map ⟨y,hy⟩ = v.map ⟨y,hy⟩) →
      ∀ (c : LocalChart p (Injections (2*(r+2)) (r+1))), f i.val ∈ c.baseSet →
      ∀ (d : OpenPartialHomeomorph (Movie (r+2)) (Ambient ℝ (r+3))),
      i.val ∈ d.source → d i.val = 0 → ContDiffAt ℝ 1 (emb ∘ d.symm) 0 →
      Function.Injective (fderiv ℝ (emb ∘ d.symm) 0) →
      ∀ (a : Ambient ℝ (r+3) ≃L[ℝ] Param (r+1)) (b : Sheet (r+1) ≃L[ℝ] Source (r+1))
        (e : Target (r+1) ≃L[ℝ] Ambient ℝ (2*(r+2))),
      (∀ᶠ y in 𝓝 i.val, ∀ hy : y ∈ Pᶜ, ∀ hp : p (v.map ⟨y,hy⟩) ∈ c.baseSet,
        (c.trivialization ⟨v.map ⟨y,hy⟩,hp⟩).2.val =
          columns (b.arrowCongr e (jet θ R (OddSpec.center (r+1) + a (d y))))) →
      (Fills t ↔ ¬ Fills s) := by
  intro p emb s t u v su tv i U w hw he same c hc d hd dz cs inj a b e coords
  apply flipExtension (Mono.cylinderObstruction r hk ho) fin dis V f s t u v su tv i w hw he _ same
  exact ⟨c,hc,d,_,hd,dz,cs,inj,kinkRank h hr a b e,coords⟩

end IndexGeometry.TOP08.OddFrame

namespace IndexGeometry.TOP08.OddFrame
open Set Filter unitInterval
open scoped unitInterval Topology
set_option maxHeartbeats 800000

/-- Compress a homotopy over the punctured base into a band of width
tending to zero at the omitted point. The result omits just one point. -/
theorem puncturedComparison {Z E B : Type} [MetricSpace Z] [TopologicalSpace E] [TopologicalSpace B]
    (z : Z) (p : C(E,B)) (f : C(Z,B)) (u v : C(Z,E))
    (hu : ∀ x, p (u x) = f x) (hv : ∀ x, p (v x) = f x)
    (H : C(I × {x : Z // x ≠ z},E)) (h₀ : ∀ x, H (0,x) = u x.val)
    (h₁ : ∀ x, H (1,x) = v x.val) (hov : ∀ y, p (H y) = f y.2.val) :
    ∃ G : I × Z → E, ContinuousOn G {(t,x) | (t : I).val = 1/2 ∧ x = z}ᶜ ∧
      (∀ y, p (G y) = f y.2) ∧ (∀ x, G (0,x) = u x) ∧ ∀ x, G (1,x) = v x := by
  classical
  let a (y : I × Z) := 2*y.1.val - 1
  let d (y : I × Z) := min 1 (dist y.2 z)
  let t (y : I × Z) : I := projIcc 0 1 zero_le_one ((a y + d y)/(2*d y))
  let G (y : I × Z) := if h : y.2 ≠ z then H (t y,⟨y.2,h⟩)
    else if a y ≤ 0 then u y.2 else v y.2
  have ca : Continuous a := by unfold a; fun_prop
  have cd : Continuous d := by unfold d; fun_prop
  have pos (y : I × Z) (h : y.2 ≠ z) : 0 < d y := lt_min zero_lt_one (dist_pos.mpr h)
  have np (y : I × Z) : 0 ≤ d y := le_min zero_le_one dist_nonneg
  have left (y) (h : a y ≤ -d y) : G y = u y.2 := by
    by_cases e : y.2 ≠ z
    · have ht : t y = 0 := projIcc_eq_zero.mpr
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [np y]))
      simp [G,e,ht,h₀]
    · simp [G,e,show a y ≤ 0 by linarith [np y]]
  have right (y) (h : d y < a y) : G y = v y.2 := by
    by_cases e : y.2 ≠ z
    · have ht : t y = 1 := projIcc_eq_one.mpr
        ((le_div_iff₀ (by linarith [pos y e] : 0 < 2*d y)).mpr (by linarith))
      simp [G,e,ht,h₁]
    · simp [G,e,show ¬ a y ≤ 0 by linarith [np y]]
  refine ⟨G,?_,?_,?_,?_⟩
  · intro y hy
    apply ContinuousAt.continuousWithinAt
    by_cases e : y.2 ≠ z
    · have ct : ContinuousAt t y := continuous_projIcc.continuousAt.comp
        ((ca.add cd).continuousAt.div (continuous_const.mul cd).continuousAt
          (by dsimp; linarith [pos y e]))
      have near : ∀ᶠ w : I × Z in 𝓝 y, w.2 ≠ z :=
        continuous_snd.continuousAt.eventually (isOpen_ne.mem_nhds e)
      let q (w : I × Z) : {x : Z // x ≠ z} := if h : w.2 ≠ z then ⟨w.2,h⟩ else ⟨y.2,e⟩
      have cq : ContinuousAt q y := by
        apply Topology.IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr
        apply continuous_snd.continuousAt.congr
        filter_upwards [near] with w hw using by simp [q,hw]
      apply (H.continuous.continuousAt.comp (ct.prodMk cq)).congr
      filter_upwards [near] with w hw using by simp [G,q,hw]
    · push Not at e
      have dz : d y = 0 := by simp [d,e]
      have nz : a y ≠ 0 := fun he => hy ⟨by unfold a at he; linarith,e⟩
      rcases lt_or_gt_of_ne nz with h|h
      · apply (u.continuous.comp continuous_snd).continuousAt.congr
        filter_upwards [(isOpen_lt ca cd.neg).mem_nhds (show a y < -d y by linarith)]
          with w hw using (left w (le_of_lt hw)).symm
      · apply (v.continuous.comp continuous_snd).continuousAt.congr
        filter_upwards [(isOpen_lt cd ca).mem_nhds (show d y < a y by linarith)]
          with w hw using (right w hw).symm
  · intro y
    unfold G
    split
    · exact hov _
    · split <;> first | exact hu _ | exact hv _
  · intro x
    exact left _ (by simp [a,d])
  · intro x
    by_cases e : x ≠ z
    · have ht : t (1,x) = 1 := projIcc_eq_one.mpr
        ((le_div_iff₀ (by linarith [pos (1,x) e] : 0 < 2*d (1,x))).mpr
          (by simp [a]; linarith [show d (1,x) ≤ 1 from min_le_left _ _]))
      simp [G,e,ht,h₁]
    · simp [G,e,a]
end IndexGeometry.TOP08.OddFrame

open IndexGeometry.TOP05.BordismSpec
open scoped Manifold ContDiff Topology unitInterval
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.OddFrame
abbrev Coord (M : Manifold) := Fin M.dim → ℝ
variable {P M : Manifold}
set_option maxHeartbeats 900000

private theorem localSmooth {f : P → M} {x : P} (hx : P.model.IsInteriorPoint x)
    (hf : Smooth P M f) :
    ContDiffAt ℝ ∞ (writtenInExtChartAt P.model M.model x f) (extChartAt P.model x x) := by
  have ht := ModelWithCorners.isInteriorPoint_iff.mp hx
  have d := (contMDiffOn_extChartAt_symm («I» := P.model) (n := ∞) x _
    (interior_subset ht)).contMDiffAt (mem_interior_iff_mem_nhds.mp ht)
  have e := (hf _).comp _ d
  have he : (f ∘ (extChartAt P.model x).symm) (extChartAt P.model x x) = f x := by simp
  apply contMDiffAt_iff_contDiffAt.mp
  exact (contMDiffAt_extChartAt' («I» := M.model) (x := f x)
    (by rw [he]; exact mem_chart_source _ _)).comp _ e

theorem isolatedPair {f g : P → M} {x y : P} (hd : M.dim = 2*P.dim)
    (hx : P.model.IsInteriorPoint x) (hy : P.model.IsInteriorPoint y)
    (hf : Smooth P M f) (hg : Smooth P M g) (eq : f x = g y)
    (onto : ∀ a : Coord M, ∃ v w : Coord P,
      @id (Coord M) (mfderiv P.model M.model f x v) -
      @id (Coord M) (mfderiv P.model M.model g y w) = a) :
    ∀ᶠ q : P × P in 𝓝 (x,y), f q.1 = g q.2 → q = (x,y) := by
  let c := extChartAt P.model x
  let d := extChartAt P.model y
  let F := writtenInExtChartAt P.model M.model x f
  let G := writtenInExtChartAt P.model M.model y g
  let a := (c x,d y)
  let D := fun z : Coord P × Coord P => F z.1 - G z.2
  have cf : ContDiffAt ℝ ∞ F (c x) := localSmooth hx hf
  have cg : ContDiffAt ℝ ∞ G (d y) := localSmooth hy hg
  have cd : ContDiffAt ℝ ∞ D a :=
    (cf.comp a contDiffAt_fst).sub (cg.comp a contDiffAt_snd)
  have deriv := (((cf.differentiableAt (by simp)).hasFDerivAt.comp (f := Prod.fst) a hasFDerivAt_fst).sub
    ((cg.differentiableAt (by simp)).hasFDerivAt.comp (f := Prod.snd) a hasFDerivAt_snd))
  have surj : Function.Surjective (fderiv ℝ D a) := by
    unfold D
    erw [deriv.fderiv]
    intro z
    obtain ⟨v,w,h⟩ := onto z
    rw [((hf x).mdifferentiableAt (by simp)).mfderiv_abuse,
      ((hg y).mdifferentiableAt (by simp)).mfderiv_abuse,
      fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hx),
      fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hy)] at h
    exact ⟨(v,w),h⟩
  have dim : Module.finrank ℝ (Coord P × Coord P) = Module.finrank ℝ (Coord M) := by
    simp [Coord,Module.finrank_prod,hd,two_mul]
  let L := (LinearEquiv.ofBijective (fderiv ℝ D a).toLinearMap
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr surj,surj⟩).toContinuousLinearEquiv
  have der : HasFDerivAt D L.toContinuousLinearMap a := (cd.differentiableAt (by simp)).hasFDerivAt
  let E := cd.toOpenPartialHomeomorph D der (by simp)
  have hE : a ∈ E.source := cd.mem_toOpenPartialHomeomorph_source der (by simp)
  have hc : ContinuousAt (fun z : P × P => (c z.1,d z.2)) (x,y) :=
    ((continuousAt_extChartAt («I» := P.model) x).comp (f := Prod.fst) continuousAt_fst).prodMk
      ((continuousAt_extChartAt («I» := P.model) y).comp (f := Prod.snd) continuousAt_snd)
  filter_upwards [hc.preimage_mem_nhds (E.open_source.mem_nhds hE),
    continuousAt_fst.preimage_mem_nhds (extChartAt_source_mem_nhds («I» := P.model) x),
    continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds («I» := P.model) y)] with q hq h₁ h₂ e
  have same : (c q.1,d q.2) = a := by
    apply E.injOn hq hE
    change D (c q.1,d q.2) = D a
    have h₃ : c.symm (c q.1) = q.1 := c.left_inv h₁
    have h₄ : d.symm (d q.2) = q.2 := d.left_inv h₂
    have h₅ : c.symm (c x) = x := c.left_inv (mem_extChartAt_source _)
    have h₆ : d.symm (d y) = y := d.left_inv (mem_extChartAt_source _)
    change extChartAt M.model (f x) (f (c.symm (c q.1))) -
        extChartAt M.model (g y) (g (d.symm (d q.2))) =
        extChartAt M.model (f x) (f (c.symm (c x))) -
        extChartAt M.model (g y) (g (d.symm (d y)))
    rw [h₃,h₄,h₅,h₆,e,eq,sub_self,sub_self]
  exact Prod.ext (c.injOn h₁ (mem_extChartAt_source _) (congrArg Prod.fst same))
    (d.injOn h₂ (mem_extChartAt_source _) (congrArg Prod.snd same))

theorem countPairs {f g : P → M} (hd : M.dim = 2*P.dim)
    (closed : Closed P) (hf : Smooth P M f) (hg : Smooth P M g)
    (s : Set (P × P)) (coinc : ∀ q ∈ s, f q.1 = g q.2)
    (onto : ∀ q ∈ s, ∀ a : Coord M, ∃ v w : Coord P,
      @id (Coord M) (mfderiv P.model M.model f q.1 v) -
      @id (Coord M) (mfderiv P.model M.model g q.2 w) = a) :
    s.Countable := by
  have int (x : P) : P.model.IsInteriorPoint x := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    change x ∉ P.model.boundary P
    rw [closed.2]; simp
  have ds : IsDiscrete s := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    rintro ⟨x,y⟩ h
    have ev := isolatedPair hd (int x) (int y) hf hg (coinc _ h) (onto _ h)
    obtain ⟨U,hu,op,m⟩ := mem_nhds_iff.mp ev
    exact ⟨U,op,eq_singleton_iff_unique_mem.mpr ⟨⟨m,h⟩,fun q hq => hu hq.1 (coinc q hq.2)⟩⟩
  let := isDiscrete_iff_discreteTopology.mp ds
  exact countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)


theorem outside [Nonempty P] (hp : 0 < P.dim) (s : Set P) (hs : s.Countable) :
    ∃ x, x ∉ s := by
  let x : P := Classical.arbitrary _
  let e := extChartAt P.model x
  let : Nonempty (Fin P.dim) := ⟨⟨0,hp⟩⟩
  obtain ⟨y,hy,hn⟩ := ((hs.image e).dense_compl ℝ).inter_open_nonempty _
    isOpen_interior (interior_extChartAt_target_nonempty («I» := P.model) x)
  exact ⟨e.symm y,fun he => hn ⟨_,he,e.right_inv (interior_subset hy)⟩⟩

section Charts
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev Patch (P : Manifold) (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] :=
  PartialDiffeomorph 𝓘(ℝ,D) P.model D P ∞

def insideChart (x : P) : Patch P (Coord P) := by
  let c := extChartAt P.model x
  refine { c.symm.restr (interior c.target) with
    open_source := ?_
    open_target := ?_
    contMDiffOn_toFun := ?_
    contMDiffOn_invFun := ?_ }
  · change IsOpen (c.target ∩ interior c.target)
    rw [inter_eq_self_of_subset_right interior_subset]
    exact isOpen_interior
  · change IsOpen (c.source ∩ c ⁻¹' interior c.target)
    exact (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source _) isOpen_interior
  · intro y hy
    exact (contMDiffOn_extChartAt_symm x y hy.1).mono inter_subset_left
  · intro y hy
    exact (contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using
      (show y ∈ (extChartAt P.model x).source from hy.1))).contMDiffWithinAt

private lemma localPatch {F : D → E} {L : D ≃L[ℝ] E}
    (h : ∀ᶠ z in 𝓝 (0 : D), ContDiffAt ℝ ∞ F z)
    (d : HasFDerivAt F L.toContinuousLinearMap 0) :
    ∃ p : PartialDiffeomorph 𝓘(ℝ,D) 𝓘(ℝ,E) D E ∞, 0 ∈ p.source ∧ ∀ z, p z = F z := by
  have c := h.self_of_nhds
  let e := c.toOpenPartialHomeomorph F d (by simp)
  have he : 0 ∈ e.source := c.mem_toOpenPartialHomeomorph_source d (by simp)
  have inv : (fderiv ℝ F 0).IsInvertible := ⟨L,d.fderiv.symm⟩
  obtain ⟨U,hu,op,m⟩ := mem_nhds_iff.mp
    (h.and ((c.continuousAt_fderiv (by simp)).eventually inv.eventually_nhds))
  let b := e.restrOpen U op
  have fwd : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ b b.source := by
    intro z hz
    exact (contMDiffAt_iff_contDiffAt.mpr (hu hz.2).1).contMDiffWithinAt
  have bwd : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ b.symm b.target := by
    intro y hy
    obtain ⟨c',l,eq⟩ := hu (b.map_target hy).2
    have der : HasFDerivAt F l.toContinuousLinearMap (b.symm y) := by
      rw [eq]
      exact (c'.differentiableAt (by simp)).hasFDerivAt
    exact (contMDiffAt_iff_contDiffAt.mpr (b.contDiffAt_symm hy der c')).contMDiffWithinAt
  exact ⟨⟨b.toPartialEquiv,b.open_source,b.open_target,fwd,bwd⟩,⟨he,m⟩,fun _ => rfl⟩

private theorem completeColumns (L : D →L[ℝ] E) (inj : Function.Injective L)
    (dim : Module.finrank ℝ E = 2 * Module.finrank ℝ D) :
    ∃ (C : D →L[ℝ] E) (e : (D × D) ≃L[ℝ] E), ∀ z, e z = L z.1 + C z.2 := by
  let R := LinearMap.range L.toLinearMap
  obtain ⟨Q,hq⟩ := R.exists_isCompl
  let l := LinearEquiv.ofInjective L.toLinearMap inj
  have hr : Module.finrank ℝ D = Module.finrank ℝ R := l.finrank_eq
  have hq' := Submodule.finrank_add_eq_of_isCompl hq
  let q := LinearEquiv.ofFinrankEq (R := ℝ) D Q (by omega)
  let e := (l.prodCongr q).trans (Submodule.prodEquivOfIsCompl R Q hq)
  exact ⟨(Q.subtype.comp q.toLinearMap).toContinuousLinearMap,e.toContinuousLinearEquiv,fun _ => rfl⟩

private theorem atPoint (x : P) (hx : P.model.IsInteriorPoint x)
    (l : D ≃L[ℝ] Coord P) : ∃ p : Patch P D, 0 ∈ p.source ∧ p 0 = x := by
  let c := extChartAt P.model x
  obtain ⟨p,hp,ep⟩ := localPatch (F := fun z => c x + l z) (L := l)
    (Eventually.of_forall fun z => by fun_prop) (l.hasFDerivAt.const_add _)
  have e : p 0 = c x := by rw [ep,map_zero,add_zero]
  refine ⟨p.trans (insideChart x),⟨hp,?_⟩,?_⟩
  · change p 0 ∈ (insideChart x).source
    rw [e]
    exact ⟨c.map_source (mem_extChartAt_source x),ModelWithCorners.isInteriorPoint_iff.mp hx⟩
  · change c.symm (p 0) = x
    rw [e,c.left_inv (mem_extChartAt_source x)]

theorem straighten {x : P} (hx : P.model.IsInteriorPoint x)
    (l : D ≃L[ℝ] Coord P) {f : P → M} (hf : Immersion P M f)
    (hy : M.model.IsInteriorPoint (f x)) (hd : M.dim = 2*P.dim) :
    ∃ (a : Patch P D) (b : Patch M (D × D)), a 0 = x ∧ b 0 = f x ∧
      0 ∈ a.source ∧ 0 ∈ b.source ∧ ∀ᶠ z in 𝓝 (0 : D), f (a z) = b (z,0) := by
  obtain ⟨a,ha,ea⟩ := atPoint x hx l
  let c := (insideChart (f x)).symm
  have h0 : f (a 0) ∈ c.source := by
    rw [ea]
    exact ⟨mem_extChartAt_source _,ModelWithCorners.isInteriorPoint_iff.mp hy⟩
  let F := c ∘ f ∘ a
  have near : ∀ᶠ z in 𝓝 (0 : D), z ∈ a.source ∧ f (a z) ∈ c.source :=
    (a.open_source.eventually_mem ha).and (((hf.1 _).continuousAt.comp
      (a.mdifferentiableAt (by simp) ha).continuousAt).eventually (c.open_source.eventually_mem h0))
  have sm : ∀ᶠ z in 𝓝 (0 : D), ContDiffAt ℝ ∞ F z := by
    filter_upwards [near] with z hz
    exact contMDiffAt_iff_contDiffAt.mp
      (((c.isLocalDiffeomorphAt _ _ _ hz.2).contMDiffAt).comp z
      ((hf.1 _).comp z (a.isLocalDiffeomorphAt _ _ _ hz.1).contMDiffAt))
  have inj : Function.Injective (fderiv ℝ F 0) := by
    have da := a.mdifferentiableAt (by simp) ha
    have df := (hf.1 (a 0)).mdifferentiableAt (by simp)
    have dc := c.mdifferentiableAt (by simp) h0
    have i : Function.Injective (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,Coord M) F 0) := by
      unfold F
      rw [mfderiv_comp 0 dc (df.comp _ da),mfderiv_comp 0 df da]
      exact ((c.isLocalDiffeomorphAt _ _ _ h0).mfderivToContinuousLinearEquiv
        (by simp)).injective.comp ((hf.2 _).comp
          ((a.isLocalDiffeomorphAt _ _ _ ha).mfderivToContinuousLinearEquiv (by simp)).injective)
    rw [mfderiv_eq_fderiv] at i
    exact i
  have dim : Module.finrank ℝ (Coord M) = 2*Module.finrank ℝ D := by
    rw [l.toLinearEquiv.finrank_eq]
    simp [Coord,hd]
  obtain ⟨C,L,hL⟩ := completeColumns (fderiv ℝ F 0) inj dim
  let G (z : D × D) := F z.1 + C z.2
  have gs : ∀ᶠ z in 𝓝 (0 : D × D), ContDiffAt ℝ ∞ G z := by
    filter_upwards [(continuousAt_fst (p := (0 : D × D))).eventually sm] with z hz
    exact (hz.comp z contDiffAt_fst).add (C.contDiff.contDiffAt.comp z contDiffAt_snd)
  have dg : HasFDerivAt G L.toContinuousLinearMap 0 := by
    have e : L.toContinuousLinearMap =
        (fderiv ℝ F 0).comp (ContinuousLinearMap.fst ℝ D D) +
          C.comp (ContinuousLinearMap.snd ℝ D D) := ContinuousLinearMap.ext hL
    rw [e]
    exact (((sm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp
      (f := Prod.fst) 0 hasFDerivAt_fst).add
      (C.hasFDerivAt.comp (f := Prod.snd) 0 hasFDerivAt_snd))
  obtain ⟨g,hg,eg⟩ := localPatch gs dg
  let b := g.trans c.symm
  have e (z : D) (hz : f (a z) ∈ c.source) : b (z,0) = f (a z) := by
    change c.symm (g (z,0)) = _
    rw [eg]
    simp only [G,map_zero,add_zero]
    exact c.toPartialEquiv.left_inv hz
  refine ⟨a,b,ea,(e _ h0).trans (congrArg f ea),ha,⟨hg,?_⟩,?_⟩
  · change g 0 ∈ c.target
    rw [eg]
    simp only [G,Prod.fst_zero,Prod.snd_zero,map_zero,add_zero]
    exact c.toPartialEquiv.map_source h0
  · exact near.mono fun z hz => (e z hz.2).symm

def zoom (a : Patch P D) {t : ℝ} (ht : t ≠ 0) : Patch P D :=
  let e : D ≃L[ℝ] D :=
    { toFun := (t • ·)
      invFun := (t⁻¹ • ·)
      map_add' := smul_add t
      map_smul' := fun c v => smul_comm t c v
      left_inv := fun v => inv_smul_smul₀ ht v
      right_inv := fun v => smul_inv_smul₀ ht v
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  e.toDiffeomorph.toPartialDiffeomorph.trans a

theorem zoom_apply (a : Patch P D) {t : ℝ} (ht : t ≠ 0) (v : D) :
    zoom a ht v = a (t • v) := rfl

theorem zoom_source (a : Patch P D) {t : ℝ} (ht : t ≠ 0) (v : D) :
    v ∈ (zoom a ht).source ↔ t • v ∈ a.source :=
  ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩

private lemma shrink {K U : Set D} (hK : IsCompact K) (hU : U ∈ 𝓝 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ K, t • z ∈ U := by
  obtain ⟨W,sub,op,m⟩ := mem_nhds_iff.mp hU
  obtain ⟨u,v,ou,_,hu,hv,h⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:ℝ))) hK
    (op.preimage (show Continuous (fun z : ℝ × D => z.1 • z.2) by fun_prop))
    (by rintro ⟨s,z⟩ ⟨rfl : s = 0,_⟩; simpa using m)
  exact (ou.eventually_mem (hu (mem_singleton _))).mono fun t ht z hz =>
    sub (h (show (t,z) ∈ u ×ˢ v from ⟨ht,hv hz⟩))

variable {n : ℕ}
structure Room (u : Fin n → C(P,M)) (i : Fin n) (K : Set D) (T : Set (D × D)) where
  a : Patch P D
  b : Patch M (D × D)
  src : K ⊆ a.source
  tgt : T ⊆ b.source
  inside : ∀ z ∈ T, b z ∈ M.model.interior M
  sheet : ∀ z ∈ K, u i (a z) = b (z,0)
  separate : ∀ z ∈ T, ∀ l x, u l x = b z → l = i ∧ z.2 = 0 ∧ z.1 ∈ a.source ∧ a z.1 = x

private theorem separate [CompactSpace P] (u : Fin n → C(P,M)) (i : Fin n)
    (x : P) (only : ∀ l y, u l y = u i x → l = i ∧ y = x)
    {W : Set P} (hW : W ∈ 𝓝 x) :
    ∀ᶠ z in 𝓝 (u i x), ∀ l y, u l y = z → l = i ∧ y ∈ W := by
  obtain ⟨U,sub,op,m⟩ := mem_nhds_iff.mp hW
  let f (p : Fin n × P) := u p.1 p.2
  have cf : Continuous f := by
    rw [continuous_prod_of_discrete_left]
    exact fun l => (u l).continuous
  have cl := (isOpen_discrete ({i} : Set (Fin n))).prod op
  have k := (cl.isClosed_compl.isCompact.image cf).isClosed
  have h : u i x ∈ (f '' ({i} ×ˢ U)ᶜ)ᶜ := by
    rintro ⟨⟨l,y⟩,h,e⟩
    obtain ⟨rfl,rfl⟩ := only l y e
    exact h ⟨rfl,m⟩
  filter_upwards [k.isOpen_compl.mem_nhds h] with z hz l y e
  have hy : (l,y) ∈ ({i} ×ˢ U) := by
    by_contra hn
    exact hz ⟨(l,y),hn,e⟩
  exact ⟨hy.1,sub hy.2⟩

theorem makeRoom [CompactSpace P] (u : Fin n → C(P,M)) (i : Fin n)
    (x : P) (only : ∀ l y, u l y = u i x → l = i ∧ y = x)
    (hx : P.model.IsInteriorPoint x) (l : D ≃L[ℝ] Coord P)
    (hf : Immersion P M (u i)) (hy : M.model.IsInteriorPoint (u i x))
    (hd : M.dim = 2*P.dim) {K : Set D} {T : Set (D × D)}
    (hK : IsCompact K) (hT : IsCompact T) :
    Nonempty (Room (P := P) (M := M) u i K T) := by
  obtain ⟨a,b,ea,eb,ha,hb,sheet⟩ := straighten hx l hf hy hd
  let U := {z : D | z ∈ a.source ∧ (z,0) ∈ b.source ∧ u i (a z) = b (z,0)}
  have hu : U ∈ 𝓝 0 := inter_mem (a.open_source.mem_nhds ha)
    (inter_mem ((continuous_id.prodMk (continuous_const (y := (0 : D)))).continuousAt.preimage_mem_nhds
      (b.open_source.mem_nhds hb)) sheet)
  have ht : x ∈ a.target := ea ▸ a.toPartialEquiv.map_source ha
  have ca : ContinuousAt a.symm x := (a.symm.mdifferentiableAt (by simp) ht).continuousAt
  have ax : a.symm x = 0 := by rw [← ea]; exact a.toPartialEquiv.left_inv ha
  have hw : a.target ∩ a.symm ⁻¹' U ∈ 𝓝 x :=
    inter_mem (a.open_target.mem_nhds ht) (ca.preimage_mem_nhds (by rw [ax]; exact hu))
  let W := {z | z ∈ b.source ∧ b z ∈ M.model.interior M ∧
    ∀ l y, u l y = b z → l = i ∧ y ∈ a.target ∩ a.symm ⁻¹' U}
  have hw' : W ∈ 𝓝 0 := by
    refine inter_mem (b.open_source.mem_nhds hb) ?_
    apply (b.mdifferentiableAt (by simp) hb).continuousAt.preimage_mem_nhds
      (t := M.model.interior M ∩ {z | ∀ l y, u l y = z → l = i ∧ y ∈ a.target ∩ a.symm ⁻¹' U})
    rw [eb]
    exact inter_mem ((M.model.isOpen_interior (n := ∞) (by simp)).mem_nhds hy)
      (separate u i x only hw)
  obtain ⟨t,⟨h₁,h₂⟩,ht⟩ := (((shrink hK hu).and (shrink hT hw')).filter_mono
    (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))).and self_mem_nhdsWithin |>.exists
  have nz : t ≠ 0 := ht
  refine ⟨zoom a nz,zoom b nz,fun z hz => (zoom_source a nz z).mpr (h₁ z hz).1,
    fun z hz => (zoom_source b nz z).mpr (h₂ z hz).1,fun z hz => (h₂ z hz).2.1,?_,?_⟩
  · intro z hz
    rw [zoom_apply,zoom_apply,Prod.smul_mk,smul_zero]
    exact (h₁ z hz).2.2
  · intro z hz m y e
    obtain ⟨hi,hy,hw⟩ := (h₂ z hz).2.2 m y e
    subst m
    obtain ⟨hys,hbs,eq⟩ := (show a.symm y ∈ U from hw)
    have ay : a (a.symm y) = y := a.toPartialEquiv.right_inv hy
    rw [ay,e,zoom_apply] at eq
    have h := b.toPartialEquiv.injOn (h₂ z hz).1 hbs eq
    have h₃ : t • z.1 = a.symm y := congrArg Prod.fst h
    have h₄ : t • z.2 = 0 := congrArg Prod.snd h
    exact ⟨rfl,(smul_eq_zero.mp h₄).resolve_left nz,(zoom_source a nz _).mpr (h₃.symm ▸ hys),
      by rw [zoom_apply,h₃,ay]⟩
end Charts
end IndexGeometry.TOP08.OddFrame

open scoped Manifold ContDiff Topology unitInterval
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.OddFrame
open OddSpec MiddleSpec
variable {P M : Manifold} {n j : ℕ} {u : Fin n → C(P,M)} {i : Fin n}
set_option maxHeartbeats 1200000

theorem singlePoint [Nonempty P] (hp : 0 < P.dim) (cl : Closed P) (hd : M.dim = 2*P.dim)
    (u : Fin n → C(P,M)) (pos : Position P M (fun i => u i)) (i : Fin n) :
    ∃ x : P, ∀ l y, u l y = u i x → l = i ∧ y = x := by
  let s (l : Fin n) := {q : P × P | (i,q.1) ≠ (l,q.2) ∧ u i q.1 = u l q.2}
  have count (l) : (s l).Countable := by
    apply countPairs hd cl (pos.1 i).1.1 (pos.1 l).1.1 _ (fun _ h => h.2)
    intro q h
    let z : Fin 2 → Fin n × P := ![(i,q.1),(l,q.2)]
    have inj : Function.Injective z := by
      intro a b e
      fin_cases a <;> fin_cases b
      · rfl
      · exact (h.1 e).elim
      · exact (h.1 e.symm).elim
      · rfl
    have eq : ∀ a b, u (z a).1 (z a).2 = u (z b).1 (z b).2 := by
      intro a b
      fin_cases a <;> fin_cases b
      · rfl
      · exact h.2
      · exact h.2.symm
      · rfl
    exact pos.2.1 z inj eq
  obtain ⟨x,hx⟩ := outside hp _ (countable_iUnion fun l => (count l).image Prod.fst)
  refine ⟨x,fun l y e => ?_⟩
  have eq : (i,x) = (l,y) := by
    by_contra ne
    exact hx (mem_iUnion.mpr ⟨l,(x,y),⟨ne,e.symm⟩,rfl⟩)
  exact Prod.mk.inj eq.symm

namespace Insert
variable {θ : ℝ → ℝ}
def disk (j : ℕ) (b : ℝ) := {z : Sheet j | OddSpec.sq z.1 z.2 ≤ b}
def core (j : ℕ) := {z : Sheet j | OddSpec.sq z.1 z.2 < 49}
def swept (j : ℕ) (θ : ℝ → ℝ) :=
  (fun q : I × Sheet j => kink θ 3 q.1 q.2) '' (univ ×ˢ disk j 49)

theorem diskCompact (j : ℕ) {b : ℝ} (hb : b ≤ 49) : IsCompact (disk j b) := by
  apply (isCompact_closedBall (0 : Sheet j) 7).of_isClosed_subset
  · exact isClosed_le (by unfold OddSpec.sq; fun_prop) continuous_const
  rintro ⟨s,z⟩ hz
  change s^2 + ∑ i, z i ^ 2 ≤ b at hz
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
  refine max_le ?_ ((pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 7)).mpr ?_)
  · rw [Real.norm_eq_abs,abs_le]
    have : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    constructor <;> nlinarith
  intro i
  have : z i ^ 2 ≤ ∑ a, z a ^ 2 := Finset.single_le_sum (f := fun a => z a ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith [sq_nonneg s]

abbrev Site (u : Fin n → C(P,M)) (i : Fin n) (j : ℕ) (θ : ℝ → ℝ) :=
  Room (P := P) (M := M) u i (disk j 49) (swept j θ)

theorem site [Nonempty P] (cl : Closed P) (dim : P.dim = j+1) (hd : M.dim = 2*P.dim)
    (h : Cutoff θ) (u : Fin n → C(P,M)) (pos : Position P M (fun i => u i)) (i : Fin n) :
    Nonempty (Site (P := P) (M := M) u i j θ) := by
  let := cl.1
  obtain ⟨x,hx⟩ := singlePoint (by omega) cl hd u pos i
  have int : P.model.IsInteriorPoint x := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    change x ∉ P.model.boundary P
    rw [cl.2]; simp
  have de : Module.finrank ℝ (Sheet j) = Module.finrank ℝ (Coord P) := by
    simp [Sheet,V,Coord,Module.finrank_prod,dim,add_comm]
  apply makeRoom u i x hx int (ContinuousLinearEquiv.ofFinrankEq de)
    (pos.1 i).1 ((pos.1 i).2 x) hd (diskCompact _ le_rfl)
  have c : Continuous (fun q : I × Sheet j => kink θ 3 q.1 q.2) :=
    (localKink j θ h 3 (by norm_num)).1.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  exact (isCompact_univ.prod (diskCompact _ le_rfl)).image c

variable (r : Site (P := P) (M := M) u i j θ)
def patch := r.a '' core j
lemma src {z : Sheet j} (hz : z ∈ core j) : z ∈ r.a.source := r.src ((show OddSpec.sq z.1 z.2 < 49 from hz).le)
lemma sweptMem {z : Sheet j} (hz : z ∈ core j) (t : I) : kink θ 3 t z ∈ swept j θ :=
  ⟨(t,z),⟨mem_univ _,(show OddSpec.sq z.1 z.2 < 49 from hz).le⟩,rfl⟩

lemma patchOpen : IsOpen (patch r) := by
  apply r.a.toOpenPartialHomeomorph.isOpen_image_of_subset_source _ (fun _ => src r)
  exact isOpen_lt (by unfold OddSpec.sq; fun_prop) continuous_const

open Classical in
def movie (t : I) (x : P) : M :=
  if x ∈ patch r then r.b (kink θ 3 t (r.a.symm x)) else u i x

theorem onPatch (t : I) {z : Sheet j} (hz : z ∈ core j) :
    movie r t (r.a z) = r.b (kink θ 3 t z) := by
  have eq : r.a.symm (r.a z) = z := r.a.toPartialEquiv.left_inv (src r hz)
  rw [movie,ite_eq_left (show r.a z ∈ patch r from ⟨z,hz,rfl⟩),eq]

theorem initial (h : Cutoff θ) (x : P) : movie r 0 x = u i x := by
  by_cases hx : x ∈ patch r
  · obtain ⟨z,hz,rfl⟩ := hx
    erw [onPatch r _ hz,(localKink j θ h 3 (by norm_num)).2.1 (0,z) (.inl rfl)]
    exact (r.sheet z (show OddSpec.sq z.1 z.2 < 49 from hz).le).symm
  · exact ite_eq_right hx

theorem unchanged (h : Cutoff θ) {x : P} (hx : x ∉ patch r) :
    ∀ᶠ y in 𝓝 x, ∀ t, movie r t y = u i y := by
  have sub : disk j 36 ⊆ core j :=
    fun _ hz => lt_of_le_of_lt (show OddSpec.sq _ _ ≤ 36 from hz) (by norm_num : (36:ℝ) < 49)
  have kc := (diskCompact j (by norm_num : (36:ℝ) ≤ 49)).image_of_continuousOn
    (r.a.contMDiffOn.continuousOn.mono (show disk j 36 ⊆ r.a.source from fun _ hz => src r (sub hz)))
  filter_upwards [kc.isClosed.isOpen_compl.mem_nhds (show x ∈ (r.a '' disk j 36)ᶜ from
    fun e => hx (image_mono sub e))] with y hy t
  by_cases e : y ∈ patch r
  · obtain ⟨z,hz,rfl⟩ := e
    have low : ¬ OddSpec.sq z.1 z.2 ≤ 36 := fun h' => hy ⟨z,h',rfl⟩
    have lb : 4 * (3:ℝ)^2 ≤ OddSpec.sq z.1 z.2 := by linarith
    rw [onPatch r t hz,(localKink j θ h 3 (by norm_num)).2.1 (t,z) (.inr lb)]
    exact (r.sheet z (show OddSpec.sq z.1 z.2 < 49 from hz).le).symm
  · exact ite_eq_right e

theorem continuousMovie (h : Cutoff θ) : Continuous fun y : I × P => movie r y.1 y.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,x⟩
  by_cases hx : x ∈ patch r
  · obtain ⟨z,hz,rfl⟩ := hx
    have ca := (r.a.symm.mdifferentiableAt (by simp) (r.a.toPartialEquiv.map_source (src r hz))).continuousAt
    have cb := (r.b.mdifferentiableAt (by simp) (r.tgt (sweptMem hz t))).continuousAt
    have ck := (localKink j θ h 3 (by norm_num)).1.continuous
    have d : ContinuousAt (fun y : I × P => kink θ 3 y.1 (r.a.symm y.2)) (t,r.a z) :=
      ck.continuousAt.comp
        (((continuous_subtype_val.comp continuous_fst).continuousAt).prodMk
          (ca.comp (f := Prod.snd) continuousAt_snd))
    have eq : r.a.symm (r.a z) = z := r.a.toPartialEquiv.left_inv (src r hz)
    have e : ContinuousAt (fun y : I × P => r.b (kink θ 3 y.1 (r.a.symm y.2))) (t,r.a z) :=
      (show ContinuousAt r.b (kink θ 3 t (r.a.symm (r.a z))) by rw [eq]; exact cb).comp (f := fun y : I × P => kink θ 3 y.1 (r.a.symm y.2)) d
    apply e.congr
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((patchOpen r).mem_nhds (show r.a z ∈ patch r from ⟨z,hz,rfl⟩))] with y hy
    exact (ite_eq_left (show y.2 ∈ patch r from hy)).symm
  · apply ((u i).continuous.comp continuous_snd).continuousAt.congr
    filter_upwards [continuousAt_snd.eventually (unchanged r h hx)] with y hy using (hy y.1).symm

theorem interiorMovie (pos : Position P M (fun l => u l)) (t : I) (x : P) :
    movie r t x ∈ M.model.interior M := by
  by_cases hx : x ∈ patch r
  · obtain ⟨z,hz,rfl⟩ := hx
    rw [onPatch r t hz]
    exact r.inside _ (sweptMem hz t)
  · rw [movie,ite_eq_right hx]
    exact (pos.1 i).2 x

theorem smoothMovie (h : Cutoff θ) (pos : Position P M (fun l => u l)) (t : I) :
    Smooth P M (movie r t) := by
  intro x
  by_cases hx : x ∈ patch r
  · obtain ⟨z,hz,rfl⟩ := hx
    have ca := (r.a.symm.isLocalDiffeomorphAt _ _ _
      (r.a.toPartialEquiv.map_source (src r hz))).contMDiffAt
    have cb := (r.b.isLocalDiffeomorphAt _ _ _ (r.tgt (sweptMem hz t))).contMDiffAt
    have ck : ContDiff ℝ ∞ (kink (j := j) θ 3 t) :=
      (localKink j θ h 3 (by norm_num)).1.comp ((contDiff_const (c := t.val)).prodMk contDiff_id)
    have eq : r.a.symm (r.a z) = z := r.a.toPartialEquiv.left_inv (src r hz)
    apply (cb.comp_of_eq (ck.contMDiff.contMDiffAt.comp _ ca)
      (show kink θ 3 t (r.a.symm (r.a z)) = _ by rw [eq])).congr_of_eventuallyEq
    filter_upwards [(patchOpen r).mem_nhds (show r.a z ∈ patch r from ⟨z,hz,rfl⟩)]
      with y hy using ite_eq_left hy
  · exact ((pos.1 i).1.1 x).congr_of_eventuallyEq ((unchanged r h hx).mono fun _ e => e t)

theorem localDerivative (h : Cutoff θ) (pos : Position P M (fun l => u l))
    (t : I) {z : Sheet j} (hz : z ∈ core j) (v : Sheet j) :
    @id (Coord M) (mfderiv P.model M.model (movie r t) (r.a z)
      (mfderiv 𝓘(ℝ,Sheet j) P.model r.a z v)) =
    @id (Coord M) (mfderiv 𝓘(ℝ,Target j) M.model r.b (kink θ 3 t z)
      (fderiv ℝ (kink θ 3 t) z v)) := by
  have da := r.a.mdifferentiableAt (by simp) (src r hz)
  have db := r.b.mdifferentiableAt (by simp) (r.tgt (sweptMem hz t))
  have dm := (smoothMovie r h pos t (r.a z)).mdifferentiableAt (by simp)
  have ck : ContDiff ℝ ∞ (kink (j := j) θ 3 t) :=
    (localKink j θ h 3 (by norm_num)).1.comp ((contDiff_const (c := t.val)).prodMk contDiff_id)
  have eq : movie r t ∘ r.a =ᶠ[𝓝 z] r.b ∘ kink θ 3 t := by
    have op : IsOpen (core j) := isOpen_lt (by unfold OddSpec.sq; fun_prop) continuous_const
    exact (op.eventually_mem hz).mono fun _ hy => onPatch r t hy
  have d := eq.mfderiv_eq (I' := M.model) («I» := 𝓘(ℝ,Sheet j))
  rw [mfderiv_comp z dm da, mfderiv_comp z db (ck.contMDiff.mdifferentiable (by simp) z),
    mfderiv_eq_fderiv] at d
  exact DFunLike.congr_fun d v

theorem movieImmersion (h : Cutoff θ) (pos : Position P M (fun l => u l)) (t : I)
    (x : P) (reg : ¬ (t.val = 1/2 ∧ x = r.a 0)) :
    Function.Injective (mfderiv P.model M.model (movie r t) x) := by
  by_cases hx : x ∈ patch r
  · obtain ⟨z,hz,rfl⟩ := hx
    have inj : Function.Injective (fderiv ℝ (kink θ 3 t) z) := by
      by_contra bad
      have e := (localKink j θ h 3 (by norm_num)).2.2.2.1 (t,z) |>.mp bad
      exact reg ⟨congrArg Prod.fst e,congrArg r.a (congrArg Prod.snd e)⟩
    have sa := ((r.a.isLocalDiffeomorphAt _ _ _ (src r hz)).mfderivToContinuousLinearEquiv
      (by simp)).surjective
    have ib := ((r.b.isLocalDiffeomorphAt _ _ _ (r.tgt (sweptMem hz t))).mfderivToContinuousLinearEquiv
      (by simp)).injective
    intro v w e
    obtain ⟨p,rfl⟩ := sa v
    obtain ⟨q,rfl⟩ := sa w
    exact congrArg _ (inj (ib (((localDerivative r h pos t hz p).symm.trans e).trans
      (localDerivative r h pos t hz q))))
  · have e : movie r t =ᶠ[𝓝 x] u i := (unchanged r h hx).mono fun _ e => e t
    rw [e.mfderiv_eq]
    exact (pos.1 i).1.2 x

theorem onlyDrop (h : Cutoff θ) (pos : Position P M (fun l => u l)) (t : I) (x : P) :
    ¬ Function.Injective (mfderiv P.model M.model (movie r t) x) ↔
      t.val = 1/2 ∧ x = r.a 0 := by
  refine ⟨fun hn => Classical.byContradiction fun ne => hn (movieImmersion r h pos t x ne),?_⟩
  rintro ⟨he,rfl⟩ inj
  have hz : (0 : Sheet j) ∈ core j := by norm_num [core,OddSpec.sq]
  have drop := (localKink j θ h 3 (by norm_num)).2.2.2.1 (t,0) |>.mpr (Prod.ext he rfl)
  apply drop
  intro p q eq
  have ia := ((r.a.isLocalDiffeomorphAt _ _ _ (src r hz)).mfderivToContinuousLinearEquiv
    (by simp)).injective
  apply ia
  apply inj
  exact ((localDerivative r h pos t hz p).trans (congrArg (mfderiv 𝓘(ℝ,Target j) M.model r.b (kink θ 3 t 0)) eq)).trans
    (localDerivative r h pos t hz q).symm

def family (l : Fin n) : P → M :=
  if l = i then movie r 1 else u l

def active (q : Fin n × P) : Prop := q.1 = i ∧ q.2 ∈ patch r

theorem off {q : Fin n × P} (hq : ¬ active r q) : family r q.1 q.2 = u q.1 q.2 := by
  by_cases e : q.1 = i
  · have hx : q.2 ∉ patch r := fun hx => hq ⟨e,hx⟩
    simp only [family,e,ite_true,movie,ite_eq_right hx]
  · simp [family,e]

def diff (f : P → M) (x : P) : Coord P →L[ℝ] Coord M := mfderiv P.model M.model f x

theorem offDeriv (h : Cutoff θ) {q : Fin n × P} (hq : ¬ active r q) :
    @Eq (Coord P →L[ℝ] Coord M) (mfderiv P.model M.model (family r q.1) q.2)
      (mfderiv P.model M.model (u q.1) q.2) := by
  change diff (P := P) (M := M) (family r q.1) q.2 = diff (P := P) (M := M) (u q.1) q.2
  by_cases e : q.1 = i
  · have hx : q.2 ∉ patch r := fun hx => hq ⟨e,hx⟩
    rw [e,show family r i = movie r 1 by simp [family]]
    have eq : movie r 1 =ᶠ[𝓝 q.2] u i := (unchanged r h hx).mono fun _ e => e 1
    exact eq.mfderiv_eq («I» := P.model) (I' := M.model)
  · simp [family,e]

theorem inPatch {q : Fin n × P} (hq : active r q) :
    ∃ z ∈ core j, q = (i,r.a z) := by
  obtain ⟨z,hz,e⟩ := hq.2
  exact ⟨z,hz,Prod.ext hq.1 e.symm⟩

theorem sameSheet {q w : Fin n × P} (hq : active r q)
    (eq : family r q.1 q.2 = family r w.1 w.2) : active r w := by
  by_contra hw
  obtain ⟨z,hz,rfl⟩ := inPatch r hq
  rw [off r hw] at eq
  simp only [family,ite_true,onPatch r 1 hz] at eq
  obtain ⟨e,ez,_,ey⟩ := r.separate _ (sweptMem hz 1) w.1 w.2 eq.symm
  have ha := congrArg Prod.fst ez
  change (1:ℝ)*weight θ 3 z.1 z.2 = 0 at ha
  rw [one_mul] at ha
  have h₁ : (kink θ 3 1 z).1 = z := by simp [kink,ha]
  rw [show (kink θ 3 (1 : I) z).1 = z from h₁] at ey
  exact hw ⟨e,z,hz,ey⟩

theorem collision {z w : Sheet j} (hz : z ∈ core j) (hw : w ∈ core j)
    (eq : family r i (r.a z) = family r i (r.a w)) :
    kink θ 3 1 z = kink θ 3 1 w := by
  simp only [family,ite_true,onPatch r 1 hz,onPatch r 1 hw] at eq
  exact r.b.toPartialEquiv.injOn (r.tgt (sweptMem hz 1)) (r.tgt (sweptMem hw 1)) eq

theorem transfer (h : Cutoff θ) (pos : Position P M (fun l => u l))
    {q w : Fin n × P} (hq : active r q) (hw : active r w) (ne : q ≠ w)
    (eq : family r q.1 q.2 = family r w.1 w.2) (v : Coord M) :
    ∃ a b : Coord P, @id (Coord M) (mfderiv P.model M.model (family r q.1) q.2 a) -
      @id (Coord M) (mfderiv P.model M.model (family r w.1) w.2 b) = v := by
  obtain ⟨z,hz,rfl⟩ := inPatch r hq
  obtain ⟨y,hy,rfl⟩ := inPatch r hw
  have e := collision r hz hy eq
  have nz : z ≠ y := fun h => ne (by rw [h])
  let D : Target j →L[ℝ] Coord M := mfderiv 𝓘(ℝ,Target j) M.model r.b (kink θ 3 1 z)
  have sur : Function.Surjective D :=
    ((r.b.isLocalDiffeomorphAt _ _ _ (r.tgt (sweptMem hz 1))).mfderivToContinuousLinearEquiv
      (by simp)).surjective
  obtain ⟨a,rfl⟩ := sur v
  obtain ⟨s,t,eq'⟩ := kinkTransverse h (by norm_num : (2:ℝ) < 3) z y nz e a
  refine ⟨mfderiv 𝓘(ℝ,Sheet j) P.model r.a z s,mfderiv 𝓘(ℝ,Sheet j) P.model r.a y t,?_⟩
  change diff (P := P) (M := M) (family r i) (r.a z) _ - diff (P := P) (M := M) (family r i) (r.a y) _ = _
  rw [show family r i = movie r 1 by simp [family]]
  change @id (Coord M) (mfderiv P.model M.model (movie r 1) (r.a z)
    (mfderiv 𝓘(ℝ,Sheet j) P.model r.a z s)) - @id (Coord M) (mfderiv P.model M.model (movie r 1) (r.a y)
    (mfderiv 𝓘(ℝ,Sheet j) P.model r.a y t)) = _
  rw [localDerivative r h pos 1 hz s,localDerivative r h pos 1 hy t,← eq',map_sub]
  have d : @Eq (Target j →L[ℝ] Coord M) D (mfderiv 𝓘(ℝ,Target j) M.model r.b (kink θ 3 1 y)) := by
    unfold D
    rw [e]
  exact congrArg (fun L : Target j →L[ℝ] Coord M =>
    D (fderiv ℝ (kink θ 3 1) z s) - L (fderiv ℝ (kink θ 3 1) y t)) d.symm

theorem endpoint (h : Cutoff θ) (pos : Position P M (fun l => u l)) :
    Position P M (family r) := by
  have whole (l) : Immersion P M (family r l) ∧ ∀ x, family r l x ∈ M.model.interior M := by
    by_cases e : l = i
    · rw [e,show family r i = movie r 1 by simp [family]]
      exact ⟨⟨smoothMovie r h pos 1,fun x => movieImmersion r h pos 1 x (by norm_num)⟩,
        interiorMovie r pos 1⟩
    · rw [show family r l = u l by simp [family,e]]
      exact pos.1 l
  refine ⟨whole,?_,?_⟩
  · intro z inj he v
    by_cases e : active r (z 0)
    · exact transfer r h pos e (sameSheet r e (he 0 1)) (inj.ne (by decide)) (he 0 1) v
    have offAll (a) : ¬ active r (z a) := fun ha => e (sameSheet r ha (he a 0))
    obtain ⟨s,t,eq⟩ := pos.2.1 z inj (fun a b => by
      dsimp only; rw [← off r (offAll a),← off r (offAll b)]; exact he a b) v
    refine ⟨s,t,?_⟩
    change diff (P := P) (M := M) (family r (z 0).1) (z 0).2 s -
      diff (P := P) (M := M) (family r (z 1).1) (z 1).2 t = _
    have d (a) : diff (P := P) (M := M) (family r (z a).1) (z a).2 =
        diff (P := P) (M := M) (u (z a).1) (z a).2 := offDeriv r h (offAll a)
    rw [d,d]; exact eq
  · intro z inj he
    by_cases e : active r (z 0)
    · choose y hy ey using fun a => inPatch r (sameSheet r e (he 0 a))
      have uniq (a : Fin 3) (ha : a ≠ 0) : y a = (-(y 0).1,0) := by
        have ne : y 0 ≠ y a := fun e => ha (inj (by rw [ey a,ey 0,e]))
        have ec := he 0 a
        rw [ey 0,ey a] at ec
        obtain ⟨s,_,e₁,e₂⟩ := kinkPair h (by norm_num : (2:ℝ) < 3) _ _ ne
          (collision r (hy 0) (hy a) ec)
        rw [e₁,e₂]
      exact (show (1:Fin 3) ≠ 2 by decide) (inj (by rw [ey 1,ey 2,uniq 1 (by decide),uniq 2 (by decide)]))
    have offAll (a) : ¬ active r (z a) := fun ha => e (sameSheet r ha (he a 0))
    exact pos.2.2 z inj (fun a b => by
      dsimp only; rw [← off r (offAll a),← off r (offAll b)]; exact he a b)

def lastMap (h : Cutoff θ) : C(P,M) :=
  ⟨movie r 1,(continuousMovie r h).comp (continuous_const.prodMk continuous_id)⟩

def track (h : Cutoff θ) : (u i).Homotopy (lastMap r h) :=
  ⟨⟨fun y => movie r y.1 y.2,continuousMovie r h⟩,initial r h,fun _ => rfl⟩

theorem positioned (h : Cutoff θ) (pos : Position P M (fun l => u l)) :
    Position P M (fun l => Function.update u i (lastMap r h) l) := by
  convert endpoint r h pos using 1
  funext l
  by_cases e : l = i <;> simp [e,lastMap,family]

end Insert
end IndexGeometry.TOP08.OddFrame

open scoped Manifold ContDiff Topology unitInterval
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.OddFrame.Insert
open OddSpec MiddleSpec
variable {P M : Manifold} {n j : ℕ} {u : Fin n → C(P,M)} {i : Fin n} {θ : ℝ → ℝ}
set_option maxHeartbeats 1200000

private lemma tangentGerm {f g : P → M} (p : TangentBundle P.model P) (h : f =ᶠ[𝓝 p.1] g) :
    tangentMap P.model M.model f p = tangentMap P.model M.model g p := by
  apply Bundle.TotalSpace.ext h.self_of_nhds
  simp only [tangentMap]
  rw [h.mfderiv_eq]
  rfl

theorem kinkTangent (h : Cutoff θ) :
    Continuous fun p : I × TangentBundle 𝓘(ℝ,Sheet j) (Sheet j) =>
      tangentMap 𝓘(ℝ,Sheet j) 𝓘(ℝ,Target j) (kink θ 3 p.1) p.2 := by
  let H := tangentBundleModelSpaceHomeomorph 𝓘(ℝ,Sheet j)
  let G := tangentBundleModelSpaceHomeomorph 𝓘(ℝ,Target j)
  let a (p : I × TangentBundle 𝓘(ℝ,Sheet j) (Sheet j)) : Param j := (p.1,p.2.1)
  have ca : Continuous a :=
    (continuous_subtype_val.comp continuous_fst).prodMk (H.continuous.fst.comp continuous_snd)
  have hd : Continuous (jet (j := j) θ 3) := by
    let g := fun p : Param j => kink (j := j) θ 3 p.1
    have hg : ContDiff ℝ ∞ (Function.uncurry g) :=
      (localKink j θ h 3 (by norm_num)).1.comp (contDiff_fst.fst.prodMk contDiff_snd)
    exact (hg.fderiv (contDiff_snd (n := 1)) (by simp)).continuous
  have c := G.symm.continuous.comp (((localKink j θ h 3 (by norm_num)).1.continuous.comp ca).prodMk
    ((hd.comp ca).clm_apply (H.continuous.snd.comp continuous_snd)))
  apply c.congr
  intro p
  simp only [tangentMap,mfderiv_eq_fderiv]
  rfl

variable (r : Site (P := P) (M := M) u i j θ)

theorem tangentMovie (h : Cutoff θ) (su : Smooth P M (u i)) :
    Continuous fun p : I × TangentBundle P.model P =>
      tangentMap P.model M.model (movie r p.1) p.2 := by
  have proj : Continuous (fun p : I × TangentBundle P.model P => p.2.1) :=
    (FiberBundle.continuous_proj _ _).comp continuous_snd
  rw [continuous_iff_continuousAt]
  rintro ⟨t,⟨x,v⟩⟩
  by_cases hx : x ∈ patch r
  · let f := tangentMap P.model 𝓘(ℝ,Sheet j) r.a.symm
    let g := tangentMap 𝓘(ℝ,Target j) M.model r.b
    let k := fun p : I × TangentBundle 𝓘(ℝ,Sheet j) (Sheet j) =>
      tangentMap 𝓘(ℝ,Sheet j) 𝓘(ℝ,Target j) (kink θ 3 p.1) p.2
    have ok (y : P) (hy : y ∈ patch r) (s : I) :
        y ∈ r.a.target ∧ kink θ 3 s (r.a.symm y) ∈ r.b.source := by
      obtain ⟨z,hz,rfl⟩ := hy
      rw [show r.a.symm (r.a z) = z from r.a.toPartialEquiv.left_inv (src r hz)]
      exact ⟨r.a.toPartialEquiv.map_source (src r hz),r.tgt (sweptMem hz s)⟩
    have cf : ContinuousAt f ⟨x,v⟩ :=
      (r.a.symm.isLocalDiffeomorphAt _ _ _ (ok x hx t).1).contMDiffAt.continuousAt_tangentMap
        (by simp)
    have cg : ContinuousAt g (k (t,f ⟨x,v⟩)) :=
      (r.b.isLocalDiffeomorphAt _ _ _ (ok x hx t).2).contMDiffAt.continuousAt_tangentMap (by simp)
    have c : ContinuousAt (fun p : I × TangentBundle P.model P => g (k (p.1,f p.2))) (t,⟨x,v⟩) :=
      cg.comp (x := (t,(⟨x,v⟩ : TangentBundle P.model P))) (g := g) (f := fun p : I × TangentBundle P.model P => k (p.1,f p.2))
        ((kinkTangent (j := j) h).continuousAt.comp (x := (t,(⟨x,v⟩ : TangentBundle P.model P))) (g := k) (f := fun p : I × TangentBundle P.model P => (p.1,f p.2))
          (continuousAt_fst.prodMk (cf.comp (x := (t,(⟨x,v⟩ : TangentBundle P.model P))) (g := f) (f := Prod.snd) continuousAt_snd)))
    apply c.congr
    filter_upwards [proj.continuousAt.preimage_mem_nhds ((patchOpen r).mem_nhds hx)] with p hp
    have py : p.2.1 ∈ patch r := hp
    have e : movie r p.1 =ᶠ[𝓝 p.2.1] r.b ∘ kink θ 3 p.1 ∘ r.a.symm :=
      ((patchOpen r).eventually_mem py).mono fun _ hy => ite_eq_left hy
    have da := r.a.symm.mdifferentiableAt (by simp) (ok _ py p.1).1
    have db := r.b.mdifferentiableAt (by simp) (ok _ py p.1).2
    have dk : ContDiff ℝ ∞ (kink (j := j) θ 3 p.1) :=
      (localKink j θ h 3 (by norm_num)).1.comp ((contDiff_const (c := p.1.val)).prodMk contDiff_id)
    have d := dk.contMDiff.mdifferentiable (by simp) (r.a.symm p.2.1)
    rw [tangentGerm p.2 e,tangentMap_comp_at _ db (d.comp _ da),tangentMap_comp_at _ d da]
  · have c : Continuous (tangentMap P.model M.model (u i)) := by
      exact su.continuous_tangentMap (by simp)
    apply (c.comp continuous_snd).continuousAt.congr
    filter_upwards [proj.continuousAt.eventually (eventually_eventually_nhds.mpr
      (unchanged r h hx))] with p hp
    exact (tangentGerm p.2 (f := movie r p.1) (g := u i) (hp.mono fun _ e => e p.1)).symm
end IndexGeometry.TOP08.OddFrame.Insert

namespace IndexGeometry.TOP08.OddFrame
open scoped Manifold Topology unitInterval
open Set Filter IndexGeometry.GEO12 TOP05.BordismSpec MiddleSpec OddSpec NormalSpec NormalMapSpec
set_option maxHeartbeats 1300000

section
variable {B D E Z : Type} [TopologicalSpace B] [TopologicalSpace Z]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Continuity of the unique coordinates of vectors in the moving image,
without choosing a global complement or a family of inverses. -/
theorem readContinuous {L : B → D →ₗ[ℝ] E}
    (hc : Continuous fun p : B × D => L p.1 p.2)
    (hi : ∀ b, Function.Injective (L b)) (f : Z → B) (hf : Continuous f)
    (u : Z → D) (hu : Continuous fun z => L (f z) (u z)) : Continuous u := by
  let a := fun b => (L b).toContinuousLinearMap
  have ca : Continuous a := continuous_clm_apply.mpr fun v =>
    hc.comp (continuous_id.prodMk continuous_const)
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨W,hw,_,r,cr,left⟩ := MiddleImmersion.Motion.localRetraction a
    (U := univ) ca.continuousOn (f z) univ_mem (hi _)
  apply (((cr.continuousAt hw).comp (x := z) hf.continuousAt).clm_apply hu.continuousAt).congr
  filter_upwards [hf.continuousAt.preimage_mem_nhds hw] with q hq using left (f q) hq (u q)
end

variable {k : ℕ} {X : TopCat.{0}} {A : NormalSpec.Oriented X}
    {R : Representative (2*k) A} {S : Sphere k}
    {F : Family R (I × S.P)} {L : I × S.P → Columns R}

def Compared (S : Sphere k) (hk : 3 ≤ k) (D : S.P → Coord S.P →ₗ[ℝ] V (2*k)) : Prop :=
  ∃ J : I × S.P → Coord S.P →ₗ[ℝ] V (2*k),
    Continuous (fun p : I × TangentBundle S.P.model S.P => J (p.1,p.2.1) p.2.2) ∧
    (∀ q, Function.Injective (J q)) ∧
    (∀ x v, J (0,x) v = radial S hk x v 0) ∧ ∀ x, J (1,x) = D x

def decode (R : Representative (2*k) A) (L : Columns R) : V R.b.ambient →ₗ[ℝ] V (2*k) :=
  L.leftInverse

def differential (R : Representative (2*k) A) (S : Sphere k) (u : S.P → R.M)
    (x : S.P) : Coord S.P →ₗ[ℝ] V R.b.ambient :=
  (derivative R.M R.b.emb (u x)).comp (mfderiv S.P.model R.M.model u x).toLinearMap

def readDiff (R : Representative (2*k) A) (S : Sphere k) (u : S.P → R.M)
    (L : S.P → Columns R) (x : S.P) :=
  (decode R (L x)).comp (differential R S u x)


lemma decode_left {L : Columns R} (inj : Function.Injective L) (w) :
    decode R L (L w) = w := LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj) _

lemma decode_right {L : Columns R} (inj : Function.Injective L) {w} (hw : w ∈ range L) :
    L (decode R L w) = w := by
  obtain ⟨v,rfl⟩ := hw
  rw [decode_left inj]

lemma read_spec {u : S.P → R.M} {L : S.P → Columns R}
    (a : ∀ x, Function.Injective (L x) ∧
      range (L x) = range (derivative R.M R.b.emb (u x))) (x v) :
    L x (readDiff R S u L x v) = differential R S u x v := by
  apply decode_right (a x).1
  rw [(a x).2]
  exact ⟨_,rfl⟩

theorem comparison_iff (hk : 3 ≤ k) {u : C(S.P,R.M)} {L : S.P → Columns R}
    (c : Continuous fun q : S.P × V (2*k) => L q.1 q.2)
    (a : ∀ x, Function.Injective (L x) ∧ range (L x) =
      range (derivative R.M R.b.emb (u x))) :
    Compares R S hk u L ↔ Compared S hk (readDiff R S u L) := by
  have proj : Continuous (fun p : I × TangentBundle S.P.model S.P => p.2.1) :=
    (FiberBundle.continuous_proj _ _).comp continuous_snd
  constructor
  · rintro ⟨J,cj,ij,j0,j1⟩
    let K := fun q : I × S.P => (decode R (L q.2)).comp (J q.1 q.2)
    have eq (t x v) : L x (K (t,x) v) = J t x v := by
      apply decode_right (a x).1
      rw [(a x).2]
      exact (ij t x).2 ⟨v,rfl⟩
    refine ⟨K,readContinuous c (fun x => (a x).1) _ proj _ ?_,?_,?_,?_⟩
    · exact cj.congr fun p => (eq _ _ _).symm
    · intro q v w e
      apply (ij q.1 q.2).1
      exact ((eq _ _ v).symm.trans (congrArg (L q.2) e)).trans (eq _ _ w)
    · intro x v
      apply (a x).1
      exact (eq 0 x v).trans (j0 x v)
    · intro x
      apply LinearMap.ext
      intro v
      exact congrArg (decode R (L x)) (j1 x v)
  · rintro ⟨K,ck,ik,k0,k1⟩
    refine ⟨fun t x => (L x).comp (K (t,x)),c.comp (proj.prodMk ck),?_,?_,?_⟩
    · intro t x
      refine ⟨(a x).1.comp (ik (t,x)),?_⟩
      rw [← (a x).2]
      rintro _ ⟨v,rfl⟩
      exact ⟨_,rfl⟩
    · exact fun x v => congrArg (L x) (k0 x v)
    · intro x v
      change L x (K (1,x) v) = differential R S u x v
      rw [k1]; exact read_spec a x v

def inFrame (R : Representative (2*k) A) (S : Sphere k) (g : I → S.P → R.M)
    (L : I × S.P → Columns R) (q : I × S.P) :=
  readDiff R S (g q.1) (fun x => L (q.1,x)) q.2

theorem frameContinuous (g : I → S.P → R.M)
    (cg : Continuous fun p : I × TangentBundle S.P.model S.P =>
      tangentMap S.P.model R.M.model (g p.1) p.2)
    (act : Actual R F L) (eq : ∀ y, F.u y = g y.1 y.2) :
    Continuous fun p : I × TangentBundle S.P.model S.P =>
      inFrame R S g L (p.1,p.2.1) p.2.2 := by
  have proj : Continuous (fun p : I × TangentBundle S.P.model S.P => (p.1,p.2.1)) :=
    continuous_fst.prodMk ((FiberBundle.continuous_proj _ _).comp continuous_snd)
  apply readContinuous act.1 (fun y => (act.2 y).1) _ proj
  have ce := ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,V R.b.ambient)).continuous.snd.comp
    (R.b.regular.1.continuous_tangentMap (by simp))).comp cg
  apply ce.congr
  intro p
  symm
  apply read_spec (R := R) (S := S) (u := g p.1) (L := fun x => L (p.1,x))
  intro x
  rw [← show F.u (p.1,x) = g p.1 x from eq _]
  exact act.2 _

theorem frameInjective (g : I → S.P → R.M)
    (act : Actual R F L) (eq : ∀ y, F.u y = g y.1 y.2) (q : I × S.P) :
    Function.Injective (inFrame R S g L q) ↔
    Function.Injective (mfderiv S.P.model R.M.model (g q.1) q.2) := by
  have a (x : S.P) : Function.Injective (L (q.1,x)) ∧ range (L (q.1,x)) =
      range (derivative R.M R.b.emb (g q.1 x)) := by
    rw [← show F.u (q.1,x) = g q.1 x from eq _]
    exact act.2 _
  constructor
  · intro inj v w h
    exact inj (congrArg ((decode R (L q)).comp (derivative R.M R.b.emb (g q.1 q.2))) h)
  · intro inj v w h
    apply inj
    apply R.b.regular.2.2 (g q.1 q.2)
    exact ((read_spec (S := S) a q.2 v).symm.trans (congrArg (L q) h)).trans (read_spec (S := S) a q.2 w)

/-- Comparison now has a fixed target space. All dependence on the chosen
actual frame goes into the coordinates of the differential. -/
def Switch : Prop :=
  ∀ (r : ℕ), let k := r+2
    ∀ (hk : 3 ≤ k), Odd k → ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X}
      (R : Representative (2*k) A) (S : Sphere k) {n : ℕ} (u : Fin n → C(S.P,R.M)),
      Position S.P R.M (fun i => u i) → ∀ i θ (h : Cutoff θ)
        (m : Insert.Site (P := S.P) (M := R.M) u i (r+1) θ)
        (F : Family R (I × S.P)), (∀ y, F.u y = Insert.movie m y.1 y.2) →
      ∀ L, Actual R F L →
        let D := inFrame R S (Insert.movie m) L
        Compared S hk (fun x => D (1,x)) ↔ ¬ Compared S hk (fun x => D (0,x))

theorem toggleOfSwitch (sw : Switch) : OddSpec.toggle := by
  intro k hk ho X A R S n u pos i
  obtain ⟨r,rfl⟩ : ∃ r, k = r+2 := ⟨k-2,by omega⟩
  have : Nonempty S.P := by
    let z : V (r+2+1) := Pi.single 0 1
    have hz : z ∈ range S.e := by
      rw [S.image]
      simp [z,Pi.single_apply]
    exact ⟨hz.choose⟩
  obtain ⟨θ,h⟩ := existsCutoff
  obtain ⟨m⟩ := Insert.site S.closed S.dim (R.dim.trans (by rw [S.dim])) h u pos i
  refine ⟨Insert.lastMap m h,Insert.track m h,Insert.positioned m h pos,
    fun y => Insert.interiorMovie m pos y.1 y.2,?_⟩
  intro F hf L act
  have step (t : I) (v : C(S.P,R.M)) (hv : ∀ x, Insert.movie m t x = v x) :
      Compares R S hk v (fun x => L (t,x)) ↔
        Compared S hk (fun x => inFrame R S (Insert.movie m) L (t,x)) := by
    have c : Continuous (fun q : S.P × V (2*(r+2)) => L (t,q.1) q.2) :=
      act.1.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
    have a (x : S.P) : Function.Injective (L (t,x)) ∧ range (L (t,x)) =
        range (derivative R.M R.b.emb (v x)) := by
      rw [← (hf (t,x)).trans (hv x)]
      exact act.2 _
    rw [comparison_iff hk c a]
    change Compared S hk _ ↔ Compared S hk (readDiff R S (Insert.movie m t) (fun x => L (t,x)))
    rw [show Insert.movie m t = v from funext hv]
  exact (step 1 _ (fun _ => rfl)).trans
    ((sw r hk ho R S u pos i θ h m F hf L act).trans (not_congr (step 0 _ (Insert.initial m h)).symm))

end IndexGeometry.TOP08.OddFrame

namespace IndexGeometry.TOP08.OddFrame.Insert
open scoped Manifold ContDiff Topology unitInterval
open Set Filter IndexGeometry.GEO12 TOP05.BordismSpec MiddleSpec OddSpec NormalSpec NormalMapSpec
set_option maxHeartbeats 1700000

/-- Moving linear coordinates recover the full spatial jet on the inserted disk. -/
theorem jetCoordinates {j n : ℕ} {X : TopCat.{0}} {A : NormalSpec.Oriented X}
    {R : Representative (2*(j+1)) A} {S : Sphere (j+1)}
    {u : Fin n → C(S.P,R.M)} {i : Fin n} {θ : ℝ → ℝ}
    (m : Site (P := S.P) (M := R.M) u i j θ)
    (h : Cutoff θ) (pos : Position S.P R.M (fun l => u l))
    {F : Family R (I × S.P)} {L : I × S.P → Columns R}
    (act : Actual R F L) (eq : ∀ y, F.u y = movie m y.1 y.2) :
    ∃ T : I × core j → Target j ≃ₗ[ℝ] V (2*(j+1)),
      Continuous (fun p : (I × core j) × Target j => T p.1 p.2) ∧
      Continuous (fun p : (I × core j) × V (2*(j+1)) => (T p.1).symm p.2) ∧
      ∀ (q : I × core j) (v : Sheet j),
        (T q).symm (inFrame R S (movie m) L (q.1,m.a q.2)
          (mfderiv 𝓘(ℝ,Sheet j) S.P.model m.a q.2 v)) =
          fderiv ℝ (kink θ 3 q.1) q.2 v := by
  let f (q : I × core j) : I × S.P := (q.1,m.a q.2)
  let g (q : I × core j) : Target j := kink θ 3 q.1 q.2
  let B (q : I × core j) : Target j →ₗ[ℝ] Coord R.M :=
    (mfderiv 𝓘(ℝ,Target j) R.M.model m.b (g q)).toLinearMap
  let E (q : I × core j) := derivative R.M R.b.emb (m.b (g q))
  let C (q : I × core j) := (decode R (L (f q))).comp ((E q).comp (B q))
  have srcB (q : I × core j) : g q ∈ m.b.source := m.tgt (sweptMem q.2.property q.1)
  have liftC (q : I × core j) (v) : L (f q) (C q v) = E q (B q v) := by
    apply decode_right (act.2 _).1
    rw [(act.2 _).2, eq]
    change _ ∈ range (derivative R.M R.b.emb (movie m q.1 (m.a q.2)))
    rw [onPatch m q.1 q.2.property]
    exact ⟨B q v,rfl⟩
  have inj (q) : Function.Injective (C q) := by
    intro v w e
    apply ((m.b.isLocalDiffeomorphAt _ _ _ (srcB q)).mfderivToContinuousLinearEquiv
      (by simp)).injective
    apply R.b.regular.2.2 (m.b (g q))
    exact ((liftC q v).symm.trans (congrArg (L (f q)) e)).trans (liftC q w)
  have dim : Module.finrank ℝ (Target j) = Module.finrank ℝ (V (2*(j+1))) := by
    simp [Target,Sheet,V,Module.finrank_prod]; omega
  let T q := LinearEquiv.ofBijective (C q)
    ⟨inj q,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp (inj q)⟩
  have cf : Continuous f := by
    have ca : Continuous (fun z : core j => m.a z) :=
      (m.a.toOpenPartialHomeomorph.continuousOn.mono (fun _ => src m)).domRestrict
    exact continuous_fst.prodMk (ca.comp continuous_snd)
  have cg : Continuous g := (localKink j θ h 3 (by norm_num)).1.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have cc : Continuous (fun p : (I × core j) × Target j => C p.1 p.2) := by
    apply readContinuous act.1 (fun y => (act.2 y).1) _ (cf.comp continuous_fst)
    let H := tangentBundleModelSpaceHomeomorph 𝓘(ℝ,Target j)
    have cb : Continuous (fun p : (I × core j) × Target j =>
        tangentMap 𝓘(ℝ,Target j) R.M.model m.b (H.symm (g p.1,p.2))) := by
      rw [continuous_iff_continuousAt]
      intro p
      exact ((m.b.isLocalDiffeomorphAt _ _ _ (srcB p.1)).contMDiffAt.continuousAt_tangentMap
        (x₀ := H.symm (g p.1,p.2)) (by simp)).comp (x := p) (f := fun z : (I × core j) × Target j => H.symm (g z.1,z.2))
          (H.symm.continuous.comp ((cg.comp continuous_fst).prodMk continuous_snd)).continuousAt
    have ce := ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,V R.b.ambient)).continuous.snd.comp
      (R.b.regular.1.continuous_tangentMap (by simp))).comp cb
    exact ce.congr fun p => (liftC p.1 p.2).symm
  refine ⟨T,cc,?_,?_⟩
  · apply readContinuous cc inj _ continuous_fst
    exact continuous_snd.congr fun p => ((T p.1).apply_symm_apply p.2).symm
  · intro q v
    apply (T q).symm_apply_eq.mpr
    change decode R (L (f q)) (derivative R.M R.b.emb (movie m q.1 (m.a q.2))
      (@id (Coord R.M) (mfderiv S.P.model R.M.model (movie m q.1) (m.a q.2)
      (mfderiv 𝓘(ℝ,Sheet j) S.P.model m.a q.2 v)))) = _
    rw [localDerivative m h pos q.1 q.2.property v, onPatch m q.1 q.2.property]
    rfl
end IndexGeometry.TOP08.OddFrame.Insert

namespace IndexGeometry.TOP08.OddFrame
open scoped Manifold ContDiff Topology unitInterval
open Set Filter IndexGeometry.GEO12 TOP05.BordismSpec MiddleSpec OddSpec IndexGeometry.TOP08.OddFrame.Insert

/-- The topological comparison involves a family of linear
maps on a sphere with one defect in explicit local coordinates. -/
def DefectParity : Prop :=
  ∀ (r : ℕ) (hk : 3 ≤ r+2), Odd (r+2) → ∀ (S : Sphere (r+2))
    (D : I × S.P → Coord S.P →ₗ[ℝ] V (2*(r+2))),
    Continuous (fun p : I × TangentBundle S.P.model S.P => D (p.1,p.2.1) p.2.2) →
    ∀ (a : Patch S.P (Sheet (r+1))), core (r+1) ⊆ a.source →
    (∀ t x, ¬ Function.Injective (D (t,x)) ↔ t.val = 1/2 ∧ x = a 0) →
    ∀ θ, Cutoff θ →
    ∀ T : I × core (r+1) → Target (r+1) ≃ₗ[ℝ] V (2*(r+2)),
      Continuous (fun p : (I × core (r+1)) × Target (r+1) => T p.1 p.2) →
      Continuous (fun p : (I × core (r+1)) × V (2*(r+2)) => (T p.1).symm p.2) →
      (∀ (q : I × core (r+1)) (v : Sheet (r+1)),
        (T q).symm (D (q.1,a q.2) (mfderiv 𝓘(ℝ,Sheet (r+1)) S.P.model a q.2 v)) =
          fderiv ℝ (kink θ 3 q.1) q.2 v) →
      (Compared S hk (fun x => D (1,x)) ↔ ¬ Compared S hk (fun x => D (0,x)))

theorem switchOfParity (parity : DefectParity) : Switch := by
  intro r k hk ho X A R S n u pos i θ h m F eq L act
  obtain ⟨T,c,d,e⟩ := jetCoordinates m h pos act eq
  refine parity r hk ho S _ (frameContinuous _ (tangentMovie m h (pos.1 i).1.1) act eq)
    m.a (fun _ => src m) ?_ θ h T c d e
  intro t x
  exact (not_congr (frameInjective _ act eq (t,x))).trans (onlyDrop m h pos t x)

end IndexGeometry.TOP08.OddFrame

namespace IndexGeometry.TOP08.OddFrame.Fields
open scoped Manifold ContDiff Topology unitInterval
open Set Filter IndexGeometry.GEO12 TOP05.BordismSpec JointTopology.Bundles
set_option maxHeartbeats 900000

structure Total (P : Manifold) (N : ℕ) where
  base : I × P
  op : Coord P →ₗ[ℝ] V N
  inj : Function.Injective op

variable {P : Manifold} {N : ℕ} {Z : Type} [TopologicalSpace Z]

def Plot (f : Z → Total P N) : Prop :=
  Continuous (fun z => (f z).base) ∧
  ∀ {W : Type} [TopologicalSpace W] (g : W → Z), Continuous g →
    ∀ v : W → Coord P, Continuous (fun w =>
      (⟨(f (g w)).base.2,v w⟩ : TangentBundle P.model P)) →
      Continuous (fun w => (f (g w)).op (v w))

instance : TopologicalSpace (Total P N) where
  IsOpen U := ∀ {W : Type} [TopologicalSpace W] (f : W → Total P N), Plot f → IsOpen (f ⁻¹' U)
  isOpen_univ := by intros; simp
  isOpen_inter _ _ h k := by intro W t f hf; exact (h f hf).inter (k f hf)
  isOpen_sUnion s h := by
    intro W t f hf
    rw [Set.sUnion_eq_biUnion,preimage_iUnion₂]
    exact isOpen_biUnion fun U hU => h U hU f hf

lemma Plot.cont {f : Z → Total P N} (h : Plot f) : Continuous f :=
  continuous_def.mpr fun _ ho => ho f h

lemma baseCont : Continuous (Total.base : Total P N → I × P) :=
  continuous_def.mpr fun _ ho _ _ _ hf => ho.preimage hf.1

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Frame (P : Manifold) (N : ℕ) (D E : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  U : Set (I × P)
  isOpen : IsOpen U
  a : U → D ≃ₗ[ℝ] Coord P
  b : U → V N ≃ₗ[ℝ] E
  ca : Continuous fun p : U × D => (⟨p.1.val.2,a p.1 p.2⟩ : TangentBundle P.model P)
  da : ∀ {W : Type} [TopologicalSpace W] (g : W → U), Continuous g →
    ∀ v : W → Coord P, Continuous (fun w => (⟨(g w).val.2,v w⟩ : TangentBundle P.model P)) →
      Continuous (fun w => (a (g w)).symm (v w))
  cb : Continuous fun p : U × V N => b p.1 p.2
  db : Continuous fun p : U × E => (b p.1).symm p.2

variable (c : Frame P N D E)
abbrev Above := (Total.base : Total P N → I × P) ⁻¹' c.U
def loc (x : Above c) : c.U := ⟨x.val.base,x.property⟩

lemma locCont : Continuous (loc c) := (baseCont.comp continuous_subtype_val).subtype_mk _

lemma onAbove {Y : Type} [TopologicalSpace Y] (k : Above c → Y)
    (test : ∀ {W : Type} [TopologicalSpace W] (f : W → Above c),
      Plot (fun w => (f w).val) → Continuous (k ∘ f)) : Continuous k := by
  have op : IsOpen (Above c) := c.isOpen.preimage baseCont
  rw [continuous_def]
  intro s hs
  suffices h : IsOpen ((↑) '' (k ⁻¹' s) : Set (Total P N)) by
    simpa using h.preimage (continuous_subtype_val (p := fun y => y ∈ Above c))
  intro W t f hf
  let A := f ⁻¹' Above c
  let l : A → Above c := fun x => ⟨f x,x.property⟩
  have p : Plot (fun x => (l x).val) := by
    refine ⟨hf.1.comp continuous_subtype_val,?_⟩
    intro X _ g hg v hv
    exact hf.2 _ hg.subtype_val v hv
  have o := (op.preimage hf.cont).isOpenMap_subtype_val _ (hs.preimage (test l p))
  convert o using 1
  ext w
  constructor
  · rintro ⟨y,hy,he⟩
    have hw : w ∈ A := show f w ∈ Above c from he ▸ y.property
    exact ⟨⟨w,hw⟩,show k (l ⟨w,hw⟩) ∈ s from (show l ⟨w,hw⟩ = y from Subtype.ext he.symm).symm ▸ hy,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨l x,hx,rfl⟩

end IndexGeometry.TOP08.OddFrame.Fields

namespace IndexGeometry.TOP08.OddFrame.Fields
open scoped Manifold ContDiff Topology unitInterval
open Set Filter IndexGeometry.GEO12 TOP05.BordismSpec JointTopology.Bundles
set_option maxHeartbeats 1000000
variable {P : Manifold} {N : ℕ} {Z : Type} [TopologicalSpace Z]
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ D]
variable (c : Frame P N D E)

abbrev Ops (D E : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] := {l : D →L[ℝ] E // Function.Injective l}

def read (x : Above c) : Ops D E :=
  let q := loc c x
  ⟨((c.b q).toLinearMap.comp (x.val.op.comp (c.a q).toLinearMap)).toContinuousLinearMap,
    (c.b q).injective.comp (x.val.inj.comp (c.a q).injective)⟩

def write (p : c.U × Ops D E) : Above c :=
  ⟨⟨p.1.val,(c.b p.1).symm.toLinearMap.comp (p.2.val.toLinearMap.comp (c.a p.1).symm.toLinearMap),
    (c.b p.1).symm.injective.comp (p.2.property.comp (c.a p.1).symm.injective)⟩,p.1.property⟩

lemma readCont : Continuous (read c) := by
  apply onAbove
  intro W t f hf
  have cl : Continuous (loc c ∘ f) := hf.1.subtype_mk _
  apply Continuous.subtype_mk
  apply continuous_clm_apply.mpr
  intro v
  have ct := c.ca.comp (cl.prodMk (continuous_const (y := v)))
  exact c.cb.comp (cl.prodMk (hf.2 id continuous_id _ ct))

lemma writeCont : Continuous (write c) := by
  apply Continuous.subtype_mk
  apply Plot.cont
  refine ⟨continuous_fst.subtype_val,?_⟩
  intro W t g hg v hv
  exact c.db.comp (hg.fst.prodMk (hg.snd.subtype_val.clm_apply (c.da _ hg.fst v hv)))

lemma total_ext {x y : Total P N} (e : x.base = y.base) (d : x.op = y.op) : x = y := by
  cases x; cases y; congr

def coordinates : Above c ≃ₜ c.U × Ops D E where
  toFun x := (loc c x,read c x)
  invFun := write c
  continuous_toFun := (locCont c).prodMk (readCont c)
  continuous_invFun := writeCont c
  left_inv x := by
    apply Subtype.ext
    have eq : (write c (loc c x,read c x)).val.op = x.val.op := by
      apply LinearMap.ext; intro v
      change (c.b (loc c x)).symm (c.b (loc c x) (x.val.op
        (c.a (loc c x) ((c.a (loc c x)).symm v)))) = _
      simp
    exact total_ext rfl eq
  right_inv p := by
    refine Prod.ext rfl ?_
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    change c.b p.1 ((c.b p.1).symm (p.2.val ((c.a p.1).symm (c.a p.1 v)))) = _
    simp

lemma evalCont {f : Z → Above c} (hf : Continuous f) (v : Z → Coord P)
    (hv : Continuous fun z => (⟨(f z).val.base.2,v z⟩ : TangentBundle P.model P)) :
    Continuous fun z => (f z).val.op (v z) := by
  have cl := (locCont c).comp hf
  apply (c.db.comp (cl.prodMk (((readCont c).comp hf).subtype_val.clm_apply
    (c.da _ cl v hv)))).congr
  intro z
  let q := loc c (f z)
  change (c.b q).symm (c.b q ((f z).val.op (c.a q ((c.a q).symm (v z))))) = _
  simp

end IndexGeometry.TOP08.OddFrame.Fields

namespace IndexGeometry.TOP08.OddFrame.Fields
open scoped Manifold ContDiff Topology unitInterval
open Set Filter IndexGeometry.GEO12 TOP05.BordismSpec JointTopology.Bundles
set_option maxHeartbeats 1000000
variable {P : Manifold} {N : ℕ} {Z : Type} [TopologicalSpace Z]
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def chartFrame (a : Patch P D) (U : Set (I × P)) (ho : IsOpen U)
    (hu : ∀ q : U, q.val.2 ∈ a.target)
    (b : U → V N ≃ₗ[ℝ] E)
    (cb : Continuous fun p : U × V N => b p.1 p.2)
    (db : Continuous fun p : U × E => (b p.1).symm p.2) : Frame P N D E := by
  let z (q : U) := a.symm q.val.2
  have mem (q : U) : z q ∈ a.source := a.toPartialEquiv.map_target (hu q)
  have eq (q : U) : a (z q) = q.val.2 := a.toPartialEquiv.right_inv (hu q)
  have cz : Continuous z := a.symm.toOpenPartialHomeomorph.continuousOn.comp_continuous
    continuous_subtype_val.snd hu
  let A (q : U) : D ≃ₗ[ℝ] Coord P :=
    ((a.isLocalDiffeomorphAt _ _ _ (mem q)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  refine ⟨U,ho,A,b,?_,?_,cb,db⟩
  · let H := tangentBundleModelSpaceHomeomorph 𝓘(ℝ,D)
    have c : Continuous fun p : U × D => tangentMap 𝓘(ℝ,D) P.model a (H.symm (z p.1,p.2)) := by
      rw [continuous_iff_continuousAt]
      intro p
      exact ((a.isLocalDiffeomorphAt _ _ _ (mem p.1)).contMDiffAt.continuousAt_tangentMap
        (x₀ := H.symm (z p.1,p.2)) (by simp)).comp (x := p)
          (f := fun w : U × D => H.symm (z w.1,w.2))
          (H.symm.continuous.comp ((cz.comp continuous_fst).prodMk continuous_snd)).continuousAt
    apply c.congr
    intro p
    apply Bundle.TotalSpace.ext (eq p.1)
    rfl
  · intro W _ g cg v cv
    have c : Continuous fun w => tangentMap P.model 𝓘(ℝ,D) a.symm
        (⟨(g w).val.2,v w⟩ : TangentBundle P.model P) := by
      rw [continuous_iff_continuousAt]
      intro w
      exact ((a.symm.isLocalDiffeomorphAt _ _ _ (hu (g w))).contMDiffAt.continuousAt_tangentMap
        (x₀ := ⟨(g w).val.2,v w⟩) (by simp)).comp (x := w)
          (f := fun r => (⟨(g r).val.2,v r⟩ : TangentBundle P.model P)) cv.continuousAt
    apply ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,D)).continuous.snd.comp c).congr
    intro w
    apply (A (g w)).eq_symm_apply.mpr
    have e : a ∘ a.symm =ᶠ[𝓝 (g w).val.2] id :=
      (a.open_target.eventually_mem (hu (g w))).mono fun _ h => a.toPartialEquiv.right_inv h
    have d := e.mfderiv_eq («I» := P.model) (I' := P.model)
    rw [mfderiv_comp (g w).val.2 (f := a.symm) (a.mdifferentiableAt (by simp) (mem (g w)))
      (a.symm.mdifferentiableAt (by simp) (hu (g w))),mfderiv_id] at d
    exact DFunLike.congr_fun d (v w)

variable [FiniteDimensional ℝ D]

theorem evaluation (atlas : ∀ x : I × P, ∃ c : Frame P N D E, x ∈ c.U)
    {f : Z → Total P N} (hf : Continuous f) (v : Z → Coord P)
    (hv : Continuous fun z => (⟨(f z).base.2,v z⟩ : TangentBundle P.model P)) :
    Continuous fun z => (f z).op (v z) := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨c,hc⟩ := atlas (f z).base
  apply ContinuousOn.continuousAt (s := f ⁻¹' Above c) _ ((c.isOpen.preimage (baseCont.comp hf)).mem_nhds hc)
  rw [continuousOn_iff_continuous_domRestrict]
  exact evalCont c (f := fun y : f ⁻¹' Above c => ⟨f y,y.property⟩)
    ((hf.comp continuous_subtype_val).subtype_mk _) (fun y => v y) (hv.comp continuous_subtype_val)

end IndexGeometry.TOP08.OddFrame.Fields

namespace IndexGeometry.TOP08.OddFrame.Fields
open scoped Manifold ContDiff Topology unitInterval
open Set Filter IndexGeometry.GEO12 TOP05.BordismSpec JointTopology.Bundles
set_option maxHeartbeats 1000000
variable {P : Manifold} {N : ℕ} {Z : Type} [TopologicalSpace Z]
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
open JointTopology.Bundles.Stages MonoSpec
open private colEquiv from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MonomorphismObstruction

variable {j : ℕ} [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]

def columnHomeo (l : D ≃L[ℝ] Source j) (r : E ≃L[ℝ] Ambient ℝ N) :
    Ops D E ≃ₜ Injections N j := by
  let g := (l.arrowCongr r).trans (colEquiv N j).toContinuousLinearEquiv
  apply g.toHomeomorph.subtype
  intro A
  change Function.Injective A ↔ Function.Injective
    (Fintype.linearCombination ℝ (columns (l.arrowCongr r A))).toContinuousLinearMap
  rw [show (Fintype.linearCombination ℝ (columns (l.arrowCongr r A))).toContinuousLinearMap =
    l.arrowCongr r A from (colEquiv N j).left_inv _]
  constructor
  · intro i
    exact r.injective.comp (i.comp l.symm.injective)
  · intro i x y e
    apply l.injective
    apply i
    change r (A (l.symm (l x))) = r (A (l.symm (l y)))
    rw [l.symm_apply_apply,l.symm_apply_apply,e]

def chart (c : Frame P N D E) (l : D ≃L[ℝ] Source j) (r : E ≃L[ℝ] Ambient ℝ N) :
    LocalChart (Total.base : Total P N → I × P) (Injections N j) :=
  ⟨c.U,c.isOpen,(coordinates c).trans ((Homeomorph.refl _).prodCongr (columnHomeo l r)),fun _ => rfl⟩

def bundle (atlas : ∀ x : I × P, ∃ c : Frame P N D E, x ∈ c.U)
    (l : D ≃L[ℝ] Source j) (r : E ≃L[ℝ] Ambient ℝ N) :
    OrdinaryBundle (Injections N j) (I × P) (Total P N) where
  proj := Total.base
  continuous_proj := baseCont
  index := fun _ => PUnit.unit
  charts := fun _ => univ
  constant_index := fun _ _ _ _ _ => Subsingleton.elim _ _
  covers := fun x => by
    obtain ⟨c,h⟩ := atlas x
    exact ⟨chart c l r,mem_univ _,h⟩

end IndexGeometry.TOP08.OddFrame.Fields

namespace IndexGeometry.TOP08.OddFrame.Fields
open scoped Manifold ContDiff Topology unitInterval
open Set Filter IndexGeometry.GEO12 TOP05.BordismSpec JointTopology.Bundles
set_option maxHeartbeats 1000000
variable {P : Manifold} {N : ℕ} {Z : Type} [TopologicalSpace Z]
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem movingFrame (a : Patch P D) {K : Set D} (ho : IsOpen K) (hs : K ⊆ a.source)
    (T : I × K → E ≃ₗ[ℝ] V N)
    (ct : Continuous fun p : (I × K) × E => T p.1 p.2)
    (dt : Continuous fun p : (I × K) × V N => (T p.1).symm p.2) :
    ∃ c : Frame P N D E, (∀ q : I × K, (q.1,a q.2) ∈ c.U) ∧
      ∀ (q : I × K) (h : (q.1,a q.2) ∈ c.U),
        (∀ v, c.a ⟨(q.1,a q.2),h⟩ v = @id (Coord P) (mfderiv 𝓘(ℝ,D) P.model a q.2 v)) ∧
        c.b ⟨(q.1,a q.2),h⟩ = (T q).symm := by
  let U : Set (I × P) := Prod.snd ⁻¹' (a '' K)
  have op : IsOpen U := (a.toOpenPartialHomeomorph.isOpen_image_of_subset_source ho hs).preimage continuous_snd
  have hu (q : U) : q.val.2 ∈ a.target ∧ a.symm q.val.2 ∈ K := by
    obtain ⟨z,hz,e⟩ := q.property
    change a z = q.val.2 at e
    rw [← e,show a.symm (a z) = z from a.toPartialEquiv.left_inv (hs hz)]
    exact ⟨a.toPartialEquiv.map_source (hs hz),hz⟩
  let f : U → I × K := fun q => (q.val.1,⟨a.symm q.val.2,(hu q).2⟩)
  have cf : Continuous f := continuous_subtype_val.fst.prodMk
    ((a.symm.toOpenPartialHomeomorph.continuousOn.comp_continuous
       continuous_subtype_val.snd (fun q => (hu q).1)).subtype_mk _)
  let b := fun q => (T (f q)).symm
  let c := chartFrame a U op (fun q => (hu q).1) b
    (dt.comp ((cf.comp continuous_fst).prodMk continuous_snd))
    (ct.comp ((cf.comp continuous_fst).prodMk continuous_snd))
  refine ⟨c,fun q => ⟨q.2,q.2.property,rfl⟩,?_⟩
  intro q h
  have e : a.symm (a q.2) = q.2 := a.toPartialEquiv.left_inv (hs q.2.property)
  constructor
  · intro v
    change @id (Coord P) (mfderiv 𝓘(ℝ,D) P.model a (a.symm (a q.2)) v) = _
    rw [e]
  · have eq : f ⟨(q.1,a q.2),h⟩ = q := Prod.ext rfl (Subtype.ext e)
    exact congrArg (fun x => (T x).symm) eq

end IndexGeometry.TOP08.OddFrame.Fields

namespace IndexGeometry.TOP08.OddFrame.Fields
open scoped Manifold ContDiff Topology unitInterval
open Set Filter IndexGeometry.GEO12 TOP05.BordismSpec JointTopology.Bundles
set_option maxHeartbeats 1000000
variable {P : Manifold} {N : ℕ} {Z : Type} [TopologicalSpace Z]
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
open JointTopology.Homotopy.HObCo.Spec MonoSpec
variable [FiniteDimensional ℝ D] {k : ℕ}

def projection (P : Manifold) (N : ℕ) : C(Total P N,I × P) := ⟨Total.base,baseCont⟩

lemma fieldCont {J : I × P → Coord P →ₗ[ℝ] V N}
    (cj : Continuous fun p : I × TangentBundle P.model P => J (p.1,p.2.1) p.2.2)
    (t : Z → I) (ct : Continuous t) (u : Z → I) (cu : Continuous u)
    (x : Z → P) (cx : Continuous x)
    (i : ∀ z, Function.Injective (J (u z,x z))) :
    Continuous fun z => (⟨(t z,x z),J (u z,x z),i z⟩ : Total P N) := by
  apply Plot.cont
  refine ⟨ct.prodMk cx,?_⟩
  intro W _ g cg v cv
  exact cj.comp ((cu.comp cg).prodMk cv)

theorem fills_iff (atlas : ∀ x : I × P, ∃ c : Frame P N D E, x ∈ c.U)
    (e : ↥(P202.Cellular.Sphere (k+1)) ≃ₜ P)
    (f : C(Movie k,I × P)) (ef : ∀ q, (f q).2 = e q.2)
    (s : LiftOn f (projection P N) {q | Ends q})
    (A B : P → Coord P →ₗ[ℝ] V N)
    (s₀ : ∀ x, (s.map ⟨(0,x),Or.inl rfl⟩).op = A (e x))
    (s₁ : ∀ x, (s.map ⟨(1,x),Or.inr rfl⟩).op = B (e x)) :
    Fills s ↔ ∃ J : I × P → Coord P →ₗ[ℝ] V N,
      Continuous (fun p : I × TangentBundle P.model P => J (p.1,p.2.1) p.2.2) ∧
      (∀ q, Function.Injective (J q)) ∧ (∀ x, J (0,x) = A x) ∧ ∀ x, J (1,x) = B x := by
  let l := (Homeomorph.refl I).prodCongr e
  constructor
  · rintro ⟨g,hg,eq⟩
    let h := g ∘ l.symm
    have ch : Continuous h := g.continuous.comp l.symm.continuous
    have base (q : I × P) : (h q).base.2 = q.2 :=
      (congrArg Prod.snd (hg _)).trans ((ef _).trans (e.apply_symm_apply q.2))
    refine ⟨fun q => (h q).op,?_,fun q => (h q).inj,?_,?_⟩
    · let p := fun y : I × TangentBundle P.model P => (y.1,y.2.1)
      have cp : Continuous p := continuous_fst.prodMk ((FiberBundle.continuous_proj _ _).comp continuous_snd)
      apply evaluation atlas (ch.comp cp) (fun y => y.2.2)
      apply continuous_snd.congr
      intro y
      exact Bundle.TotalSpace.ext (base (p y)).symm (by rfl)
    · intro x
      exact (congrArg Total.op (eq ⟨(0,e.symm x),Or.inl rfl⟩)).trans
        ((s₀ _).trans (congrArg A (e.apply_symm_apply x)))
    · intro x
      exact (congrArg Total.op (eq ⟨(1,e.symm x),Or.inr rfl⟩)).trans
        ((s₁ _).trans (congrArg B (e.apply_symm_apply x)))
  · rintro ⟨J,cj,ij,j₀,j₁⟩
    let g : Movie k → Total P N := fun q => ⟨f q,J (l q),ij _⟩
    have cg : Continuous g := by
      apply Plot.cont
      refine ⟨f.continuous,?_⟩
      intro W _ a ca v cv
      have cc : Continuous fun w => (⟨e (a w).2,v w⟩ : TangentBundle P.model P) :=
        cv.congr fun w => Bundle.TotalSpace.ext (ef (a w)) (by rfl)
      exact cj.comp (ca.fst.prodMk cc)
    refine ⟨⟨g,cg⟩,fun _ => rfl,?_⟩
    rintro ⟨⟨t,x⟩,h⟩
    refine total_ext (s.over _).symm ?_
    change t = 0 ∨ t = 1 at h
    rcases h with rfl | rfl
    · exact (j₀ _).trans (s₀ x).symm
    · exact (j₁ _).trans (s₁ x).symm

end IndexGeometry.TOP08.OddFrame.Fields

namespace IndexGeometry.TOP08.OddFrame
open JointTopology.Homotopy HCG C1_5.Spec
open Set
open scoped unitInterval
open private square square_faces from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPrism
set_option maxHeartbeats 900000

variable {Z E B : Type} [TopologicalSpace Z] [TopologicalSpace E] [TopologicalSpace B]
    [FirstCountableTopology Z] [Generated E] [Generated B]

/-- Lift a contraction while prescribing two sections on the sides and
a path in the fiber over the contraction point. -/
theorem compareContractible (p : C(E,B)) (hp : IsHurewiczFibration.{0,0,0} p)
    (f : C(Z,B)) (u v : C(Z,E)) (hu : ∀ x, p (u x) = f x) (hv : ∀ x, p (v x) = f x)
    (z : Z) (h : C(Z × I,Z)) (h₀ : ∀ x, h (x,0) = z) (h₁ : ∀ x, h (x,1) = x)
    (w : C(I,E)) (w₀ : w 0 = u z) (w₁ : w 1 = v z) (pw : ∀ t, p (w t) = f z) :
    ∃ H : C(I × Z,E), (∀ x, H (0,x) = u x) ∧ (∀ x, H (1,x) = v x) ∧
      ∀ q, p (H q) = f q.2 := by
  classical
  let d (q : Z × I × I) := h (q.1,q.2.2)
  have cd : Continuous d := h.continuous.comp (continuous_fst.prodMk continuous_snd.snd)
  let k (q : Z × I × I) :=
    if q.2.1 = 0 then u (d q) else if q.2.1 = 1 then v (d q) else w q.2.1
  let A : Set (Z × I × I) := {q | q.2.2 = 0}
  let L : Set (Z × I × I) := {q | q.2.1 = 0}
  let R : Set (Z × I × I) := {q | q.2.1 = 1}
  have ka (q) (e : q ∈ A) : k q = w q.2.1 := by
    have e' : q.2.2 = 0 := e
    unfold k d
    rw [e',h₀]
    split
    · rename_i a; rw [a,w₀]
    split
    · rename_i a; rw [a,w₁]
    rfl
  have kl (q) (e : q ∈ L) : k q = u (d q) := ite_eq_left e
  have kr (q) (e : q ∈ R) : k q = v (d q) := by
    have e' : q.2.1 = 1 := e
    simp [k,e']
  have ck : ContinuousOn k (A ∪ (L ∪ R)) := by
    have cl : IsClosed L := isClosed_eq continuous_snd.fst continuous_const
    have cr : IsClosed R := isClosed_eq continuous_snd.fst continuous_const
    exact ((w.continuous.comp continuous_snd.fst).continuousOn.congr ka).union_of_isClosed
      (((u.continuous.comp cd).continuousOn.congr kl).union_of_isClosed
        ((v.continuous.comp cd).continuousOn.congr kr) cl cr)
      (isClosed_eq continuous_snd.snd continuous_const) (cl.union cr)
  have pk (q) (e : q ∈ A ∪ (L ∪ R)) : p (k q) = f (d q) := by
    rcases e with a | l | r
    · rw [ka q a,pw]; unfold d; rw [show q.2.2 = 0 from a,h₀]
    · rw [kl q l,hu]
    · rw [kr q r,hv]
  let a (q : Z × I) := (q.1,square (q.2,0))
  have ca : Continuous a := continuous_fst.prodMk
    (square.continuous.comp (continuous_snd.prodMk continuous_const))
  have ha (q) : a q ∈ A ∪ (L ∪ R) := (square_faces _).mpr rfl
  let g : C(Z × I,E) := ⟨k ∘ a,ck.comp_continuous ca ha⟩
  let b : C(kProd (Z × I) I,B) := ⟨fun q =>
    f (d ((forgetK q).1.1,square ((forgetK q).1.2,(forgetK q).2))),
    f.continuous.comp (cd.comp (HCGMaps.forgetContinuous.fst.fst.prodMk
      (square.continuous.comp (HCGMaps.forgetContinuous.fst.snd.prodMk HCGMaps.forgetContinuous.snd))))⟩
  obtain ⟨G,g₀,pg⟩ := hp (Z × I) b g (fun q => pk _ (ha q))
  let j (q : I × Z) := square.symm (q.1,1)
  have cj : Continuous j := square.symm.continuous.comp (continuous_fst.prodMk continuous_const)
  let H : C(I × Z,E) := ⟨fun q => G (forgetK.symm ((q.2,(j q).1),(j q).2)),
    G.continuous.comp ((HCGMaps.product (Z × I) I).comp
      ((continuous_snd.prodMk cj.fst).prodMk cj.snd))⟩
  have ej (q) : square (j q) = (q.1,(1:I)) := square.apply_symm_apply _
  have ends (q : I × Z) (e : q.1 = 0 ∨ q.1 = 1) : H q = k (q.2,q.1,1) := by
    have zero : (j q).2 = 0 := (square_faces _).mp (by rw [ej]; exact Or.inr e)
    change G (forgetK.symm ((q.2,(j q).1),(j q).2)) = _
    rw [zero]
    apply (g₀ _).trans
    change k (q.2,square ((j q).1,0)) = _
    rw [← zero,Prod.mk.eta,ej]
  refine ⟨H,?_,?_,?_⟩
  · intro x
    rw [ends _ (Or.inl rfl),kl _ rfl]; exact congrArg u (h₁ x)
  · intro x
    rw [ends _ (Or.inr rfl),kr _ rfl]; exact congrArg v (h₁ x)
  · intro q
    apply (pg (q.2,(j q).1) (j q).2).trans
    change f (d (q.2,square ((j q).1,(j q).2))) = _
    rw [Prod.mk.eta,ej]
    exact congrArg f (h₁ _)
end IndexGeometry.TOP08.OddFrame

namespace IndexGeometry.TOP08.OddFrame
open JointTopology.Bundles.Stages JointTopology.Homotopy JointTopology.Bundles MonoSpec P202.Cellular
open Set
open scoped unitInterval
open private connectedReduction from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MonomorphismObstruction
set_option maxHeartbeats 1200000

abbrev Round (k : ℕ) := ↥(P202.Cellular.Sphere (k+1))

theorem puncture {r : ℕ} {B E : Type} [TopologicalSpace B] [TopologicalSpace E]
    [FirstCountableTopology B] [ParacompactSpace B] [T2Space B]
    (V : OrdinaryBundle (Injections (2*(r+2)) (r+1)) B E)
    (z : Round (r+2)) (f : C(Round (r+2),B)) (u v : C(Round (r+2),E))
    (hu : ∀ x, V.proj (u x) = f x) (hv : ∀ x, V.proj (v x) = f x) :
    ∃ H : C(I × {x : Round (r+2) // x ≠ z},E),
      (∀ x, H (0,x) = u x.val) ∧ (∀ x, H (1,x) = v x.val) ∧
      ∀ q, V.proj (H q) = f q.2.val := by
  let Z := {x : Round (r+2) // x ≠ z}
  let D := EuclideanSpace ℝ (Fin (r+2))
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (r+2+1))) = r+2+1) := ⟨by simp⟩
  let a := stereographic' (r+2) z
  have ma (x : Z) : x.val ∈ a.source := by rw [stereographic'_source]; exact x.property
  have mb (y : D) : y ∈ a.target := by rw [stereographic'_target]; exact mem_univ _
  let b (y : D) : Z := ⟨a.symm y,by
    have h := a.map_target (mb y)
    rw [stereographic'_source] at h
    exact h⟩
  have ca : Continuous fun x : Z => a x.val :=
    a.continuousOn.comp_continuous continuous_subtype_val ma
  have cb : Continuous b := (a.symm.continuousOn.comp_continuous continuous_id mb).subtype_mk _
  let h : C(Z × I,Z) := ⟨fun q => b (q.2.val • a q.1.val),
    cb.comp (continuous_snd.subtype_val.smul (ca.comp continuous_fst))⟩
  have h₀ (x : Z) : h (x,0) = b 0 := by change b ((0:ℝ) • _) = _; rw [zero_smul]
  have h₁ (x : Z) : h (x,1) = x := by
    change b ((1:ℝ) • _) = x
    rw [one_smul]
    exact Subtype.ext (a.left_inv (ma x))
  let p : C(E,B) := ⟨V.proj,V.continuous_proj⟩
  obtain ⟨ge,hp,red⟩ := Mono.injectionBundle _ _ V
  let y := (b 0).val
  obtain ⟨R⟩ := red (f y)
  have pc := (FirstGroup.stiefel (2*(r+2)) (r+1) (r+1) (by omega)).1.2.1 (by omega)
  have path := connectedReduction R
  let i : C(Z,Round (r+2)) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨w⟩ := @PathConnectedSpace.joined _ _ path (⟨u y,hu y⟩ : HTransport.Spec.Fiber p (f y)) ⟨v y,hv y⟩
  exact compareContractible p hp (f.comp i) (u.comp i) (v.comp i) (fun x => hu _) (fun x => hv _)
    (b 0) h h₀ h₁ ⟨fun t => (w.toFun t).val,(HCGMaps.forgetContinuous.comp w.continuous).subtype_val⟩
    (congrArg Subtype.val w.source) (congrArg Subtype.val w.target) (fun t => (w.toFun t).property)
end IndexGeometry.TOP08.OddFrame

namespace IndexGeometry.TOP08.OddFrame.Assembly
open scoped Manifold ContDiff Topology unitInterval
open Set Filter IndexGeometry.GEO12 TOP05.BordismSpec MiddleSpec OddSpec IndexGeometry.TOP08.OddFrame.Insert
open JointTopology.Bundles.Stages (Ambient)
open JointTopology.Homotopy.HObCo.Spec (LiftOn Extends)
open MonoSpec (Movie Ends Fills Source columns)
open OddMovieSpec (quarter late τ)
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {r k : ℕ}

/-- The reference section in the coordinates of an actual frame. -/
def reference (S : Sphere k) (hk : 3 ≤ k) (x : S.P) : Coord S.P →ₗ[ℝ] V (2*k) :=
  (MiddleImmersion.thickening S hk x).comp (LinearMap.inl ℝ (Tangent S.P x) (V k))

lemma ref_apply (S : Sphere k) (hk : 3 ≤ k) (x : S.P) (v : Coord S.P) :
    reference S hk x v = radial S hk x v 0 :=
  MiddleImmersion.thickening_apply S hk x v 0

lemma ref_inj (S : Sphere k) (hk : 3 ≤ k) (x : S.P) : Function.Injective (reference S hk x) := by
  intro v w he
  exact congrArg Prod.fst ((MiddleImmersion.thickening_bijective S hk x).1 he)

lemma ref_cont (S : Sphere k) (hk : 3 ≤ k) :
    Continuous fun p : I × TangentBundle S.P.model S.P => reference S hk p.2.1 p.2.2 :=
  ((MiddleImmersion.continuous_radial S hk).comp (continuous_snd.prodMk continuous_const)).congr
    fun p => (ref_apply S hk p.2.1 p.2.2).symm

abbrev Charts (S : Sphere (r+2)) :=
  ∀ q : I × S.P, ∃ c : Fields.Frame S.P (2*(r+2)) (Sheet (r+1)) (Target (r+1)), q ∈ c.U

lemma charts (S : Sphere (r+2)) : Charts S := by
  intro q
  have int : S.P.model.IsInteriorPoint q.2 := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    change q.2 ∉ S.P.model.boundary S.P
    rw [S.closed.2]; simp
  let l : Sheet (r+1) ≃L[ℝ] Coord S.P := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Coord,Sheet,V,Module.finrank_prod,S.dim]; omega)
  let b : V (2*(r+2)) ≃L[ℝ] Target (r+1) := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Target,Sheet,V,Module.finrank_prod]; omega)
  obtain ⟨a,h,e⟩ := atPoint q.2 int l
  refine ⟨Fields.chartFrame a (Prod.snd ⁻¹' a.target) (a.open_target.preimage continuous_snd)
    (fun z => z.property) (fun _ => b.toLinearEquiv) (b.continuous.comp continuous_snd)
    (b.symm.continuous.comp continuous_snd),?_⟩
  change q.2 ∈ a.target
  rw [← e]
  exact a.toPartialEquiv.map_source h

def ground {P : Manifold} (e : Round k ≃ₜ P) : C(Movie k,I × P) :=
  ⟨fun y => (y.1,e y.2),continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩

lemma filling {S : Sphere (r+2)} (hk : 3 ≤ r+2) (e : Round (r+2) ≃ₜ S.P)
    (s : LiftOn (OddMovieSpec.base (ground e)) (Fields.projection S.P (2*(r+2))) {q | Ends q})
    (B : S.P → Coord S.P →ₗ[ℝ] V (2*(r+2)))
    (h₀ : ∀ x, (s.map ⟨(0,x),Or.inl rfl⟩).op = reference S hk (e x))
    (h₁ : ∀ x, (s.map ⟨(1,x),Or.inr rfl⟩).op = B (e x)) :
    Fills s ↔ Compared S hk B := by
  rw [Fields.fills_iff (charts S) e _ (fun _ => rfl) s _ B h₀ h₁]
  constructor
  · rintro ⟨J,c,i,a,b⟩
    refine ⟨J,c,i,?_,b⟩
    intro x v
    rw [a,ref_apply]
  · rintro ⟨J,c,i,a,b⟩
    exact ⟨J,c,i,fun x => LinearMap.ext fun v => (a x v).trans (ref_apply S hk x v).symm,b⟩

lemma time_eq (t : I) (h : 1/2 < t.val) : (τ t).val = 2*t.val-1 := by
  have b : 2*t.val-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith [t.property.2]⟩
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one b)

lemma away {z : Round k} {y : Movie k}
    (ht : 1/2 < y.1.val) (hy : y ∈ ({(quarter,z),(late,z)} : Set (Movie k))ᶜ) :
    (τ y.1,y.2) ≠ (OddMovieSpec.half,z) := by
  intro h
  apply hy
  right
  have hx := congrArg Prod.snd h
  refine Prod.ext (Subtype.ext ?_) hx
  have eq : (τ y.1).val = 1/2 := congrArg (fun p : Movie k => p.1.val) h
  rw [time_eq _ ht] at eq
  change y.1.val = 3/4
  linarith

/-- Fill the common first half except at the old puncture, then compare
the fixed differential with the moving one on the second half. -/
theorem comparisons (S : Sphere (r+2)) (hk : 3 ≤ r+2)
    (e : Round (r+2) ≃ₜ S.P) (z : Round (r+2))
    (D : I × S.P → Coord S.P →ₗ[ℝ] V (2*(r+2)))
    (cD : Continuous (fun p : I × TangentBundle S.P.model S.P => D (p.1,p.2.1) p.2.2))
    (reg : ∀ y : Movie (r+2), y ≠ (OddMovieSpec.half,z) → Function.Injective (D (y.1,e y.2)))
    (l : Sheet (r+1) ≃L[ℝ] Source (r+1))
    (m : Target (r+1) ≃L[ℝ] Ambient ℝ (2*(r+2))) :
    let p := Fields.projection S.P (2*(r+2))
    let g := OddMovieSpec.base (ground e)
    let i : Movie (r+2) := (late,z)
    let P : Set (Movie (r+2)) := {(quarter,z),i}
    P.Finite ∧ Disjoint P {y | Ends y} ∧
    ∃ (s t : LiftOn g p {y | Ends y}) (u v : LiftOn g p Pᶜ),
      Extends s u ∧ Extends t v ∧
      (Fills s ↔ Compared S hk (fun x => D (0,x))) ∧
      (Fills t ↔ Compared S hk (fun x => D (1,x))) ∧
      (∃ U ∈ 𝓝 i, ∃ w : LiftOn g p U, Extends w u) ∧
      (∀ x : P, x.val ≠ i → ∀ᶠ y in 𝓝 x.val, ∀ hy : y ∈ Pᶜ,
        u.map ⟨y,hy⟩ = v.map ⟨y,hy⟩) ∧
      (∀ᶠ y in 𝓝 i, ∀ hy : y ∈ Pᶜ, (v.map ⟨y,hy⟩).op = D (τ y.1,e y.2)) := by
  classical
  intro p g i P
  let := S.closed.1
  let B := Fields.bundle (charts S) l m
  let E := Fields.Total S.P (2*(r+2))
  let f := ground e
  have start (x : Round (r+2)) : Function.Injective (D (0,e x)) :=
    reg (0,x) (fun h => by
      have h' : (0:ℝ) = 1/2 := congrArg (fun y : Movie (r+2) => y.1.val) h
      norm_num at h')
  let f₀ : C(Round (r+2),I × S.P) := ⟨fun x => (0,e x),continuous_const.prodMk e.continuous⟩
  let a : C(Round (r+2),E) := ⟨fun x => ⟨(0,e x),reference S hk (e x),ref_inj S hk _⟩,
    Fields.fieldCont (J := fun q => reference S hk q.2) (ref_cont S hk) (fun _ => 0)
      continuous_const (fun _ => 0) continuous_const e e.continuous (fun _ => ref_inj S hk _)⟩
  let b : C(Round (r+2),E) := ⟨fun x => ⟨(0,e x),D (0,e x),start x⟩,
    Fields.fieldCont (J := D) cD (fun _ => 0) continuous_const (fun _ => 0) continuous_const
      e e.continuous start⟩
  obtain ⟨H,h₀,h₁,hov⟩ := puncture B z f₀ a b (fun _ => rfl) (fun _ => rfl)
  obtain ⟨G,cG,pg,g₀,g₁⟩ := puncturedComparison z p f₀ a b (fun _ => rfl) (fun _ => rfl)
    H h₀ h₁ hov
  have cG' : ContinuousOn G {(OddMovieSpec.half,z)}ᶜ := by
    apply cG.mono
    rintro ⟨t,x⟩ hy ⟨ht,hx⟩
    exact hy (Prod.ext (Subtype.ext ht) hx)
  let H₀ : Movie (r+2) → E := fun y => ⟨f y,D (0,e y.2),start y.2⟩
  have c₀ : Continuous H₀ := Fields.fieldCont (J := D) cD Prod.fst continuous_fst
    (fun _ => 0) continuous_const _ (e.continuous.comp continuous_snd) (fun y => start y.2)
  let H₁ : Movie (r+2) → E := fun y =>
    if h : y ≠ (OddMovieSpec.half,z) then ⟨f y,D (f y),reg y h⟩ else H₀ y
  have c₁ : ContinuousOn H₁ {(OddMovieSpec.half,z)}ᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    let Z := (↥({(OddMovieSpec.half,z)}ᶜ : Set (Movie (r+2))))
    have cs := Fields.fieldCont (J := D) cD (fun y : Z => y.val.1) continuous_subtype_val.fst
      _ continuous_subtype_val.fst _ (e.continuous.comp continuous_subtype_val.snd)
      (fun y => reg y.val y.property)
    exact cs.congr fun y => (dite_eq_left (show y.val ≠ (OddMovieSpec.half,z) from y.property) :
      H₁ y.val = _).symm
  have p₁ (y) : p (H₁ y) = f y := by unfold H₁; split <;> rfl
  have j₁ (x) : H₁ (0,x) = G (1,x) := by
    rw [g₁]; unfold H₁; split <;> rfl
  obtain ⟨fin,dis,s,t,u,v,su,tv,s₀,t₀,s₁,t₁,w,same,last⟩ :=
    OddMovieGluing.paired r p f z G H₀ H₁ cG' pg c₀ c₁ (fun _ => rfl) p₁
      (fun x => (g₁ x).symm) j₁
  refine ⟨fin,dis,s,t,u,v,su,tv,filling hk e s _ ?_ ?_,filling hk e t _ ?_ ?_,w,same,?_⟩
  · intro x
    exact congrArg Fields.Total.op ((s₀ x).trans (g₀ x))
  · intro x
    exact congrArg Fields.Total.op (s₁ x)
  · intro x
    exact congrArg Fields.Total.op ((t₀ x).trans (g₀ x))
  · intro x
    have ne : ((1:I),x) ≠ (OddMovieSpec.half,z) := by
      intro eq
      have eq' : (1:ℝ) = 1/2 := congrArg (fun y : Movie (r+2) => y.1.val) eq
      norm_num at eq'
    rw [t₁]
    unfold H₁
    rw [dite_eq_left ne] <;> rfl
  · have lt : ∀ᶠ y in 𝓝 i, 1/2 < y.1.val :=
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).mem_nhds
        (by change (1:ℝ)/2 < 3/4; norm_num)
    filter_upwards [last,lt] with y he ht hy
    rw [he hy]
    unfold H₁
    rw [dite_eq_left (away ht hy)] <;> rfl


/-- Read an element of the monomorphism bundle in a specified frame. -/
lemma chart_columns {P : Manifold} {j N : ℕ}
    (c : Fields.Frame P N (Sheet j) (Target j))
    (l : Sheet j ≃L[ℝ] Source j) (m : Target j ≃L[ℝ] Ambient ℝ N)
    (w : Fields.Total P N) (hw : w.base ∈ c.U)
    (q : c.U) (h : w.base = q.val) (L : Sheet j →L[ℝ] Target j)
    (eq : ∀ v, c.b q (w.op (c.a q v)) = L v) :
    ((Fields.chart c l m).trivialization ⟨w,hw⟩).2.val = columns (l.arrowCongr m L) := by
  have rr : (Fields.read c ⟨w,hw⟩).val = L := by
    apply ContinuousLinearMap.ext
    intro v
    have e : Fields.loc c ⟨w,hw⟩ = q := Subtype.ext h
    change c.b (Fields.loc c ⟨w,hw⟩) (w.op (c.a (Fields.loc c ⟨w,hw⟩) v)) = L v
    rw [e]
    exact eq v
  exact congrArg (fun A => columns (l.arrowCongr m A)) rr

/-- The only new puncture in the second half reads as the explicit
spatial jet. The first puncture has identical links on both sides. -/
theorem parity : DefectParity := by
  intro r hk ho S D cD a ha drop θ cut T ct dt jetEq
  let := S.closed.1
  have hz : (0 : Sheet (r+1)) ∈ core (r+1) := by norm_num [core,OddSpec.sq]
  have op : IsOpen (core (r+1)) := isOpen_lt (by unfold OddSpec.sq; fun_prop) continuous_const
  obtain ⟨e,A,d,hd,dz,cd,id',coord⟩ := OddCylinderChart.centered hk S a (ha hz)
  let z := e.symm (a 0)
  let i : Movie (r+2) := (late,z)
  let P : Set (Movie (r+2)) := {(quarter,z),i}
  let l : Sheet (r+1) ≃L[ℝ] Source (r+1) := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Sheet,V,Source,Module.finrank_prod]; omega)
  let m : Target (r+1) ≃L[ℝ] Ambient ℝ (2*(r+2)) := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Target,Sheet,V,Ambient,Module.finrank_prod]; omega)
  have reg (y : Movie (r+2)) (hy : y ≠ (OddMovieSpec.half,z)) : Function.Injective (D (y.1,e y.2)) := by
    by_contra bad
    obtain ⟨ht,hx⟩ := (drop _ _).mp bad
    exact hy (Prod.ext (Subtype.ext ht) (e.injective (hx.trans (e.apply_symm_apply _).symm)))
  obtain ⟨fin,dis,s,t,u,v,su,tv,fs,ft,⟨U,hu,w,wu⟩,same,last⟩ :=
    comparisons S hk e z D cD reg l m
  obtain ⟨c,mem,form⟩ := Fields.movingFrame a op ha T ct dt
  let B := Fields.bundle (charts S) l m
  let g := OddMovieSpec.base (ground e)
  have ez : e z = a 0 := e.apply_symm_apply _
  have hc : g i ∈ c.U := by
    change (τ late,e z) ∈ c.U
    rw [ez]
    exact mem (τ late,⟨0,hz⟩)
  let mark : P := ⟨i,Or.inr rfl⟩
  refine ft.symm.trans (Iff.trans ?_ (not_congr fs))
  refine kinkMovie hk ho cut (show (2:ℝ) < 3 by norm_num) B g P fin dis s t u v su tv
    mark w hu wu (fun x ne => same x (fun he => ne (Subtype.ext he)))
    (Fields.chart c l m) hc d hd dz cd id' A l m ?_
  have ht : ∀ᶠ y in 𝓝 i, 1/2 < y.1.val :=
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).mem_nhds
      (by change (1:ℝ)/2 < 3/4; norm_num)
  have near : ∀ᶠ y in 𝓝 i, e y.2 ∈ a '' core (r+1) :=
    (e.continuous.comp continuous_snd).continuousAt.eventually
      ((a.toOpenPartialHomeomorph.isOpen_image_of_subset_source op ha).eventually_mem
        ⟨0,hz,ez.symm⟩)
  filter_upwards [ht,near,coord,last] with y ty xy cy vy hy hp
  obtain ⟨x,hx,ex⟩ := xy
  let q : I × core (r+1) := (τ y.1,⟨x,hx⟩)
  have eq : (τ y.1,e y.2) = (q.1,a q.2) := Prod.ext rfl ex.symm
  have pos : OddSpec.center (r+1) + A (d y) = (q.1.val,q.2.val) := by
    apply cy.1.trans
    exact Prod.ext (time_eq y.1 ty).symm (by
      change a.symm (e y.2) = x
      rw [← ex]
      exact a.toPartialEquiv.left_inv (ha hx))
  have be : (v.map ⟨y,hy⟩).base = (q.1,a q.2) := (v.over ⟨y,hy⟩).trans eq
  have de : (v.map ⟨y,hy⟩).op = D (q.1,a q.2) := (vy hy).trans (congrArg D eq)
  refine chart_columns c l m (v.map ⟨y,hy⟩) hp ⟨(q.1,a q.2),mem q⟩ be _ ?_
  intro b
  obtain ⟨fa,fb⟩ := form q (mem q)
  rw [fb,fa,de,pos]
  exact jetEq q b

end IndexGeometry.TOP08.OddFrame.Assembly

namespace IndexGeometry.TOP08.OddFrame

theorem toggle : OddSpec.toggle := toggleOfSwitch (switchOfParity Assembly.parity)

theorem framedRepresent : OddSpec.framedRepresent := framedOfToggle toggle

end IndexGeometry.TOP08.OddFrame
