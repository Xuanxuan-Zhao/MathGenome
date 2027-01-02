import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.OrbitKernelTransport
import Batteries.Tactic.OpenPrivate
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ExcisionKernel

noncomputable section
namespace IndexGeometry.GEO12.Equivariant
open ExpandedFA.Fredholm MeasureTheory Psi.Summand
open scoped _root_.Manifold ContDiff
open Set Excision Excision.KernelTransfer D01_02
set_option maxHeartbeats 1200000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {M : Manifold} [MulAction G M] {I : ModelWithCorners ℝ L H}
    {D T : Psi.Summand M} {d : PositiveDensity M} {ν : Sobolev.DensityMeasure d}
    {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
variable [ContMDiffSMul I M.model ∞ G M]
namespace Conjugation

def identityBase (M : Manifold) : Inclusion M M :=
  ⟨id, contMDiff_id, .id, fun x => by rw [mfderiv_id]; exact Function.bijective_id⟩

lemma push_identity (x : M) (ξ : Cotangent M x) : push (identityBase M) x ξ = ξ := by
  let e := LinearEquiv.ofBijective (mfderiv M.model M.model (identityBase M).f x).toLinearMap
    ((identityBase M).regular x)
  have h (v : Tangent M x) : e v = v := by
    change mfderiv M.model M.model id x v = _
    rw [mfderiv_id]
    rfl
  ext v
  change ξ (e.symm v) = ξ v
  exact congrArg ξ ((h (e.symm v)).symm.trans (e.apply_symm_apply v))

lemma move_project (D : Psi.Summand M) {x y : M} (h : x = y) (s : ∀ z, D.B.fiber z) :
    moveFiber D h (D.project x (s x)) = D.project y (s y) := by
  subst y
  rfl

lemma source_apply (g : G) (x : M) (s : ∀ z, D.B.fiber z) :
    source a g x (s x) = (a.act g⁻¹ (g⁻¹ • x) (D.project _ (s _))).val := by
  simp only [source,inverseAct,LinearMap.comp_apply,move_project]
  rfl

lemma source_regular (g : G) :
    MatrixOn (identityBase M) (backMap I g) D.B D.B (source a g) := by
  intro c b v k x hx
  have h : g⁻¹⁻¹ • g⁻¹ • x ∈ D.B.patch c := by simpa using (show x ∈ D.B.patch c from hx.2.1)
  have r := a.regular b c v g⁻¹ (g⁻¹ • x) hx.2.2 h
  have t := (contMDiffAt_pi_module_iff.mp r k).comp x
    (f := fun z : M => (g⁻¹,g⁻¹ • z))
    (contMDiffAt_const.prodMk ((backMap I g).smooth x))
  apply t.contMDiffWithinAt.congr
  · intro z _
    exact congrArg (fun w => D.B.coord b (g⁻¹ • z) w k)
      (source_apply g z (fun y => (D.B.coord c y).symm v))
  · exact congrArg (fun w => D.B.coord b (g⁻¹ • x) w k)
      (source_apply g x (fun y => (D.B.coord c y).symm v))

lemma target_regular (g : G) :
    MatrixOn (backMap I g) (identityBase M) T.B T.B (target b g) := by
  intro c e v k x hx
  exact ((contMDiffAt_pi_module_iff.mp (b.regular e c v g x hx.2.2 hx.2.1) k).comp x
    (f := fun z : M => (g,z)) (contMDiffAt_const.prodMk contMDiffAt_id)).contMDiffWithinAt

lemma fixed (s : D.sections) (x : M) : (D.project x (s.val.val x)).val = s.val.val x := by
  change D.p x _ = _
  rw [← D.point]
  exact congrArg (fun t : D.B.sections => t.val x) (sub_eq_zero.mp s.property)

lemma project_fixed {x : M} (v : D.fiber x) : D.project x v.val = v :=
  Subtype.ext (sub_eq_zero.mp v.property)

lemma send_apply (X : InvariantSpace ν a) (g : G) (s : D.B.sections) (x : M) :
    (send (S := D) (V := D) (X.rep g) s).val x =
      (a.act g x (D.project _ (s.val _))).val := by
  change (X.rep g (D.proj s)).val.val x = _
  rw [X.translates]
  have e : D.project (g⁻¹ • x) ((D.proj s).val.val (g⁻¹ • x)) = D.project _ (s.val _) :=
    Subtype.ext ((fixed (D.proj s) _).trans (D.point s _))
  rw [e]

lemma inverse_smooth (g : G) : InverseSmooth (backMap (M := M) I g) := by
  intro f hf x
  let e : M ≃ₘ^∞⟮M.model,M.model⟯ M := Diffeomorph.smul I M.model ∞ g⁻¹
  have eq : f = e.symm := funext fun y => by
    obtain ⟨z,rfl⟩ := e.surjective y
    exact (hf z).trans (e.symm_apply_apply z).symm
  rw [eq]
  exact e.symm.contMDiff _

lemma conjugate (cb : ChangeBase) (hm : Closed M)
    (X : InvariantSpace ν a) (Y : InvariantSpace ν b)
    (P : D.Op T) (σ : D.Symb T) (hp : Principal 0 P σ) (g : G) :
    Principal 0 ((Y.rep g).comp (P.comp (X.rep g⁻¹))) (symbolOrbit a b σ g) := by
  by_cases hu : Nonempty M
  case neg =>
    have eq : (Y.rep g).comp (P.comp (X.rep g⁻¹)) = P := by
      apply LinearMap.ext
      intro s
      apply Subtype.ext
      apply Subtype.ext
      exact funext fun x => (hu ⟨x⟩).elim
    have es : symbolOrbit a b σ g = σ := funext fun x => (hu ⟨x⟩).elim
    rw [eq, es]
    exact hp
  let := hm.1
  unfold Principal
  rw [extend_comp (S := D) (T := T) (V := D) (W := T)]
  refine cb hm hm (backMap I g) (identityBase M) (inverse_smooth g) ?_
    _ _ hp _ _ (source_regular (a := a) g) (target_regular (b := b) g)
    ⟨univ,isCompact_univ,fun x hx => (hx (mem_univ x)).elim⟩ _ _ ?_ ?_ ?_ ?_ _ ?_ ?_
  · intro f hf x
    have eq : f = id := funext hf
    rw [eq]
    exact contMDiffAt_id
  · intro s x
    exact (send_apply X g⁻¹ s _).trans (source_apply g x s.val).symm
  · intro s y hy
    exact (hy ⟨g • y, inv_smul_smul g y⟩).elim
  · intro s x
    exact send_apply Y g s x
  · intro s y hy
    exact (hy ⟨y,rfl⟩).elim
  · intro x ξ _ v
    rw [push_identity]
    let u := inverseAct a g x (D.project x v)
    let w : D.fiber (g⁻¹ • x) →ₗ[ℂ] T.fiber (g⁻¹ • x) := σ _ (push (backMap I g) x ξ)
    change (b.act g x (w u)).val = (b.act g x (T.project _ (w (D.project _ u.val)).val)).val
    rw [project_fixed,project_fixed]
  · intro y hy
    exact (hy ⟨y,rfl⟩).elim

end Conjugation
namespace OrbitGeometry
open private smoothMul from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolRules
open JointExpansions.AN19 LocalCalculus Conjugation
open TopologicalSpace (Opens)
open scoped Topology
variable [IsTopologicalGroup G] [LieGroup I ∞ G]
    (C : Psi.Presentation D.B T.B) (i k : C.atlas.Index)

variable (hm : Closed M) {g : G} {x : (E M.dim)}
include hm in
lemma backSmooth (hx : x ∈ patch C.atlas i) :
    ContMDiffAt (I.prod 𝓘(ℝ,(E M.dim))) M.model ∞
      (fun p : G × (E M.dim) => p.1⁻¹ • backPoint C i p.2) (g,x) :=
  (contMDiff_smul (G := G) (I := I) (I' := M.model)).contMDiffAt.comp (g,x)
    (f := fun p : G × E M.dim => (p.1⁻¹,backPoint C i p.2))
    (((contMDiff_inv I ∞).contMDiffAt.comp _ contMDiffAt_fst).prodMk
      ((smoothBack C hm i hx).comp (g,x) (f := Prod.snd) contMDiffAt_snd))

include hm I in
lemma valid (hx : x ∈ domain C i k g) :
    ∀ᶠ p : G × (E M.dim) in 𝓝 (g,x), p.2 ∈ domain C i k p.1 :=
  (continuousAt_snd.eventually ((patch C.atlas i).isOpen.mem_nhds hx.1)).and
    ((backSmooth (I := I) C i hm (g := g) hx.1).continuousAt.eventually
      ((region_open C k).mem_nhds hx.2))

include hm in
lemma smooth (hx : x ∈ domain C i k g) :
    ContMDiffAt (I.prod 𝓘(ℝ,(E M.dim))) 𝓘(ℝ,(E M.dim)) ∞
      (fun p : G × (E M.dim) => shiftBack C i k p.1 p.2) (g,x) := by
  have h : ContMDiffAt M.model 𝓘(ℝ,(E M.dim)) ∞ (coordAt C k) (g⁻¹ • backPoint C i x) :=
    (view C hm k).forward hx.2
  exact h.comp (g,x) (f := fun p : G × E M.dim => p.1⁻¹ • backPoint C i p.2)
    (backSmooth (I := I) C i hm hx.1)

lemma back_change (hx : x ∈ domain C i k g) :
    backPoint C k (shiftBack C i k g x) = g⁻¹ • backPoint C i x :=
  back_chart C k hx.2

lemma maps (hx : x ∈ domain C i k g) :
    shiftBack C i k g x ∈ domain C k i g⁻¹ := by
  refine ⟨coord_mem hx.2,?_⟩
  change g⁻¹⁻¹ • backPoint C k (shiftBack C i k g x) ∈ region C i
  rw [back_change C i k hx,inv_inv,smul_inv_smul]
  exact back_mem C i hx.1

lemma inverse (hx : x ∈ domain C i k g) :
    shiftBack C k i g⁻¹ (shiftBack C i k g x) = x := by
  change coordAt C i (g⁻¹⁻¹ • backPoint C k (shiftBack C i k g x)) = x
  rw [back_change C i k hx,inv_inv,smul_inv_smul]
  exact chart_back C i hx.1

def chartOpen (I : ModelWithCorners ℝ L H) [LieGroup I ∞ G] [ContMDiffSMul I M.model ∞ G M]
    (hm : Closed M) (g : G) : Opens (E M.dim) :=
  ⟨domain C i k g,isOpen_iff_mem_nhds.mpr fun x hx =>
    (continuousAt_const (y := g) |>.prodMk_nhds continuousAt_id).eventually
      (valid (I := I) C i k hm hx)⟩

include I hm in
lemma slice (g : G) : ContDiffOn ℝ ∞ (shiftBack C i k g) (domain C i k g) := by
  intro t ht
  exact ((smooth (I := I) C i k hm ht).comp t
    (f := fun z => (g,z)) (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt.contDiffWithinAt

def chart (I : ModelWithCorners ℝ L H) [LieGroup I ∞ G] [ContMDiffSMul I M.model ∞ G M]
    (hm : Closed M) (g : G) :
    P102.U4.SmoothChart (chartOpen C i k I hm g) (chartOpen C k i I hm g⁻¹) where
  toFun := shiftBack C k i g⁻¹
  invFun := shiftBack C i k g
  mapsTo := by
    intro y hy
    change _ ∈ domain C i k g
    simpa only [inv_inv] using maps C k i (g := g⁻¹) hy
  inv_mapsTo := fun _ hx => maps C i k hx
  left_inv := fun y hy => by simpa only [inv_inv] using inverse C k i (g := g⁻¹) hy
  right_inv := fun _ hx => inverse C i k hx
  smooth := slice (I := I) C k i hm g⁻¹
  inv_smooth := slice (I := I) C i k hm g

include hm in
lemma jacobian (hx : x ∈ domain C i k g) :
    ContMDiffAt (I.prod 𝓘(ℝ,(E M.dim))) 𝓘(ℝ,ℝ) ∞
      (fun p : G × (E M.dim) => absJacobian (shiftBack C i k p.1) p.2) (g,x) := by
  have h := ContMDiffAt.mfderiv (fun (z : G × (E M.dim)) t => shiftBack C i k z.1 t) Prod.snd
    ((smooth (I := I) C i k hm hx).comp ((g,x),x)
      (f := fun p : (G × E M.dim) × E M.dim => (p.1.1,p.2))
      ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd))
    (contMDiffAt_snd (n := ∞)) (by simp)
  have h' : ContMDiffAt (I.prod 𝓘(ℝ,(E M.dim))) 𝓘(ℝ,(E M.dim) →L[ℝ] (E M.dim)) ∞
      (fun p : G × (E M.dim) => fderiv ℝ (shiftBack C i k p.1) p.2) (g,x) := by
    rw [← inTangentCoordinates_model_space (I := 𝓘(ℝ,(E M.dim))) (I' := 𝓘(ℝ,(E M.dim))) Prod.snd
      (fun z : G × (E M.dim) => shiftBack C i k z.1 z.2) (fun z : G × (E M.dim) => fderiv ℝ (shiftBack C i k z.1) z.2) (g,x)]
    simp only [mfderiv_eq_fderiv] at h
    exact h
  have hd : ContDiff ℝ ∞ (fun A : (E M.dim) →L[ℝ] (E M.dim) => A.det) :=
    contDiffOn_univ.mp (Coordinate.det_smooth contDiffOn_id)
  have hn : (fderiv ℝ (shiftBack C i k g) x).det ≠ 0 :=
    (chart C i k I hm g).inv_det_ne_zero hx
  exact (hd.contDiffAt.abs hn).contMDiffAt.comp (g,x)
    (f := fun p : G × E M.dim => fderiv ℝ (shiftBack C i k p.1) p.2) h'

include hm in
lemma outputSmooth (r u : Fin T.B.rank) (hx : x ∈ domain C i k g) :
    ContMDiffAt (I.prod 𝓘(ℝ,(E M.dim))) 𝓘(ℝ,ℂ) ∞
      (fun p : G × (E M.dim) => outCoeff (b := b) C i k r u p.1 p.2) (g,x) := by
  have h := b.regular (C.center i) (C.center k) (Pi.single u 1) g (backPoint C i x)
    (C.domain i _ (back_mem C i hx.1)).2 (C.domain k _ hx.2).2
  exact (contMDiffAt_pi_module_iff.mp h r).comp (g,x)
    (f := fun p : G × E M.dim => (p.1,backPoint C i p.2))
    (contMDiffAt_fst.prodMk ((smoothBack C hm i hx.1).comp (g,x) (f := Prod.snd) contMDiffAt_snd))

include hm in
lemma inputSmooth (v s : Fin D.B.rank) (hx : x ∈ domain C i k g) :
    ContMDiffAt (I.prod 𝓘(ℝ,(E M.dim))) 𝓘(ℝ,ℂ) ∞
      (fun p : G × (E M.dim) => inCoeff (a := a) C i k v s p.1 p.2) (g,x) := by
  have h := a.regular (C.center k) (C.center i) (Pi.single s 1) g⁻¹ (g⁻¹ • backPoint C i x)
    (C.domain k _ hx.2).1.2 (by rw [inv_inv,smul_inv_smul]; exact (C.domain i _ (back_mem C i hx.1)).1.2)
  have t := (contMDiffAt_pi_module_iff.mp h v).comp (g,x)
    (f := fun p => (p.1⁻¹,p.1⁻¹ • backPoint C i p.2))
    (((contMDiff_inv I ∞).contMDiffAt.comp _ contMDiffAt_fst).prodMk (backSmooth C i hm hx.1))
  apply t.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun p =>
    congrArg (fun w => D.B.coord (C.center k) _ w v)
      (source_apply p.1 (backPoint C i p.2) (fun y => (D.B.coord (C.center i) y).symm (Pi.single s 1)))


variable (j l : C.atlas.Index)
local notation "Eu" => JointExpansions.AN19.E

def shiftedPair (g : G) (z : Eu M.dim × Eu M.dim) :=
  (shiftBack C i k g z.1,shiftBack C j l g z.2)

lemma mapsOff {z : Eu M.dim × Eu M.dim} (hz : z ∈ LocalAverage.off C.atlas i j)
    (hx : z.1 ∈ domain C i k g) (hy : z.2 ∈ domain C j l g) :
    shiftedPair C i k j l g z ∈ LocalAverage.off C.atlas k l := by
  refine ⟨⟨(maps C i k hx).1,(maps C j l hy).1⟩,fun h => hz.2 ?_⟩
  have he : backPoint C k (shiftBack C i k g z.1) = backPoint C l (shiftBack C j l g z.2) :=
    congrArg C.base.symm h
  rw [back_change C i k hx,back_change C j l hy] at he
  exact C.base.symm.injective (MulAction.injective g⁻¹ he)

def movedDensity (a : SummandAction (G := G) I D) (b : SummandAction (G := G) I T)
    (p : Fin T.B.rank → Fin D.B.rank → Eu M.dim × Eu M.dim → ℂ)
    (r : Fin T.B.rank) (s : Fin D.B.rank) (g : G) (z : Eu M.dim × Eu M.dim) :=
  ∑ u, ∑ v, outCoeff (b := b) C i k r u g z.1 * p u v (shiftedPair C i k j l g z) *
    inCoeff (a := a) C j l v s g z.2 * (absJacobian (shiftBack C j l g) z.2 : ℂ)

include hm in
lemma movedSmooth {z : Eu M.dim × Eu M.dim} (hz : z ∈ LocalAverage.off C.atlas i j)
    (hx : z.1 ∈ domain C i k g) (hy : z.2 ∈ domain C j l g)
    (a : SummandAction (G := G) I D) (b : SummandAction (G := G) I T)
    {p : Fin T.B.rank → Fin D.B.rank → Eu M.dim × Eu M.dim → ℂ}
    (hp : ∀ u v, ContDiffOn ℝ ∞ (p u v) (LocalAverage.off C.atlas k l))
    (r : Fin T.B.rank) (s : Fin D.B.rank) :
    ContMDiffAt (I.prod 𝓘(ℝ,Eu M.dim × Eu M.dim)) 𝓘(ℝ,ℂ) ∞
      (fun w : G × Eu M.dim × Eu M.dim => movedDensity C i k j l a b p r s w.1 w.2) (g,z) := by
  have ho : IsOpen (LocalAverage.off C.atlas k l) :=
    (BundleCalculus.unchartContinuous C.atlas k l).isOpen_inter_preimage
      (rectangle _ _).isOpen isClosed_diagonal.isOpen_compl
  let P := I.prod 𝓘(ℝ,Eu M.dim × Eu M.dim)
  let X := fun w : G × Eu M.dim × Eu M.dim => (w.1,w.2.1)
  let Y := fun w : G × Eu M.dim × Eu M.dim => (w.1,w.2.2)
  have cx : ContMDiffAt P (I.prod 𝓘(ℝ,Eu M.dim)) ∞ X (g,z) :=
    contMDiffAt_fst.prodMk (contDiff_fst.contMDiff.contMDiffAt.comp _ contMDiffAt_snd)
  have cy : ContMDiffAt P (I.prod 𝓘(ℝ,Eu M.dim)) ∞ Y (g,z) :=
    contMDiffAt_fst.prodMk (contDiff_snd.contMDiff.contMDiffAt.comp _ contMDiffAt_snd)
  let Z := fun w : G × Eu M.dim × Eu M.dim => shiftedPair C i k j l w.1 w.2
  have cz : ContMDiffAt P 𝓘(ℝ,Eu M.dim × Eu M.dim) ∞ Z (g,z) :=
    ((smooth (I := I) C i k hm hx).comp (g,z) (f := X) cx).prodMk_space
      ((smooth (I := I) C j l hm hy).comp (g,z) (f := Y) cy)
  have cj := (jacobian (I := I) C j l hm hy).comp (g,z) (f := Y) cy
  unfold movedDensity
  apply contMDiffAt_finsetSum
  intro u _
  apply contMDiffAt_finsetSum
  intro v _
  have cc := ((hp u v).contDiffAt (ho.mem_nhds (mapsOff C i k j l hz hx hy))).contMDiffAt.comp
    (g,z) (f := Z) cz
  have ca := (inputSmooth (a := a) C j l hm v s hy).comp (g,z) (f := Y) cy
  have cb := (outputSmooth (b := b) C i k hm r u hx).comp (g,z) (f := X) cx
  let _ := smoothMul ℂ
  exact ((cb.mul cc).mul ca).mul (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp _ cj)
end OrbitGeometry
end IndexGeometry.GEO12.Equivariant

namespace IndexGeometry.GEO12.Equivariant.OrbitGeometry
open JointExpansions.AN19 BundleProductKernel BundleCalculus MeasureTheory Set
open Excision Excision.KernelTransfer D01_02 LocalCalculus Conjugation Psi.Summand
open scoped _root_.Manifold ContDiff Topology
open TopologicalSpace (Opens)
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000

section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {U V : Opens Z}

def widen (h : U ≤ V) (φ : TestFunction U ℂ ⊤) : TestFunction V ℂ ⊤ :=
  ⟨φ,φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset.trans h⟩

lemma mono_eq (h : U ≤ V) (φ : TestFunction U ℂ ⊤) :
    TestFunction.monoCLM ℂ φ = widen h φ := by
  ext x
  simp only [TestFunction.monoCLM_apply,if_pos (And.intro le_rfl h)]
  rfl
end

section
variable {n : ℕ} {U V W X A B : Opens (E n)}

lemma paired (F : P102.U4.SmoothChart U W) (G : P102.U4.SmoothChart V X)
    (ha : W ≤ A) (hb : X ≤ B)
    {α β : E n → ℂ} (hα : ContDiffOn ℝ ∞ α W) (hβ : ContDiffOn ℝ ∞ β X) :
    ∃ R : RectangleTest U V →L[ℂ] RectangleTest A B,
      (∀ φ z, z ∈ rectangle W X →
        R φ z = α z.1 * β z.2 * φ (F.toFun z.1,G.toFun z.2)) ∧
      (∀ φ, tsupport (R φ) ⊆ Prod.map F.invFun G.invFun '' tsupport φ) := by
  let f := Prod.map F.toFun G.toFun
  let g := Prod.map F.invFun G.invFun
  have hf : ContDiffOn ℝ ∞ f (rectangle W X) :=
    (F.smooth.comp contDiffOn_fst fun _ h => h.1).prodMk
      (G.smooth.comp contDiffOn_snd fun _ h => h.2)
  have hg : ContinuousOn g (rectangle U V) :=
    (F.inv_smooth.continuousOn.comp continuousOn_fst fun _ h => h.1).prodMk
      (G.inv_smooth.continuousOn.comp continuousOn_snd fun _ h => h.2)
  have hi : LeftInvOn g f (rectangle W X) :=
    fun z h => Prod.ext (F.left_inv _ h.1) (G.left_inv _ h.2)
  have hw : ContDiffOn ℝ ∞ (fun z : E n × E n => α z.1 * β z.2) (rectangle W X) :=
    (hα.comp contDiffOn_fst fun _ h => h.1).mul (hβ.comp contDiffOn_snd fun _ h => h.2)
  obtain ⟨T,ht⟩ := pullPair rfl hf hg (fun _ h => ⟨F.inv_mapsTo h.1,G.inv_mapsTo h.2⟩) hi hw
  have hle : rectangle W X ≤ rectangle A B := Set.prod_mono ha hb
  refine ⟨(TestFunction.monoCLM ℂ).comp T,?_,?_⟩
  · intro φ z hz
    rw [ContinuousLinearMap.comp_apply,mono_eq hle]
    exact (ht φ z).trans (indicator_of_mem hz _)
  intro φ
  rw [ContinuousLinearMap.comp_apply,mono_eq hle]
  change tsupport (T φ) ⊆ g '' tsupport φ
  apply closure_minimal _ (φ.hasCompactSupport.image_of_continuousOn (hg.mono φ.tsupport_subset)).isClosed
  intro z hz
  have h := (T φ).tsupport_subset (subset_tsupport _ hz)
  change T φ z ≠ 0 at hz
  rw [ht,indicator_of_mem h] at hz
  exact ⟨_,subset_tsupport φ (right_ne_zero_of_mul hz),hi h⟩
end
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {M : Manifold} [MulAction G M] {I : ModelWithCorners ℝ L H}
    {D T : Psi.Summand M} {d : PositiveDensity M} {ν : Sobolev.DensityMeasure d}
    {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
variable [ContMDiffSMul I M.model ∞ G M]
variable [IsTopologicalGroup G] [LieGroup I ∞ G]
    (C : Psi.Presentation D.B T.B) (i k : C.atlas.Index) (hm : Closed M) (g : G)

lemma subPatch : chartOpen C i k I hm g ≤ patch C.atlas i := fun _ hx => hx.1

lemma inputSection (X : InvariantSpace ν a) (s : Fin D.B.rank)
    (u : TestSpace (chartOpen C i k I hm g)) :
    ∃ t : D.B.sections, sectionSupport t ⊆ region C i ∧
      (∀ x ∈ region C i, ∀ d, single s (widen (subPatch C i k hm g) u) d (coordAt C i x) =
        D.B.coord (C.center i) x (t.val x) d) ∧
      sectionSupport (send (S := D) (V := D) (X.rep g⁻¹) t) ⊆
        backPoint C k '' domain C k i g⁻¹ := by
  classical
  let _ := hm.1
  obtain ⟨t,ht,he⟩ := realizeTest C i s (widen (subPatch C i k hm g) u)
  refine ⟨t,ht,he,?_⟩
  have hs : sectionSupport t ⊆ backPoint C i '' tsupport u := by
    have hc := u.hasCompactSupport.image_of_continuousOn (C.base.symm.continuous.comp_continuousOn
      ((C.atlas.chart i).continuousOn_symm.mono (u.tsupport_subset.trans (subPatch C i k hm g))))
    apply closure_minimal _ hc.isClosed
    intro x hx
    have h := ht (subset_closure hx)
    refine ⟨_,?_,back_chart C i h⟩
    by_contra hn
    have hz : u (C.atlas.chart i (C.base x)) = 0 := image_eq_zero_of_notMem_tsupport hn
    apply hx
    apply (D.B.coord (C.center i) x).injective
    rw [map_zero]
    funext d
    rw [← he x h d]
    by_cases e : d = s
    · subst d
      simp only [single,if_true]
      exact hz
    simp [single,e]
  have hd (t : D.B.sections) (x : M) :
      (send (S := D) (V := D) (X.rep g⁻¹) t).val (g⁻¹ • x) = source a g x (t.val x) :=
    (send_apply X g⁻¹ t _).trans (source_apply g x t.val).symm
  intro y hy
  obtain ⟨x,hx,rfl⟩ := support_image (i := backMap I g) (j := identityBase M)
    (a := source a g) isCompact_univ (fun _ h => (h (mem_univ _)).elim) _ hd
    (fun _ y h => (h ⟨g • y,inv_smul_smul _ _⟩).elim) t hy
  have ht' : x ∈ sectionSupport t := hx.2
  obtain ⟨z,hz,rfl⟩ := hs ht'
  exact ⟨_,maps C i k (g := g) (u.tsupport_subset hz),back_change C i k (u.tsupport_subset hz)⟩

def leftWeight (b : SummandAction (G := G) I T) (r u : Fin T.B.rank) (x : E M.dim) :=
  outCoeff (b := b) C i k r u g (shiftBack C k i g⁻¹ x) *
    (absJacobian (shiftBack C k i g⁻¹) x : ℂ)

def rightWeight (a : SummandAction (G := G) I D) (v s : Fin D.B.rank) (x : E M.dim) :=
  inCoeff (a := a) C i k v s g (shiftBack C k i g⁻¹ x)

include hm in
lemma leftSmooth (r u) :
    ContDiffOn ℝ ∞ (leftWeight C i k g b r u) (domain C k i g⁻¹) := by
  have h : ContDiffOn ℝ ∞ (outCoeff (b := b) C i k r u g) (domain C i k g) :=
    fun x hx => ((outputSmooth (b := b) C i k hm r u hx).comp x
      (f := fun z => (g,z)) (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt.contDiffWithinAt
  let F := chart C i k I hm g
  exact (h.comp F.smooth F.mapsTo).mul
    (Complex.ofRealCLM.contDiff.comp_contDiffOn F.symm.inverseJacobian_smooth)

include hm in
lemma rightSmooth (v s) :
    ContDiffOn ℝ ∞ (rightWeight C i k g a v s) (domain C k i g⁻¹) := by
  have h : ContDiffOn ℝ ∞ (inCoeff (a := a) C i k v s g) (domain C i k g) :=
    fun x hx => ((inputSmooth (a := a) C i k hm v s hx).comp x
      (f := fun z => (g,z)) (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt.contDiffWithinAt
  let F := chart C i k I hm g
  exact h.comp F.smooth F.mapsTo


lemma inputValues (X : InvariantSpace ν a) (s : Fin D.B.rank)
    (u : TestSpace (chartOpen C i k I hm g)) (t : D.B.sections)
    (ht : ∀ x ∈ region C i, ∀ d, single s (widen (subPatch C i k hm g) u) d (coordAt C i x) =
        D.B.coord (C.center i) x (t.val x) d)
    (hs : sectionSupport (send (S := D) (V := D) (X.rep g⁻¹) t) ⊆
        backPoint C k '' domain C k i g⁻¹)
    (w : Fin D.B.rank → TestSpace (chartOpen C k i I hm g⁻¹))
    (hw : ∀ v z, z ∈ domain C k i g⁻¹ →
      w v z = rightWeight C i k g a v s z * u (shiftBack C k i g⁻¹ z))
    (y : M) (hy : y ∈ region C k) (v : Fin D.B.rank) :
    w v (coordAt C k y) = D.B.coord (C.center k) y
      ((send (S := D) (V := D) (X.rep g⁻¹) t).val y) v := by
  by_cases h : y ∈ backPoint C k '' domain C k i g⁻¹
  · obtain ⟨z,hz,rfl⟩ := h
    let x := shiftBack C k i g⁻¹ z
    have hx : x ∈ domain C i k g := (chart C i k I hm g).mapsTo hz
    have e : shiftBack C i k g x = z := (chart C i k I hm g).left_inv z hz
    have ey : backPoint C k z = g⁻¹ • backPoint C i x :=
      (congrArg (backPoint C k) e.symm).trans (back_change C i k hx)
    have et : t.val (backPoint C i x) = u x •
        (D.B.coord (C.center i) (backPoint C i x)).symm (Pi.single s 1) := by
      apply (D.B.coord (C.center i) _).injective
      rw [map_smul,LinearEquiv.apply_symm_apply]
      funext d
      rw [← ht _ (back_mem C i hx.1) d]
      unfold coordAt
      rw [chart_back C i hx.1]
      by_cases hd : d = s
      · subst d
        simp [single,widen]
      simp [single,hd]
    unfold coordAt
    rw [chart_back C k hz.1,hw v z hz,ey,send_apply,← source_apply g _ t.val,et,map_smul,map_smul]
    exact mul_comm _ _
  have hn : coordAt C k y ∉ domain C k i g⁻¹ :=
    fun hz => h ⟨_,hz,back_chart C k hy⟩
  have hz : (send (S := D) (V := D) (X.rep g⁻¹) t).val y = 0 := by
    by_contra he
    exact h (hs (subset_closure he))
  rw [(w v).zero_on_compl hn,hz,map_zero]
  rfl

lemma outputValue (Y : InvariantSpace ν b) (t : T.B.sections) (r : Fin T.B.rank)
    {x} (hx : x ∈ domain C i k g) :
    output C i (send (S := T) (V := T) (Y.rep g) t) r x =
      ∑ u, outCoeff (b := b) C i k r u g x * output C k t u (shiftBack C i k g x) := by
  let y := backPoint C i x
  let z := g⁻¹ • y
  let A := (T.B.coord (C.center i) y).toLinearMap.comp
    ((target b g y).comp (T.B.coord (C.center k) z).symm.toLinearMap)
  have e (u) : outCoeff (b := b) C i k r u g x = LinearMap.toMatrix' A r u := by
    rw [LinearMap.toMatrix'_apply]
    rfl
  have h (u) : output C k t u (shiftBack C i k g x) = T.B.coord (C.center k) z (t.val z) u := by
    change T.B.coord _ (backPoint C k _) (t.val _) u = _
    rw [back_change C i k hx]
  simp_rw [e,h]
  refine Eq.trans ?_ (congrFun (LinearMap.toMatrix'_mulVec A (T.B.coord (C.center k) z (t.val z))).symm r)
  change T.B.coord _ y ((send (S := T) (V := T) (Y.rep g) t).val y) r =
    T.B.coord _ y (target b g y ((T.B.coord (C.center k) z).symm (T.B.coord _ z (t.val z)))) r
  rw [LinearEquiv.symm_apply_apply,send_apply]
  rfl

lemma outputPair (Y : InvariantSpace ν b) (t : T.B.sections) (r : Fin T.B.rank)
    (v : TestSpace (chartOpen C i k I hm g))
    (w : Fin T.B.rank → TestSpace (chartOpen C k i I hm g⁻¹))
    (hw : ∀ u z, z ∈ domain C k i g⁻¹ →
      w u z = leftWeight C i k g b r u z * v (shiftBack C k i g⁻¹ z)) :
    (∑ u, testPairing (output C k t u) (widen (subPatch C k i hm g⁻¹) (w u))) =
    ∑ d, testPairing (output C i (send (S := T) (V := T) (Y.rep g) t) d)
      (single r (widen (subPatch C i k hm g) v) d) := by
  rw [Fintype.sum_eq_single r (f := fun d =>
    testPairing (output C i (send (S := T) (V := T) (Y.rep g) t) d)
      (single r (widen (subPatch C i k hm g) v) d))]
  · rw [sum_output C k t (fun u => widen (subPatch C k i hm g⁻¹) (w u))]
    simp only [single,if_true]
    let F := chart C i k I hm g
    change (∫ z, ∑ u, output C k t u z * w u z ∂euclideanVolume M.dim) =
      ∫ x, output C i (send (S := T) (V := T) (Y.rep g) t) r x * v x ∂euclideanVolume M.dim
    apply integrate_change rfl F.mapsTo F.inv_mapsTo
      (fun _ h => F.left_inv _ h) (fun _ h => F.right_inv _ h) F.smooth
    · intro z hz
      exact Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ ((w u).zero_on_compl hz)
    · intro x hx
      exact mul_eq_zero_of_right _ (v.zero_on_compl hx)
    intro z hz
    rw [outputValue C i k g Y t r (F.mapsTo hz),Complex.real_smul]
    have he : shiftBack C i k g (shiftBack C k i g⁻¹ z) = z := F.left_inv z hz
    change _ = (absJacobian (shiftBack C k i g⁻¹) z : ℂ) *
      ((∑ u, outCoeff (b := b) C i k r u g (shiftBack C k i g⁻¹ z) *
        output C k t u (shiftBack C i k g (shiftBack C k i g⁻¹ z))) * v (shiftBack C k i g⁻¹ z))
    rw [he,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hw u z hz]
    unfold leftWeight
    ring
  · intro d hd
    simp [single,hd,testPairing]

variable (j l : C.atlas.Index)
lemma subRect : rectangle (chartOpen C i k I hm g) (chartOpen C j l I hm g) ≤
    rectangle (patch C.atlas i) (patch C.atlas j) :=
  Set.prod_mono (subPatch C i k hm g) (subPatch C j l hm g)

lemma twoChart (X : InvariantSpace ν a) (Y : InvariantSpace ν b) (P : D.Op T)
    {J K : BundleKernel C.src C.dst}
    (hJ : Psi.Acts C J (extendOp P))
    (hK : Psi.Acts C K (extendOp ((Y.rep g).comp (P.comp (X.rep g⁻¹)))))
    (r : Fin T.B.rank) (s : Fin D.B.rank)
    (φ : RectangleTest (chartOpen C i k I hm g) (chartOpen C j l I hm g)) :
    ∃ ψ : Fin T.B.rank → Fin D.B.rank → RectangleTest (patch C.atlas k) (patch C.atlas l),
      (∀ u v z, z ∈ domain C k i g⁻¹ ×ˢ domain C l j g⁻¹ →
        ψ u v z = leftWeight C i k g b r u z.1 * rightWeight C j l g a v s z.2 *
          φ (shiftBack C k i g⁻¹ z.1,shiftBack C l j g⁻¹ z.2)) ∧
      (∀ u v, tsupport (ψ u v) ⊆ shiftedPair C i k j l g '' tsupport φ) ∧
      K.val i j r s (widen (subRect C i k hm g j l) φ) =
        ∑ u, ∑ v, J.val k l u v (ψ u v) := by
  let F := chart C i k I hm g
  let B := chart C j l I hm g
  choose R hr hs using fun u v => paired F B (subPatch C k i hm g⁻¹)
    (subPatch C l j hm g⁻¹) (leftSmooth C i k hm g (b := b) r u)
    (rightSmooth C j l hm g (a := a) v s)
  refine ⟨fun u v => R u v φ,fun u v => hr u v φ,fun u v => hs u v φ,?_⟩
  let S : Entry (chartOpen C i k I hm g) (chartOpen C j l I hm g) :=
    (K.val i j r s).comp (TestFunction.monoCLM ℂ)
  let Q := ∑ u, ∑ v, (J.val k l u v).comp (R u v)
  have eq : S = Q := by
    apply entry_ext
    intro f h
    choose w hw using fun u => make_test F.mapsTo F.inv_mapsTo
      (fun _ e => F.left_inv _ e) F.smooth F.inv_smooth.continuousOn
      (leftSmooth C i k hm g (b := b) r u) f
    choose z hz using fun v => make_test B.mapsTo B.inv_mapsTo
      (fun _ e => B.left_inv _ e) B.smooth B.inv_smooth.continuousOn
      (rightSmooth C j l hm g (a := a) v s) h
    let w' := fun u => widen (subPatch C k i hm g⁻¹) (w u)
    let z' := fun v => widen (subPatch C l j hm g⁻¹) (z v)
    have ep (u v) : R u v (productTest f h) = productTest (w' u) (z' v) := by
      ext y
      change _ = w u y.1 * z v y.2
      by_cases hy : y ∈ domain C k i g⁻¹ ×ˢ domain C l j g⁻¹
      · rw [hr u v _ y hy,hw u _ hy.1,hz v _ hy.2]
        change _ * _ * (f _ * h _) = _
        ring
      have hn : y ∉ tsupport (R u v (productTest f h)) := by
        intro ht
        obtain ⟨x,hx,rfl⟩ := hs u v _ ht
        have hx' := (productTest f h).tsupport_subset hx
        exact hy ⟨F.inv_mapsTo hx'.1,B.inv_mapsTo hx'.2⟩
      rw [image_eq_zero_of_notMem_tsupport hn]
      by_cases e : y.1 ∈ domain C k i g⁻¹
      · rw [(z v).zero_on_compl (fun h' => hy ⟨e,h'⟩),Pi.zero_apply,mul_zero]
      rw [(w u).zero_on_compl e,Pi.zero_apply,zero_mul]
    obtain ⟨t,ht,he,ht'⟩ := inputSection C j l hm g X s h
    let t' := send (S := D) (V := D) (X.rep g⁻¹) t
    have hsub : sectionSupport t' ⊆ region C l :=
      ht'.trans (image_subset_iff.mpr fun _ e => back_mem C l e.1)
    have h1 := hJ k l t' hsub z' (inputValues C j l hm g X s h t he ht' z hz) w'
    rw [extend_comp (S := D) (T := T) (V := D) (W := T)] at hK
    have h2 := hK i j t ht _ he (single r (widen (subPatch C i k hm g) f))
    rw [action_single] at h2
    unfold S Q
    rw [ContinuousLinearMap.comp_apply,mono_eq (subRect C i k hm g j l)]
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,ep]
    exact h2.trans ((outputPair C i k hm g Y (extendOp P t') r f w hw).symm.trans h1.symm)
  have he := DFunLike.congr_fun eq φ
  unfold S Q at he
  rw [ContinuousLinearMap.comp_apply,mono_eq (subRect C i k hm g j l)] at he
  simpa only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply] using he


theorem transport : Spec.transport := by
  intro L H G _ _ _ I _ _ _ _ _ _ _ _ _ μ _ _ M hm _ _ D T d ν a b X Y σ _ _ P C J hJ _ K hK _
  intro g i k V h φ r s
  let U := chartOpen C i k I hm g
  have hv : kernelDomain V ≤ rectangle U U := Set.prod_mono h h
  obtain ⟨ψ,he,hs,hp⟩ := twoChart C i k hm g i k X Y P hJ (hK g) r s (widen hv φ)
  refine ⟨ψ,?_,?_,hp⟩
  · rintro u v ⟨x,y⟩ ⟨⟨x',hx,rfl⟩,⟨y',hy,rfl⟩⟩
    rw [he u v _ ⟨maps C i k (h hx),maps C i k (h hy)⟩]
    unfold leftWeight rightWeight
    dsimp only [widen]
    ring!
  · intro u v z hz
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    obtain ⟨w,hw,rfl⟩ := hs u v ht
    have hw' := φ.tsupport_subset hw
    exact hz ⟨⟨_,hw'.1,rfl⟩,⟨_,hw'.2,rfl⟩⟩

open private testInt localUnique from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus

lemma offOpen : IsOpen (LocalAverage.off C.atlas i j) :=
  (unchartContinuous C.atlas i j).isOpen_inter_preimage
    (rectangle _ _).isOpen isClosed_diagonal.isOpen_compl

include hm in
lemma offFormula (X : InvariantSpace ν a) (Y : InvariantSpace ν b) (P : D.Op T)
    {J K : BundleKernel C.src C.dst}
    (hJ : Psi.Acts C J (extendOp P))
    (hK : Psi.Acts C K (extendOp ((Y.rep g).comp (P.comp (X.rep g⁻¹)))))
    (r : Fin T.B.rank) (s : Fin D.B.rank)
    {p : Fin T.B.rank → Fin D.B.rank → E M.dim × E M.dim → ℂ}
    (hp : ∀ u v, ContDiffOn ℝ ∞ (p u v) (LocalAverage.off C.atlas k l))
    (he : ∀ u v (ψ : RectangleTest (patch C.atlas k) (patch C.atlas l)),
      tsupport ψ ⊆ LocalAverage.off C.atlas k l → J.val k l u v ψ = ∫ z, p u v z * ψ z)
    (φ : RectangleTest (patch C.atlas i) (patch C.atlas j))
    (hφ : tsupport φ ⊆ LocalAverage.off C.atlas i j ∩ (domain C i k g ×ˢ domain C j l g)) :
    K.val i j r s φ = ∫ z, movedDensity C i k j l a b p r s g z * φ z := by
  let F := chart C i k I hm g
  let B := chart C j l I hm g
  let U := rectangle (chartOpen C i k I hm g) (chartOpen C j l I hm g)
  let V := rectangle (chartOpen C k i I hm g⁻¹) (chartOpen C l j I hm g⁻¹)
  let t : TestFunction U ℂ ⊤ := ⟨φ,φ.contDiff,φ.hasCompactSupport,fun _ h => (hφ h).2⟩
  obtain ⟨ψ,hψ,hs,eq⟩ := twoChart C i k hm g j l X Y P hJ hK r s t
  have sub (u v) : tsupport (ψ u v) ⊆ LocalAverage.off C.atlas k l ∩ (V : Set _) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := hs u v hz
    obtain ⟨ho,hx,hy⟩ := hφ hx
    exact ⟨mapsOff C i k j l ho hx hy,maps C i k hx,maps C j l hy⟩
  have hsub (u v) : tsupport (ψ u v) ⊆ LocalAverage.off C.atlas k l :=
    fun _ h => (sub u v h).1
  have hi (u v) : Integrable (fun z => p u v z * ψ u v z) volume := testInt (offOpen C k l) (hp u v).continuousOn (ψ u v) (hsub u v)
  let q := fun z => ∑ u, ∑ v, p u v z * ψ u v z
  have hq : (∑ u, ∑ v, J.val k l u v (ψ u v)) = ∫ z, q z := by
    unfold q
    rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ (fun v _ => hi u v))]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_finsetSum _ (fun v _ => hi u v)]
    exact Finset.sum_congr rfl fun v _ => he u v _ (hsub u v)
  refine eq.trans (hq.trans ?_)
  have h0 (z) (hz : z ∉ V) : q z = 0 :=
    Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ =>
      mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun h => hz (sub u v h).2))
  have h1 (z) (hz : z ∉ U) : movedDensity C i k j l a b p r s g z * φ z = 0 :=
    mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun h => hz (hφ h).2))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h1]
  refine (subst_rect rfl F.inv_mapsTo F.mapsTo (fun _ h => F.right_inv _ h)
    (fun _ h => F.left_inv _ h) F.inv_smooth B.inv_mapsTo B.mapsTo
    (fun _ h => B.right_inv _ h) (fun _ h => B.left_inv _ h) B.inv_smooth q).trans ?_
  apply setIntegral_congr_fun U.isOpen.measurableSet
  intro z hz
  change (absJacobian (shiftBack C i k g) z.1 * absJacobian (shiftBack C j l g) z.2) •
    q (shiftedPair C i k j l g z) = _
  have hc : (absJacobian (shiftBack C i k g) z.1 : ℂ) *
      (absJacobian (shiftBack C k i g⁻¹) (shiftBack C i k g z.1) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    exact (congrArg Complex.ofReal (Change.jac_inv F.symm hz.1)).trans Complex.ofReal_one
  unfold q movedDensity
  simp only [Complex.real_smul,Complex.ofReal_mul,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [hψ u v _ ⟨maps C i k hz.1,maps C j l hz.2⟩]
  unfold leftWeight rightWeight shiftedPair
  dsimp only [t]
  rw [inverse C i k hz.1,inverse C j l hz.2]
  conv_rhs => rw [← one_mul (_ * φ z),← hc]
  ring!

theorem regularOff : Spec.regularOff := by
  intro L H G _ _ _ I _ _ _ _ _ _ _ _ _ μ _ _ M hm _ _ D T d ν a b X Y σ _ _ P C J hJ hc K hK hcl
  intro i j r s
  choose q hq eq using fun g => (hcl g).1 i j r s
  refine ⟨q,?_,eq⟩
  intro g z hz
  obtain ⟨k,hk⟩ := C.atlas.cover (C.base (g⁻¹ • backPoint C i z.1))
  obtain ⟨l,hl⟩ := C.atlas.cover (C.base (g⁻¹ • backPoint C j z.2))
  have hx : z.1 ∈ domain C i k g := ⟨hz.1.1,hk⟩
  have hy : z.2 ∈ domain C j l g := ⟨hz.1.2,hl⟩
  choose p hp he using hc.1 k l
  have sm := movedSmooth C i k hm j l hz hx hy a b hp r s
  apply sm.congr_of_eventuallyEq
  have cx : ContinuousAt (fun w : G × E M.dim × E M.dim => (w.1,w.2.1)) (g,z) :=
    continuousAt_fst.prodMk_nhds (continuousAt_fst.comp continuousAt_snd)
  have cy : ContinuousAt (fun w : G × E M.dim × E M.dim => (w.1,w.2.2)) (g,z) :=
    continuousAt_fst.prodMk_nhds (continuousAt_snd.comp continuousAt_snd)
  filter_upwards [cx.eventually (valid (I := I) C i k hm hx),
    cy.eventually (valid (I := I) C j l hm hy),
    continuousAt_snd.eventually ((offOpen C i j).mem_nhds hz)] with w h1 h2 ho
  let W := LocalAverage.off C.atlas i j ∩ (domain C i k w.1 ×ˢ domain C j l w.1)
  have hw : IsOpen W := (offOpen C i j).inter
    ((chartOpen C i k I hm w.1).isOpen.prod (chartOpen C j l I hm w.1).isOpen)
  have hs : W ⊆ rectangle (patch C.atlas i) (patch C.atlas j) := fun _ h => h.1.1
  have ct : ContinuousOn (movedDensity C i k j l a b p r s w.1) W := by
    intro y h
    exact ((movedSmooth C i k hm j l h.1 h.2.1 h.2.2 a b hp r s).continuousAt.comp
      (continuousAt_const (y := w.1) |>.prodMk_nhds continuousAt_id)).continuousWithinAt
  refine localUnique hw hs ((hq w.1).continuousOn.mono (fun _ h => h.1)) ct ?_
    (show w.2 ∈ W from ⟨ho,h1,h2⟩)
  intro φ hφ
  exact (eq w.1 φ (fun _ h => (hφ h).1)).symm.trans
    (offFormula C i k hm w.1 j l X Y P hJ (hK w.1) r s hp he φ hφ)

end IndexGeometry.GEO12.Equivariant.OrbitGeometry
