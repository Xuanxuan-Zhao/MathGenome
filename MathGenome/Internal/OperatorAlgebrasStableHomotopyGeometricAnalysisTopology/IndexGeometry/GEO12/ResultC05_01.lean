import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC05_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpinAction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompatibleDirac
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section
namespace IndexGeometry.GEO12.C0501
open Geometry Spin Support.CompatibleDirac Set Module
open scoped _root_.Manifold TensorProduct ContDiff
set_option maxHeartbeats 1400000

theorem spinors : Specs.IndexGeometry.GEO12.C0501.spinors := by
  intro M g o P he
  obtain ⟨E,f,C,hf,hm,ha,hd,hg⟩ := SpinAction.descent P
  obtain ⟨G,hG⟩ := hg he
  exact ⟨E,f,C,G,hf,hm,ha,hd,hG⟩

theorem graded : Specs.IndexGeometry.GEO12.C0501.graded := by
  refine ⟨?_, odd, symmetry⟩
  intro M g E C G x
  refine ⟨?_, ?_, fun s b hb => diracOrtho C s b hb⟩
  · intro u
    have sq : G.gamma x (G.gamma x u) = u := LinearMap.congr_fun (G.square x) u
    refine ⟨((2:ℂ)⁻¹ • (u + G.gamma x u), (2:ℂ)⁻¹ • (u - G.gamma x u)), ?_, ?_⟩
    · simp only [map_smul,map_add,map_sub,sq]
      constructor
      · rw [add_comm]
      constructor <;> module
    · rintro ⟨a,b⟩ ⟨ha,hb,rfl⟩
      simp only [map_add,ha,hb]
      apply Prod.ext <;> dsimp <;> module
  · intro u v hu hv
    have e := G.symmetric x u v
    rw [hu,hv,C.h.hermitian x (-v) u, ← neg_one_smul ℂ v, C.h.linear,
      C.h.hermitian x u v, star_mul, star_neg, star_one, star_star, mul_neg_one] at e
    exact CharZero.neg_eq_self_iff.mp e.symm

variable {M : Manifold} {g : RiemannianMetric M} {E W T : SmoothBundle M ℂ}
  {C : CliffordModule g E} {G : Grading C} {h : W.Metric} {D : W.Connection}
  {F : TensorFrame E W T} {k : T.Metric} {P : T.Connection} {a : Action T}
  {U : Set M}

lemma secAdd {s t : Sec T} (hs : T.SectionOn U s) (ht : T.SectionOn U t) :
    T.SectionOn U (s+t) := by
  intro b i
  simp only [Pi.add_apply,map_add]
  exact (hs b i).add (ht b i)

local instance : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiff_mul := ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp contMDiff_fst).clm_apply contMDiff_snd

local instance : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiffAt_inv₀ x hx := contMDiffAt_iff_contDiffAt.mpr (contDiffAt_inv ℝ hx)

lemma secSmul {s : Sec E} {f : M → ℂ} (hf : ScalarOn M U f) (hs : E.SectionOn U s) :
    E.SectionOn U (fun y => f y • s y) := by
  intro b i
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]
  exact (hf.mono inter_subset_left).mul (hs b i)


def localBasis (E : SmoothBundle M ℂ) (x y : M) :=
  (Pi.basisFun ℂ (Fin E.rank)).map (E.coord x y).symm

lemma localSmooth (x : M) (sub : U ⊆ E.patch x) (i : Fin E.rank) :
    E.SectionOn U (fun y => localBasis E x y i) := by
  intro b j
  simp only [localBasis,Basis.map_apply]
  exact (E.transition b x _ j).mono fun y hy => ⟨hy.2,sub hy.1⟩

lemma detSmooth {ι : Type} [Fintype ι] [DecidableEq ι] (A : M → Matrix ι ι ℂ)
    (ha : ∀ i j, ScalarOn M U (fun y => A y i j)) :
    ScalarOn M U (fun y => (A y).det) := by
  simp only [Matrix.det_apply']
  exact contMDiffOn_finsetSum fun σ _ => contMDiffOn_const.mul (contMDiffOn_finsetProd fun i _ => ha (σ i) i)

lemma components (x : M) (sub : U ⊆ T.patch x)
    (B : ∀ y, Basis (Fin T.rank) ℂ (T.fiber y))
    (hb : ∀ i, T.SectionOn U (fun y => B y i)) {s : Sec T} (hs : T.SectionOn U s)
    (i : Fin T.rank) : ScalarOn M U (fun y => (B y).repr (s y) i) := by
  let A := fun y => (localBasis T x y).toMatrix (B y)
  let b := fun y => (localBasis T x y).repr (s y)
  have ha (j l) : ScalarOn M U (fun y => A y j l) := by
    simpa [ScalarOn,A, Basis.toMatrix_apply,localBasis] using
      ((hb l x j).mono (subset_inter (Subset.refl U) sub))
  have hv (j) : ScalarOn M U (fun y => b y j) := by
    simpa [ScalarOn,b,localBasis] using ((hs x j).mono (subset_inter (Subset.refl U) sub))
  have hd (y) : (A y).det ≠ 0 := by
    simpa [ScalarOn,A,Basis.det_apply] using ((localBasis T x y).isUnit_det (B y)).ne_zero
  have hc : ScalarOn M U (fun y => ((A y).updateCol i (b y)).det) := by
    apply detSmooth
    intro j l
    by_cases hl : l = i
    · subst l
      simpa using hv j
    · simpa [hl] using ha j l
  apply (((detSmooth A ha).inv₀ (fun y _ => hd y)).mul hc).congr
  intro y _
  have e : (A y).mulVec ((B y).repr (s y)) = b y := by simp [A,b]
  simp only [Pi.mul_apply]
  rw [← Matrix.cramer_apply, ← e, Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (hd y)]

def patch (E W T : SmoothBundle M ℂ) (U : Set M) (x : M) :=
  U ∩ (E.patch x ∩ W.patch x ∩ T.patch x)

lemma patchOpen (E W T : SmoothBundle M ℂ) (ho : IsOpen U) (x : M) :
    IsOpen (patch E W T U x) :=
  ho.inter (((E.opened x).inter (W.opened x)).inter (T.opened x))

lemma patchMem (E W T : SmoothBundle M ℂ) {x : M} (hx : x ∈ U) :
    x ∈ patch E W T U x := ⟨hx,⟨E.covers x,W.covers x⟩,T.covers x⟩

lemma tensorInduction (H : Twist C h D F k P a) (ho : IsOpen U) (x : M)
    (R : Sec T → Prop)
    (pure : ∀ s t, E.SectionOn (patch E W T U x) s → W.SectionOn (patch E W T U x) t →
      R (pureSection F s t))
    (add : ∀ s t, T.SectionOn (patch E W T U x) s → T.SectionOn (patch E W T U x) t →
      R s → R t → R (s+t))
    (s : Sec T) (hs : T.SectionOn (patch E W T U x) s) : R s := by
  let V := patch E W T U x
  let L := fun y => ((localBasis E x y).tensorProduct (localBasis W x y)).map (F y)
  let e := (L x).indexEquiv (localBasis T x x)
  let B := fun y => (L y).reindex e
  let u := fun i y => localBasis E x y (e.symm i).1
  let w := fun i y => localBasis W x y (e.symm i).2
  have hu (i) : E.SectionOn V (u i) := localSmooth x (fun _ hy => hy.2.1.1) _
  have hw (i) : W.SectionOn V (w i) := localSmooth x (fun _ hy => hy.2.1.2) _
  have eq (i y) : B y i = pureSection F (u i) (w i) y := by
    simp [B,L,Basis.tensorProduct_apply',pureSection,u,w]
  have hb (i) : T.SectionOn V (fun y => B y i) := by
    simp_rw [eq]
    exact (H.2.2.2 V (patchOpen E W T ho x) _ _ (hu i) (hw i)).1
  let f := fun i y => (B y).repr (s y) i
  let z : Fin T.rank → Sec T := fun i y => f i y • B y i
  have hz (i) : T.SectionOn V (z i) ∧ R (z i) := by
    have hf : ScalarOn M V (f i) := components x (fun _ hy => hy.2.2) B hb hs i
    refine ⟨secSmul hf (hb i), ?_⟩
    have ez : z i = pureSection F (fun y => f i y • u i y) (w i) := by
      funext y
      simp only [z,eq,pureSection,← map_smul]
      rfl
    rw [ez]
    exact pure _ _ (secSmul hf (hu i)) (hw i)
  have all (I : Finset (Fin T.rank)) :
      T.SectionOn V (∑ i ∈ I, z i) ∧ R (∑ i ∈ I, z i) := by
    induction I using Finset.induction_on with
    | empty =>
      have zero (A : SmoothBundle M ℂ) : A.SectionOn V 0 := by
        intro b i
        simp only [Pi.zero_apply,map_zero]
        exact contMDiffOn_const
      have ez : pureSection F 0 0 = 0 := by ext; simp [pureSection]
      rw [Finset.sum_empty]
      exact ⟨zero T, ez ▸ pure _ _ (zero E) (zero W)⟩
    | @insert i I hi ih =>
      rw [Finset.sum_insert hi]
      exact ⟨secAdd (hz i).1 ih.1, add _ _ (hz i).1 ih.1 (hz i).2 ih.2⟩
  have es : ∑ i, z i = s := by
    funext y
    rw [Finset.sum_apply]
    exact (B y).sum_repr (s y)
  exact es ▸ (all Finset.univ).2


lemma covAdd (P : T.Connection) (ho : IsOpen U) {s t : Sec T}
    (hs : T.SectionOn U s) (ht : T.SectionOn U t) {x : M} (hx : x ∈ U) (v : Tangent M x) :
    covD P (s+t) x v = covD P s x v + covD P t x v :=
  LinearMap.congr_fun (P.add U ho s t hs ht x hx) v

lemma rightAdd (k : T.Metric) (x : M) (u v w : T.fiber x) :
    k.h x u (v+w) = k.h x u v + k.h x u w := by
  rw [k.hermitian x (v+w),k.add,star_add,← k.hermitian,← k.hermitian]

lemma tensorUnitary (H : Twist C h D F k P a) : Spin.Unitary k P := by
  intro U ho s t hs ht x hx v
  let V := patch E W T U x
  have hv : IsOpen V := patchOpen E W T ho x
  have hm : x ∈ V := patchMem E W T hx
  let R := fun s t : Sec T => diff (fun y => k.h y (s y) (t y)) x v =
    k.h x (covD P s x v) (t x) + k.h x (s x) (covD P t x v)
  have plus (r s t : Sec T) (hr : T.SectionOn V r) (hs : T.SectionOn V s)
      (ht : T.SectionOn V t) (h1 : R r t) (h2 : R s t) : R (r+s) t := by
    unfold R at *
    rw [covAdd P hv hr hs hm]
    simp only [Pi.add_apply,k.add]
    rw [SpinAction.diffAdd (hv.mem_nhds hm) (k.smooth V hv _ _ hr ht)
      (k.smooth V hv _ _ hs ht),h1,h2]
    ring
  have plus' (r s t : Sec T) (hr : T.SectionOn V r) (hs : T.SectionOn V s)
      (ht : T.SectionOn V t) (h1 : R r s) (h2 : R r t) : R r (s+t) := by
    unfold R at *
    rw [covAdd P hv hs ht hm]
    simp only [Pi.add_apply,rightAdd]
    rw [SpinAction.diffAdd (hv.mem_nhds hm) (k.smooth V hv _ _ hr hs)
      (k.smooth V hv _ _ hr ht),h1,h2]
    ring
  refine tensorInduction H ho x (fun r => R r t) ?_
    (fun r u hr hu => plus r u t hr hu (restrictSec ht inter_subset_left))
    s (restrictSec hs inter_subset_left)
  intro r u hr hu
  refine tensorInduction H ho x (R (pureSection F r u)) ?_
    (fun s t => plus' _ s t (H.2.2.2 V hv _ _ hr hu).1) t (restrictSec ht inter_subset_left)
  intro l w hl hw
  unfold R
  rw [(H.2.2.2 V hv _ _ hr hu).2 x hm,(H.2.2.2 V hv _ _ hl hw).2 x hm]
  simp only [pureSection,map_add,k.add,rightAdd,H.2.1]
  rw [SpinAction.diffMul (hv.mem_nhds hm) (C.h.smooth V hv _ _ hr hl)
    (h.smooth V hv _ _ hu hw),C.unitary V hv _ _ hr hl x hm,H.1 V hv _ _ hu hw x hm]
  ring


lemma inducedRule (H : Twist C h D F k P a) (ho : IsOpen U)
    (L : EndField E) (A : EndField T)
    (act : ∀ y u w, A y (F y (u ⊗ₜ[ℂ] w)) = F y (L y u ⊗ₜ[ℂ] w))
    (sm : ∀ V, IsOpen V → V ⊆ U → ∀ s, E.SectionOn V s →
      E.SectionOn V (fun y => L y (s y)))
    (s : Sec T) (hs : T.SectionOn U s) :
    T.SectionOn U (fun y => A y (s y)) ∧
    ∀ x ∈ U, ∀ (v : Tangent M x) (l : End ℂ (E.fiber x)) (b : End ℂ (T.fiber x)),
      (∀ u w, b (F x (u ⊗ₜ[ℂ] w)) = F x (l u ⊗ₜ[ℂ] w)) →
      (∀ V, IsOpen V → V ⊆ U → x ∈ V → ∀ r, E.SectionOn V r →
        covD C.D (fun y => L y (r y)) x v = l (r x) + L x (covD C.D r x v)) →
      covD P (fun y => A y (s y)) x v = b (s x) + A x (covD P s x v) := by
  have smooth (x : M) (r : Sec T) (hr : T.SectionOn (patch E W T U x) r) :
      T.SectionOn (patch E W T U x) (fun y => A y (r y)) := by
    have hv := patchOpen E W T ho x
    refine tensorInduction H ho x (fun t => T.SectionOn (patch E W T U x)
      (fun y => A y (t y))) ?_ ?_ r hr
    · intro u w hu hw
      simp only [pureSection,act]
      exact (H.2.2.2 _ hv _ _ (sm _ hv inter_subset_left _ hu) hw).1
    · intro t z _ _ ht hz
      simp only [Pi.add_apply,map_add]
      exact secAdd ht hz
  constructor
  · intro d i x hx
    exact ((smooth x s (restrictSec hs inter_subset_left) d i).contMDiffAt
      (((patchOpen E W T ho x).inter (T.opened d)).mem_nhds
        ⟨patchMem E W T hx.1,hx.2⟩)).contMDiffWithinAt
  intro x hx v l b hb hd
  have hv := patchOpen E W T ho x
  have hm := patchMem E W T hx
  refine tensorInduction H ho x (fun r => covD P (fun y => A y (r y)) x v =
    b (r x) + A x (covD P r x v)) ?_ ?_ s (restrictSec hs inter_subset_left)
  · intro u w hu hw
    have he : (fun y => A y (pureSection F u w y)) =
        pureSection F (fun y => L y (u y)) w := by funext y; exact act _ _ _
    rw [he,(H.2.2.2 _ hv _ _ (sm _ hv inter_subset_left _ hu) hw).2 x hm,
      (H.2.2.2 _ hv _ _ hu hw).2 x hm,hd _ hv inter_subset_left hm _ hu]
    simp only [pureSection,TensorProduct.add_tmul,map_add,act,hb,add_assoc]
  · intro r t hr ht h1 h2
    have he : (fun y => A y ((r+t) y)) =
        (fun y => A y (r y)) + (fun y => A y (t y)) := by funext y; exact map_add _ _ _
    rw [he,covAdd P hv (smooth x r hr) (smooth x t ht) hm,covAdd P hv hr ht hm,h1,h2]
    simp only [Pi.add_apply,map_add]
    abel


lemma fiberInduction (F : TensorFrame E W T) (x : M) (R : T.fiber x → Prop)
    (pure : ∀ u w, R (F x (u ⊗ₜ[ℂ] w)))
    (add : ∀ u v, R u → R v → R (u+v)) (z : T.fiber x) : R z := by
  obtain ⟨t,rfl⟩ := (F x).surjective z
  induction t using TensorProduct.induction_on with
  | zero => simpa using pure 0 0
  | tmul u w => exact pure u w
  | add u v hu hv => rw [map_add]; exact add _ _ hu hv

lemma gammaPure (G : Grading C) (F : TensorFrame E W T) (x : M) (u : E.fiber x)
    (w : W.fiber x) : twistedGamma G F x (F x (u ⊗ₜ[ℂ] w)) =
      F x (G.gamma x u ⊗ₜ[ℂ] w) := by simp [twistedGamma]

lemma pairing (H : Twist C h D F k P a) (x : M)
    (L : End ℂ (E.fiber x)) (A : End ℂ (T.fiber x)) (c : ℂ)
    (act : ∀ u w, A (F x (u ⊗ₜ[ℂ] w)) = F x (L u ⊗ₜ[ℂ] w))
    (adj : ∀ r s, C.h.h x (L r) s = c * C.h.h x r (L s)) (r s : T.fiber x) :
    k.h x (A r) s = c * k.h x r (A s) := by
  refine fiberInduction F x (fun t => k.h x (A t) s = c * k.h x t (A s)) ?_ ?_ r
  · intro u w
    generalize ht : F x (u ⊗ₜ[ℂ] w) = t
    refine fiberInduction F x (fun z => k.h x (A t) z = c * k.h x t (A z)) ?_ ?_ s
    · intro l m
      rw [← ht,act,act,H.2.1,H.2.1,adj,mul_assoc]
    · intro l m hl hm
      rw [map_add,rightAdd,rightAdd,hl,hm,mul_add]
  · intro l m hl hm
    rw [map_add,k.add,k.add,hl,hm,mul_add]


def productModule (H : Twist C h D F k P a) : CliffordModule g T where
  closed := C.closed
  h := k
  D := P
  unitary := tensorUnitary H
  c := a
  smooth U ho X s hX hs :=
    (inducedRule H ho (fun y => C.c y (X y)) (fun y => a y (X y))
      (fun y => H.2.2.1 y (X y))
      (fun V hv sub r hr => C.smooth V hv X r (hX.mono sub) hr) s hs).1
  clifford x v w := by
    apply LinearMap.ext
    intro z
    let d : ℂ := -2 * (g.g x v w : ℂ)
    change a x v (a x w z) + a x w (a x v z) = d • z
    refine fiberInduction F x (fun t => a x v (a x w t) + a x w (a x v t) = d • t) ?_ ?_ z
    · intro u t
      have e : C.c x v (C.c x w u) + C.c x w (C.c x v u) = d • u :=
        LinearMap.congr_fun (C.clifford x v w) u
      simp only [H.2.2.1,← map_add,← TensorProduct.add_tmul,e]
      exact map_smul (F x) d (u ⊗ₜ[ℂ] t)
    · intro u t hu ht
      simp only [map_add,smul_add,← hu,← ht]
      abel
  skew x v s t := by
    simpa using pairing H x (C.c x v) (a x v) (-1) (H.2.2.1 x v)
      (fun r u => by simp [C.skew]) s t
  compatible U ho X s hX hs x hx v :=
    (inducedRule H ho (fun y => C.c y (X y)) (fun y => a y (X y))
      (fun y => H.2.2.1 y (X y))
      (fun V hv sub r hr => C.smooth V hv X r (hX.mono sub) hr) s hs).2 x hx v
      (C.c x (leviCivita g X x v)) (a x (leviCivita g X x v)) (H.2.2.1 x _)
      (fun V hv sub hm r hr => C.compatible V hv X r (hX.mono sub) hr x hm v)


def productGrading (G : Grading C) (H : Twist C h D F k P a) :
    Grading (productModule H) where
  gamma := twistedGamma G F
  smooth U ho s hs :=
    (inducedRule H ho G.gamma (twistedGamma G F) (gammaPure G F)
      (fun V hv _ => G.smooth V hv) s hs).1
  square x := by
    apply LinearMap.ext
    intro z
    let A := twistedGamma G F x
    refine fiberInduction F x (fun t => A (A t) = t) ?_ ?_ z
    · intro u w
      have e : G.gamma x (G.gamma x u) = u := LinearMap.congr_fun (G.square x) u
      simp only [A,gammaPure,e]
    · intro u w hu hw
      rw [map_add,map_add,hu,hw]
  symmetric x s t := by
    change k.h x _ _ = k.h x _ _
    simpa using pairing H x (G.gamma x) (twistedGamma G F x) 1 (gammaPure G F x)
      (fun r u => by rw [one_mul,G.symmetric]) s t
  parallel U ho s hs x hx v := by
    have e := (inducedRule H ho G.gamma (twistedGamma G F) (gammaPure G F)
      (fun V hv _ => G.smooth V hv) s hs).2 x hx v 0 0
      (fun u w => by simp) (fun V hv _ hm r hr => by simp [G.parallel V hv r hr x hm v])
    simp only [LinearMap.zero_apply,zero_add] at e
    exact e
  odd x v := by
    apply LinearMap.ext
    intro z
    let A := twistedGamma G F x
    refine fiberInduction F x (fun t => A (a x v t) = -a x v (A t)) ?_ ?_ z
    · intro u w
      have e : G.gamma x (C.c x v u) = -C.c x v (G.gamma x u) :=
        LinearMap.congr_fun (G.odd x v) u
      simp only [A,gammaPure,H.2.2.1,e,TensorProduct.neg_tmul,map_neg]
    · intro u w hu hw
      simp only [map_add,hu,hw,neg_add]

theorem product : Specs.IndexGeometry.GEO12.C0501.product := by
  intro M g E W T C G h D F k P a H
  exact ⟨productModule H,productGrading G H,rfl,rfl,rfl,rfl⟩

end IndexGeometry.GEO12.C0501
