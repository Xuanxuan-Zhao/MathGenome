import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BottTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantIndex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.BottKoszul
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Oscillator
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.GEO12.Support.BottTrace
open D01_03 Vertical Equivariant Equivariant.Relative LiftBundleGeometry
open scoped _root_.Manifold ContDiff InnerProductSpace
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {r : ℕ}

private lemma moved {U : Manifold} {D : Psi.Summand U}
    (E : ∀ x, D.fiber x →ₗ[ℂ] Fiber r) {x y : U} (h : x = y) (v : D.fiber x) :
    E y (moveFiber D h v) = E x v := by subst y; rfl

theorem trace_pullback : Spec.trace_pullback := by
  rintro V _ _ _ K j t H φ hφ ⟨r,e,U,mu,sm,D,T,a,b,p,
    ⟨f,E,F,R,eqv,fe,ff,vac,covr,ea,eb,core,sym⟩,k,hk,ht⟩
  let : ContMDiffMul K.G.model ∞ K.G := { contMDiff_mul := K.mul }
  let : LieGroup K.G.model ∞ K.G := { contMDiff_inv := K.inv }
  let : ContMDiffMul H.G.model ∞ H.G := { contMDiff_mul := H.mul }
  let : LieGroup H.G.model ∞ H.G := { contMDiff_inv := H.inv }
  let : MulAction H.G U := MulAction.compHom U φ
  let : ContMDiffSMul H.G.model U.model ∞ H.G U := MulAction.contMDiffSMul_compHom hφ
  have base : ∀ (g : H.G) (x : U), g • x = φ g • x := fun _ _ => rfl
  refine ⟨r,e,U,inferInstance,inferInstance,D,T,_,_,ChangeGroup.seam φ hφ base p,
    ⟨f,E,F,R.comp φ,fun g => eqv (φ g),fe,ff,fun g => vac (φ g),fun g => covr (φ g),
      ?_,?_,core,sym⟩,k ∘ φ,ChangeGroup.value φ hφ base (show Value p k from hk),fun g => ht (φ g)⟩
  · intro g x v
    change E x (a.act (φ g) x (moveFiber D _ v)) = _
    rw [ea,moved]
    rfl
  · intro g x v
    change F x (b.act (φ g) x (moveFiber T _ v)) = _
    rw [eb,moved]
    rfl

private lemma mapped (e : OrthonormalBasis (Fin r) ℝ V) (A : V ≃ₗᵢ[ℝ] W) (x y : V) :
    bott (e.map A) (A x) (A y) = bott e x y := by
  change bott e (A.symm (A x)) (A.symm (A y)) = _
  simp

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {U : Manifold}
def cot (f : U ≃ₘ^∞⟮U.model,𝓘(ℝ,V)⟯ V) (x : U) (η : V) : Cotangent U x :=
  (metricDual V η).toLinearMap.comp (mfderiv U.model 𝓘(ℝ,V) f x).toLinearMap

lemma cot_map (f : U ≃ₘ^∞⟮U.model,𝓘(ℝ,V)⟯ V) (A : V ≃ₗᵢ[ℝ] W) (x : U) (η : V) :
    cot (f.trans A.toContinuousLinearEquiv.toDiffeomorph) x (A η) = cot f x η := by
  let L := A.toContinuousLinearEquiv.toContinuousLinearMap
  ext v
  change ⟪A η,mfderiv U.model 𝓘(ℝ,W) (L ∘ f) x v⟫_ℝ =
    ⟪η,mfderiv U.model 𝓘(ℝ,V) f x v⟫_ℝ
  rw [mfderiv_comp x L.hasMFDerivAt.mdifferentiableAt (f.mdifferentiable (by simp) _),
    L.hasMFDerivAt.mfderiv]
  exact A.inner_map_map _ _

theorem trace_isometry : Spec.trace_isometry := by
  rintro V _ _ _ K j t W _ _ _ l A h ⟨r,e,U,mu,sm,D,T,a,b,p,
    ⟨f,E,F,R,eqv,fe,ff,vac,covr,ea,eb,core,sym⟩,k,hk,ht⟩
  refine ⟨r,e.map A,U,mu,sm,D,T,a,b,p,
    ⟨f.trans A.toContinuousLinearEquiv.toDiffeomorph,E,F,R,?_,fe,ff,vac,?_,ea,eb,?_,?_⟩,k,hk,ht⟩
  · intro g x
    change A (f (g • x)) = l g (A (f x))
    rw [eqv,h]
  · intro g v η w
    obtain ⟨x,rfl⟩ := A.surjective v
    obtain ⟨y,rfl⟩ := A.surjective η
    rw [← h,← h,mapped,mapped,covr]
  · change p.K = {x | A (f x) = 0}
    simp [core]
  · intro x d η
    obtain ⟨y,rfl⟩ := A.surjective η
    change Edge p.K x d (cot _ x (A y)) → ∀ v, F x (p.s d x (cot _ x (A y)) v) =
      bott (e.map A) (A (f x)) ((d / ‖A y‖) • A y) (E x v)
    rw [cot_map,A.norm_map,← map_smul,mapped]
    exact sym x d y

namespace Exterior
open TOP05 TOP05.KoszulSpec BottKoszul
open private ket expandFiber eps_ket iota_ket from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Oscillator
variable {r : ℕ}

private lemma kill (x : Space r) : BottKoszul.interior x (ket ∅) = 0 := by
  simp [BottKoszul.interior,_root_.sum_apply,iota_ket]

private lemma unitInterior (i : Fin r) : BottKoszul.interior (unitVec i) = iota i := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [BottKoszul.interior,_root_.sum_apply,_root_.smul_apply]
  simp [unitVec,PiLp.single_apply,ite_smul]

private lemma raise {i : Fin r} {s : Finset (Fin r)} (hi : ∀ x ∈ s, i < x) :
    ContinuousLinearMap.adjoint (BottKoszul.interior (unitVec i)) (ket s) = ket (insert i s) := by
  rw [unitInterior,adj,eps_ket,ite_eq_right (fun h => lt_irrefl _ (hi i h)),sign_low hi,one_smul]

def pull (U : Space r ≃ₗᵢ[ℂ] Space r) : Forms (Space r) ≃ₗ[ℂ] Forms (Space r) :=
  LinearEquiv.piCongrRight fun n => AlternatingMap.domLCongr ℂ ℂ (Fin n) ℂ U.toLinearEquiv

lemma pull_apply (U : Space r ≃ₗᵢ[ℂ] Space r) (a : Forms (Space r)) (n : ℕ)
    (w : Fin n → Space r) : pull U a n (U ∘ w) = a n w := by
  change a n (fun i => U.symm (U (w i))) = _
  simp

lemma pull_contract (U : Space r ≃ₗᵢ[ℂ] Space r) (a : Forms (Space r)) (x : Space r) :
    pull U (contract x a) = contract (U x) (pull U a) := by
  funext n
  ext w
  change a (n+1) (Fin.cons x (fun i => U.symm (w i))) =
    a (n+1) (fun i => U.symm (Matrix.vecCons (U x) w i))
  congr 1
  funext i
  cases i using Fin.cases <;> simp

lemma pull_vacuum (U : Space r ≃ₗᵢ[ℂ] Space r) (F : Forms (Space r) ≃ₗ[ℂ] Fiber r)
    (hc : ∀ x a, BottKoszul.interior x (F a) = F (contract x a)) :
    pull U (F.symm (ket ∅)) = F.symm (ket ∅) := by
  let a := F.symm (ket ∅)
  have zero (n : ℕ) : a (n+1) = 0 := by
    ext w
    have h : contract (w 0) a = 0 := by
      apply F.injective
      rw [← hc,show F a = ket ∅ from F.apply_symm_apply _,kill,map_zero]
    have eq := DFunLike.congr_fun (congrFun h n) (Fin.tail w)
    change a (n+1) (Fin.cons (w 0) (Fin.tail w)) = 0 at eq
    rwa [Fin.cons_self_tail] at eq
  funext n
  ext w
  change a n (fun i => U.symm (w i)) = a n w
  cases n with
  | zero => rw [Subsingleton.elim (fun i => U.symm (w i)) w]
  | succ n => rw [zero]; rfl

private lemma isometric (P : Fiber r ≃ₗ[ℂ] Fiber r) (U : Space r ≃ₗᵢ[ℂ] Space r)
    (fixed : P (ket ∅) = ket ∅)
    (lower : ∀ x v, P (BottKoszul.interior x v) = BottKoszul.interior (U x) (P v))
    (upper : ∀ i v, P (ContinuousLinearMap.adjoint (BottKoszul.interior (unitVec i)) v) =
      ContinuousLinearMap.adjoint (BottKoszul.interior (U (unitVec i))) (P v)) :
    ∀ x y, ⟪P x,P y⟫_ℂ = ⟪x,y⟫_ℂ := by
  have vacuum (s : Finset (Fin r)) : ⟪P (ket ∅),P (ket s)⟫_ℂ = ⟪ket ∅,ket s⟫_ℂ := by
    rw [fixed]
    induction s using Finset.induction_on_min with
    | empty => rw [fixed]
    | insert i t hi _ =>
      rw [← raise hi,upper,ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right,kill,kill,inner_zero_left,inner_zero_left]
  have basis (s : Finset (Fin r)) (y : Fiber r) : ⟪P (ket s),P y⟫_ℂ = ⟪ket s,y⟫_ℂ := by
    induction s using Finset.induction_on_min generalizing y with
    | empty =>
      rw [← expandFiber y,map_sum,inner_sum,inner_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [map_smul,inner_smul_right,inner_smul_right,vacuum]
    | insert i t hi ih =>
      rw [← raise hi,upper,ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_left,← lower,ih]
  intro x y
  rw [← expandFiber x,map_sum,sum_inner,sum_inner]
  exact Finset.sum_congr rfl fun t _ => by rw [map_smul,inner_smul_left,inner_smul_left,basis]

variable (e : OrthonormalBasis (Fin r) ℝ V)

omit [FiniteDimensional ℝ V] in
lemma z_unit (i : Fin r) : z e (e i) 0 = unitVec i := by
  ext j
  simp [z,unitVec,e.repr_self,PiLp.single_apply]
  split <;> simp

def Covers (g : V ≃ₗᵢ[ℝ] V) (P : Fiber r ≃ₗᵢ[ℂ] Fiber r) : Prop :=
  P (EuclideanSpace.single ∅ 1) = EuclideanSpace.single ∅ 1 ∧
  (∀ v η w, P (bott e v η w) = bott e (g v) (g η) (P w)) ∧
  ∀ w, grading r (P w) = P (grading r w)

theorem lift (g : V ≃ₗᵢ[ℝ] V) : ∃ P, Covers e g P := by
  obtain ⟨F,hg,hc,_,h⟩ := comparisonResult r
  obtain ⟨U,hu,hb⟩ := (h e).2 g
  let P := (F.symm.trans (pull U)).trans F
  have pF (a) : P (F a) = F (pull U a) := by simp [P]
  have fixed : P (ket ∅) = ket ∅ := by
    change F (pull U (F.symm (ket ∅))) = _
    rw [pull_vacuum U F hc,F.apply_symm_apply]
  have lower (x v) : P (BottKoszul.interior x v) = BottKoszul.interior (U x) (P v) := by
    obtain ⟨a,rfl⟩ := F.surjective v
    rw [hc,pF,pF,hc,pull_contract]
  have intertwine (v η w) : P (bott e v η w) = bott e (g v) (g η) (P w) := by
    obtain ⟨a,rfl⟩ := F.surjective w
    rw [pF]
    apply F.symm.injective
    funext n
    ext t
    let y := U.symm ∘ t
    have ht : U ∘ y = t := by ext i; simp [y]
    rw [← ht,hb v η a (pull U a) (pull_apply U a)]
    change F.symm (F (pull U _)) n (U ∘ y) = _
    rw [F.symm_apply_apply,pull_apply]
    rfl
  have upper (i : Fin r) (v) : P (ContinuousLinearMap.adjoint (BottKoszul.interior (unitVec i)) v) =
      ContinuousLinearMap.adjoint (BottKoszul.interior (U (unitVec i))) (P v) := by
    have hh := intertwine (e i) 0 v
    rw [formula, formula, ← hu, z_unit, _root_.add_apply,
      _root_.add_apply,map_add,lower] at hh
    exact add_left_cancel hh
  refine ⟨P.isometryOfInner (isometric P U fixed lower upper),fixed,intertwine,?_⟩
  intro w
  change grading r (P w) = P (grading r w)
  obtain ⟨a,rfl⟩ := F.surjective w
  rw [pF,hg,hg,pF]
  apply congrArg F
  funext n
  exact (map_smul (AlternatingMap.domLCongr ℂ ℂ (Fin n) ℂ U.toLinearEquiv)
    ((-1 : ℂ)^n) (a n)).symm


private lemma generate {i : Fin r} {s : Finset (Fin r)} (hi : ∀ x ∈ s, i < x) :
    bott e (e i) 0 (ket s) = ket (insert i s) := by
  rw [formula,z_unit,_root_.add_apply,raise hi,unitInterior,iota_ket,
    ite_eq_right (fun h => lt_irrefl _ (hi i h)),zero_add]

end Exterior

open Relative.Exterior Set
variable {N M : Manifold} {D T : Psi.Summand U} {B C : Psi.Summand N}
  {K : CompactGroup} [MulAction K.G U] [MulAction K.G N] [MulAction K.G M]
  [ContMDiffSMul K.G.model U.model ∞ K.G U] [ContMDiffSMul K.G.model N.model ∞ K.G N]
  [ContMDiffSMul K.G.model M.model ∞ K.G M]
  {a : SummandAction (G := K.G) K.G.model D} {b : SummandAction (G := K.G) K.G.model T}
  {c : SummandAction (G := K.G) K.G.model B} {d : SummandAction (G := K.G) K.G.model C}

abbrev Chart (U N : Manifold) := U ≃ₘ^∞⟮U.model,N.model⟯ N

def Regular (h : Chart U N) (L : ∀ x, D.fiber x ≃ₗ[ℂ] B.fiber (h x)) : Prop :=
  (∀ u v w x, x ∈ D.B.patch u → h x ∈ B.B.patch v →
    ContinuousAt (fun y => incl B v (h y) (L y (proj D u y w))) x) ∧
  ∀ u v w x, h x ∈ B.B.patch u → x ∈ D.B.patch v →
    ContinuousAt (fun y => incl D v y ((L y).symm (proj B u (h y) w))) x

structure Match (h : Chart U N) (a : SummandAction (G := K.G) K.G.model D)
    (c : SummandAction (G := K.G) K.G.model B) where
  L : ∀ x, D.fiber x ≃ₗ[ℂ] B.fiber (h x)
  reg : Regular h L
  eqv : ∀ g x (s : ∀ y, D.fiber y) (t : ∀ y, B.fiber y),
    t (h (g⁻¹ • x)) = L _ (s _) → L x (a.act g x (s _)) = c.act g (h x) (t _)

def parity (r : ℕ) (z : ℂ) := LinearMap.ker
  ((grading r).toLinearMap - z • (LinearMap.id : Fiber r →ₗ[ℂ] Fiber r))

variable {z : ℂ} {E : ∀ x, D.fiber x →ₗ[ℂ] Fiber r} {F : ∀ x, B.fiber x →ₗ[ℂ] Fiber r}

def readFrame (he : frame D E z) (x : U) : D.fiber x ≃ₗ[ℂ] parity r z :=
  LinearEquiv.ofBijective ((E x).codRestrict (parity r z) (by
    intro v
    apply sub_eq_zero.mpr
    exact (show E x v ∈ {w | grading r w = z • w} by
      rw [← (he.1 x).2]; exact ⟨v,rfl⟩))) (by
    refine ⟨fun v w h => (he.1 x).1 (congrArg Subtype.val h),?_⟩
    intro w
    have hw : w.val ∈ Set.range (E x) := by
      rw [(he.1 x).2]
      exact sub_eq_zero.mp w.property
    obtain ⟨v,hv⟩ := hw
    exact ⟨v,Subtype.ext hv⟩)

lemma read_cont (he : frame D E z) (u : U) (w) (x : U) (hx : x ∈ D.B.patch u) :
    ContinuousAt (fun y => readFrame he y (proj D u y w)) x :=
  Topology.IsInducing.subtypeVal.continuousAt_iff.mpr ((he.2.1 u w).continuousAt ((D.B.opened u).mem_nhds hx))

lemma write_cont (he : frame D E z) (u : U) (x : U) (hx : x ∈ D.B.patch u) :
    ContinuousAt (fun y => ((incl D u y).comp (readFrame he y).symm.toLinearMap).toContinuousLinearMap) x := by
  apply continuousAt_clm_apply.mpr
  intro w
  obtain ⟨s,hs,hc⟩ := he.2.2 w.val (sub_eq_zero.mp w.property)
  apply ((hc u).continuousAt ((D.B.opened u).mem_nhds hx)).congr_of_eventuallyEq
  filter_upwards with y
  change incl D u y ((readFrame he y).symm w) = incl D u y (s y)
  have eq : readFrame he y (s y) = w := Subtype.ext (hs y)
  rw [← eq,LinearEquiv.symm_apply_apply]

lemma frameMatch (h : Chart U N) (eqv : ∀ (g : K.G) x, h (g • x) = g • h x)
    (he : frame D E z) (hf : frame B F z)
    (P : Fiber r ≃ₗᵢ[ℂ] Fiber r) (gr : ∀ v, grading r (P v) = P (grading r v))
    (R S : Action K.G (Fiber r)) (inter : ∀ g v, P (R g v) = S g (P v))
    (ea : ∀ g x v, E x (a.act g x v) = R g (E _ v))
    (ec : ∀ g x v, F x (c.act g x v) = S g (F _ v)) :
    ∃ m : Match h a c, ∀ x v, F (h x) (m.L x v) = P (E x v) := by
  let Q : parity r z ≃ₗ[ℂ] parity r z := P.toLinearEquiv.submoduleMap (parity r z) |>.trans
    (LinearEquiv.ofEq _ _ (by
      ext w
      obtain ⟨v,rfl⟩ := P.surjective w
      have aux : P v ∈ Submodule.map P.toLinearEquiv.toLinearMap (parity r z) ↔ v ∈ parity r z :=
        ⟨fun ⟨u,hu,eq⟩ => P.injective eq ▸ hu,fun hv => ⟨v,hv,rfl⟩⟩
      rw [aux]
      change grading r v - z • v = 0 ↔ grading r (P v) - z • P v = 0
      rw [gr,← map_smul,← map_sub,map_eq_zero_iff _ P.injective]))
  let L := fun x => ((readFrame he x).trans Q).trans (readFrame hf (h x)).symm
  have hl (x v) : F (h x) (L x v) = P (E x v) :=
    congrArg Subtype.val ((readFrame hf (h x)).apply_symm_apply (Q (readFrame he x v)))
  refine ⟨⟨L,⟨?_,?_⟩,?_⟩,hl⟩
  · intro u v w x hx hy
    exact ((write_cont hf v _ hy).comp h.contMDiff.continuous.continuousAt).clm_apply
      (Q.toLinearMap.continuous_of_finiteDimensional.continuousAt.comp (read_cont he u w x hx))
  · intro u v w x hx hy
    exact (write_cont he v x hy).clm_apply
      (Q.symm.toLinearMap.continuous_of_finiteDimensional.continuousAt.comp
        ((read_cont hf u w _ hx).comp h.contMDiff.continuous.continuousAt))
  · intro g x s t ht
    apply (hf.1 _).1
    rw [hl,ea,ec,inter,← eqv,ht,hl]

open D01_02
def into (h : Chart U N) : Inclusion U N where
  f := h
  smooth := h.contMDiff
  embedding := h.toHomeomorph.isOpenEmbedding
  regular x := (h.mfderivToContinuousLinearEquiv (by simp) x).bijective

def join (h : Chart U N) (i : Inclusion N M) : Inclusion U M where
  f := i.f ∘ h
  smooth := (show ContMDiff _ _ ∞ i.f from i.smooth).comp h.contMDiff
  embedding := i.embedding.comp (into h).embedding
  regular x := by
    rw [mfderiv_comp x ((show ContMDiff _ _ ∞ i.f from i.smooth).mdifferentiable (by simp) _)
      (h.mdifferentiable (by simp) _)]
    exact (i.regular _).comp ((into h).regular x)

variable {S R : Psi.Summand M} {α : SummandAction (G := K.G) K.G.model S}
  {β : SummandAction (G := K.G) K.G.model R}
  {h : Chart U N} {i : Inclusion N M} {O : Set N}

def along (m : Match h a c) (l : Along i O c α) (ho : IsOpen O) :
    Along (join h i) (h ⁻¹' O) a α where
  f x := (l.f (h x)).comp (m.L x).toLinearMap
  continuous := by
    intro u v w x hx
    let y := h x
    let P (t : N) := ((incl S v (i.f t)).comp ((l.f t).comp (proj B y t))).toContinuousLinearMap
    have cp : ContinuousAt P (h x) := continuousAt_clm_apply.mpr fun b =>
      (l.continuous y v b).continuousAt ((ho.inter ((B.B.opened y).inter
        ((S.B.opened v).preimage i.embedding.continuous))).mem_nhds ⟨hx.1,B.B.covers y,hx.2.2⟩)
    apply ContinuousAt.continuousWithinAt
    apply ((cp.comp h.contMDiff.continuous.continuousAt).clm_apply
      (m.reg.1 u y w x hx.2.1 (B.B.covers y))).congr_of_eventuallyEq
    filter_upwards with t
    change _ = incl S v _ (l.f _ (proj B y _ (incl B y _ (m.L t (proj D u t w)))))
    rw [retract]
    rfl
  equiv := by
    intro g x hx s t ht
    obtain ⟨w,hw⟩ := Generators.sectionAt (into h) (A := B) (fun y => m.L y (s y))
    change l.f (h x) (m.L x (a.act g x (s _))) = _
    rw [m.eqv g x s w (hw _)]
    apply l.equiv g _ hx w t
    intro y hy
    obtain ⟨z,rfl⟩ := h.surjective y
    change _ = l.f _ (w ((into h).f z))
    rw [hw]
    exact ht z hy

lemma push_eval (i : Inclusion N M) (x : N) (ξ : Cotangent N x) (w : Tangent N x) :
    Excision.push i x ξ (mfderiv N.model M.model i.f x w) = ξ w := by
  let L := LinearEquiv.ofBijective (mfderiv N.model M.model i.f x).toLinearMap (i.regular x)
  exact congrArg ξ (L.symm_apply_apply w)

lemma push_nonzero (i : Inclusion U N) (x : U) {ξ : Cotangent U x} (hne : ξ ≠ 0) :
    Excision.push i x ξ ≠ 0 := fun he => hne (by
  ext w
  rw [← push_eval i x ξ w,he]
  rfl)

lemma push_join (h : Chart U N) (i : Inclusion N M) (x : U) (ξ : Cotangent U x) :
    Excision.push (join h i) x ξ = Excision.push i (h x) (Excision.push (into h) x ξ) := by
  ext v
  obtain ⟨w,rfl⟩ := ((join h i).regular x).2 v
  rw [push_eval]
  change ξ w = Excision.push i (h x) _ (mfderiv U.model M.model (i.f ∘ h) x w)
  rw [mfderiv_comp x ((show ContMDiff _ _ ∞ i.f from i.smooth).mdifferentiable (by simp) _)
    (h.mdifferentiable (by simp) _),ContinuousLinearMap.comp_apply]
  erw [push_eval]
  exact (push_eval (into h) x ξ w).symm

variable {p : Seam a b} {q : Seam c d} {s : Seam α β}

def changeBack (m : Match h a c) (u : Extension i q s) (x : U) :=
  (m.L x).symm.toLinearMap.comp (u.back (h x))

lemma back_cont (m : Match h a c) (u : Extension i q s) (v w z) (x : U)
    (hx : h x ∈ u.W) (hv : i.f (h x) ∈ S.B.patch v) (hw : x ∈ D.B.patch w) :
    ContinuousAt (fun t => incl D w t (changeBack m u t (proj S v (i.f (h t)) z))) x := by
  let y := h x
  let P (t : U) := ((incl D w t).comp ((m.L t).symm.toLinearMap.comp (proj B y (h t)))).toContinuousLinearMap
  have cp : ContinuousAt P x := continuousAt_clm_apply.mpr fun b => m.reg.2 y w b x (B.B.covers y) hw
  have cb := (u.continuous v y z).continuousAt ((u.opened.inter
    (((S.B.opened v).preimage i.embedding.continuous).inter (B.B.opened y))).mem_nhds
    ⟨hx,hv,B.B.covers y⟩)
  apply (cp.clm_apply (cb.comp h.contMDiff.continuous.continuousAt)).congr_of_eventuallyEq
  filter_upwards with t
  change _ = incl D w t ((m.L t).symm (proj B y _ (incl B y _ (u.back _ (proj S v _ z)))))
  rw [retract]
  rfl

lemma rebase (eqv : ∀ (g : K.G) x, h (g • x) = g • h x)
    (m : Match h a c) (n : Match h b d) (core : q.K = h '' p.K)
    (sym : ∀ x l ξ, Edge p.K x l ξ → ∀ v,
      q.s l (h x) (Excision.push (into h) x ξ) (m.L x v) = n.L x (p.s l x ξ v))
    (u : Extension i q s) : Nonempty (Extension (join h i) p s) := by
  have ker (x : U) : LinearMap.ker (changeBack m u x) = LinearMap.ker (u.back (h x)) := by
    ext v
    change (m.L x).symm (u.back (h x) v) = 0 ↔ u.back (h x) v = 0
    exact map_eq_zero_iff _ (m.L x).symm.injective
  let J (x : U) := LinearEquiv.ofEq _ _ (ker x)
  refine ⟨{
    W := h ⁻¹' u.W
    opened := u.opened.preimage h.contMDiff.continuous
    stable := ?_
    core := fun x hx => u.core (core.symm ▸ mem_image_of_mem h hx)
    image := by rw [u.image,core,image_image]; rfl
    src := along m u.src u.opened
    dst := along n u.dst u.opened
    back := changeBack m u
    retract := ?_
    continuous := fun v w z x hx => (back_cont m u v w z x hx.1 hx.2.1 hx.2.2).continuousWithinAt
    equiv := ?_
    extra := fun x => u.extra (h x)
    regular := ?_
    intertwine := ?_
    target := ?_
    block := ?_ }⟩
  · intro g x hx
    change h (g • x) ∈ u.W
    rw [eqv]
    exact u.stable g _ hx
  · intro x hx v
    change (m.L x).symm (u.back _ (u.src.f _ (m.L x v))) = v
    rw [u.retract _ hx,LinearEquiv.symm_apply_apply]
  · intro g x hx t f hf
    let w := fun y => u.back y (t (i.f y))
    change (m.L x).symm (u.back (h x) (α.act g _ (t _))) = _
    rw [u.equiv g _ hx t w (fun _ _ => rfl)]
    apply (m.L x).injective
    rw [LinearEquiv.apply_symm_apply]
    symm
    apply m.eqv g x f w
    have hy : h (g⁻¹ • x) ∈ u.W := by rw [eqv]; exact u.stable _ _ hx
    rw [hf _ hy]
    exact ((m.L _).apply_symm_apply _).symm
  · intro v w z
    exact (u.regular v w z).comp h.contMDiff.continuous.continuousOn (fun _ hx => hx)
  · intro g x hx t f hf
    apply u.intertwine g (h x) hx t f
    intro y hy
    obtain ⟨x,rfl⟩ := h.surjective y
    exact hf x hy
  · intro x hx
    exact (u.target (h x) hx).comp ((n.L x).prodCongr (J x)).bijective
  · intro x hx l ξ he v w
    have hedge : Edge q.K (h x) l (Excision.push (into h) x ξ) := by
      refine ⟨he.1,he.2.1.imp_right ?_,he.2.2.imp_right (push_nonzero (into h) x)⟩
      rw [core]
      exact fun hv ⟨y,hy,eq⟩ => hv (h.injective eq ▸ hy)
    rw [push_join]
    have hh := u.block (h x) hx l _ hedge (m.L x v) (J x w)
    rw [sym x l ξ he] at hh
    exact hh

lemma compare (mat : MatrixGroup K) (eqv : ∀ (g : K.G) x, h (g • x) = g • h x)
    (m : Match h a c) (n : Match h b d) (core : q.K = h '' p.K)
    (sym : ∀ x l ξ, Edge p.K x l ξ → ∀ v,
      q.s l (h x) (Excision.push (into h) x ξ) (m.L x v) = n.L x (p.s l x ξ v))
    {k t : K.G → ℂ → ℤ} (hp : Value p k) (hq : Value q t) : k = t := by
  let : ContMDiffMul K.G.model ∞ K.G := { contMDiff_mul := K.mul }
  let : LieGroup K.G.model ∞ K.G := { contMDiff_inv := K.inv }
  obtain ⟨ι,ft,ρ,hc,hm,hi⟩ := mat
  let := secondCountableOfMatrix ρ hc hi
  have hcopy := hq
  obtain ⟨_,_,Y,my,sy,hy,j,hj,_⟩ := hcopy
  obtain ⟨q',path,hs⟩ := smoothApprox cutoff q j hy hj
  obtain ⟨A,Z,ac,az,s,_,⟨u⟩,_⟩ := Relative.Collar.closedPair cutoff splitting ρ hc hm hi hy j hj path hs
  obtain ⟨w,hw,_⟩ := closedValue hy s
  have eq : ∀ (g : K.G) x, (join h j).f (g • x) = g • (join h j).f x := by
    intro g x
    change j.f (h (g • x)) = g • j.f (h x)
    rw [eqv,hj]
  have vp : Value p w := ⟨p,Relative.Path.refl p,Y,my,sy,hy,join h j,eq,A,Z,ac,az,s,
    rebase eqv m n core sym u,hw⟩
  have vq : Value q w := ⟨q,Relative.Path.refl q,Y,my,sy,hy,j,hj,A,Z,ac,az,s,⟨u⟩,hw⟩
  exact (Value.unique ρ hc hm hi hp vp).trans (Value.unique ρ hc hm hi vq hq)

lemma cot_surj (f : Chart U N) (g : N ≃ₘ^∞⟮N.model,𝓘(ℝ,V)⟯ V)
    (u : U ≃ₘ^∞⟮U.model,𝓘(ℝ,V)⟯ V) (hu : g ∘ f = u)
    (x : U) (ξ : Cotangent U x) :
    ∃ η, cot u x η = ξ ∧ Excision.push (into f) x ξ = cot g (f x) η := by
  let L := u.mfderivToContinuousLinearEquiv (by simp) x
  let w : StrongDual ℝ V := (ξ.comp L.symm.toLinearEquiv.toLinearMap).toContinuousLinearMap
  obtain ⟨η,he⟩ := (metricDual V).surjective w
  have hx : cot u x η = ξ := by
    ext v
    change metricDual V η (L v) = ξ v
    rw [he]
    exact congrArg ξ (L.symm_apply_apply v)
  refine ⟨η,hx,?_⟩
  ext v
  obtain ⟨b,rfl⟩ := ((into f).regular x).2 v
  rw [push_eval,← hx]
  change metricDual V η (mfderiv U.model 𝓘(ℝ,V) u x b) =
    metricDual V η (mfderiv N.model 𝓘(ℝ,V) g (f x) (mfderiv U.model N.model f x b))
  apply congrArg (metricDual V η)
  exact (congrArg (fun z : U → V => (mfderiv U.model 𝓘(ℝ,V) z x b : V)) hu.symm).trans
    (DFunLike.congr_fun (mfderiv_comp x (g.mdifferentiable (by simp) (f x))
      (f.mdifferentiable (by simp) x)) b)

namespace Exterior
open private ket expandFiber from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Oscillator

lemma basisChange (e e' : OrthonormalBasis (Fin r) ℝ V) :
    ∃ P : Fiber r ≃ₗᵢ[ℂ] Fiber r, P (ket ∅) = ket ∅ ∧
      (∀ v η w, P (bott e v η w) = bott e' v η (P w)) ∧
      ∀ w, grading r (P w) = P (grading r w) := by
  obtain ⟨P,hp,hi,hg⟩ := lift e (e'.repr.trans e.repr.symm)
  refine ⟨P,hp,?_,hg⟩
  intro v η w
  rw [hi]
  simp only [bott,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]

lemma inter (e e' : OrthonormalBasis (Fin r) ℝ V) (j : K.G →* (V ≃ₗᵢ[ℝ] V))
    (P : Fiber r ≃ₗᵢ[ℂ] Fiber r) (hp : P (ket ∅) = ket ∅)
    (hi : ∀ v η w, P (bott e v η w) = bott e' v η (P w))
    (R S : Action K.G (Fiber r))
    (hr : ∀ g, R g (ket ∅) = ket ∅) (hs : ∀ g, S g (ket ∅) = ket ∅)
    (ar : ∀ g v η w, R g (bott e v η w) = bott e (j g v) (j g η) (R g w))
    (as' : ∀ g v η w, S g (bott e' v η w) = bott e' (j g v) (j g η) (S g w)) :
    ∀ g v, P (R g v) = S g (P v) := by
  intro g v
  have basis (s : Finset (Fin r)) : P (R g (ket s)) = S g (P (ket s)) := by
    induction s using Finset.induction_on_min with
    | empty => rw [hr,hp,hs]
    | insert i s hi' ih => rw [← generate e hi',ar,hi,hi,as',ih]
  rw [← expandFiber v,map_sum,map_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [map_smul,map_smul,map_smul,map_smul,basis]
end Exterior

theorem trace_unique : Spec.trace_unique := by
  rintro V _ _ _ K j t u mat _ ⟨r,e,U,mu,sm,D,T,a,b,p,
    ⟨f,E,F,R,ef,he,hf,vr,ar,ea,eb,kp,sp⟩,k,hk,ht⟩
    ⟨l,e',N,mn,sn,B,C,c,d,q,hq,w,hw,hu⟩
  have eq : r = l := by
    simpa using (Module.finrank_eq_card_basis e.toBasis).symm.trans
      (Module.finrank_eq_card_basis e'.toBasis)
  subst l
  obtain ⟨g,E',F',S,eg,he',hf',vs,as',ec,ed,kq,sq⟩ := hq
  let H := f.trans g.symm
  have gh (x : U) : g (H x) = f x := g.apply_symm_apply _
  have equiv (z : K.G) (x : U) : H (z • x) = z • H x := by
    apply g.injective
    erw [gh,eg,gh,ef]
  obtain ⟨P,hp,hi,hg⟩ := Exterior.basisChange e e'
  have int := Exterior.inter (K := K) e e' j P hp hi R S vr vs ar as'
  obtain ⟨m,hm⟩ := frameMatch (a := a) (c := c) H equiv he he' P hg R S int ea ec
  obtain ⟨n,hn⟩ := frameMatch (a := b) (c := d) H equiv hf hf' P hg R S int eb ed
  have core : q.K = H '' p.K := by
    rw [kp,kq]
    ext y
    obtain ⟨x,rfl⟩ := H.surjective y
    erw [Set.mem_ofPred_eq,gh]
    exact ⟨fun hx => ⟨x,hx,rfl⟩,fun ⟨y,hy,eq⟩ => H.injective eq ▸ hy⟩
  have eqkw : k = w := by
    refine compare mat equiv m n core ?_ hk hw
    intro x l ξ he v
    obtain ⟨η,rfl,hξ⟩ := cot_surj H g f (funext gh) x ξ
    have hedge : Edge q.K (H x) l (cot g (H x) η) := by
      rw [← hξ]
      refine ⟨he.1,he.2.1.imp_right ?_,he.2.2.imp_right (push_nonzero (into H) x)⟩
      rw [core]
      exact fun hv ⟨y,hy,eq⟩ => hv (H.injective eq ▸ hy)
    apply (hf'.1 _).1
    rw [hξ,hn]
    erw [sq _ _ η hedge,sp _ _ η he]
    rw [gh,hm,hi]
  funext z
  rw [← ht,← hu,eqkw]

end IndexGeometry.GEO12.Support.BottTrace
