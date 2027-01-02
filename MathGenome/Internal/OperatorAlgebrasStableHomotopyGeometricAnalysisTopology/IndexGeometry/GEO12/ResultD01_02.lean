import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ForgetBundle
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD01_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD01_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalTriple
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ExcisionGluing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ExcisionClass
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ExcisionKernel

noncomputable section
open Topology Bundle SmoothManifolds.ModelData
open scoped Manifold
namespace IndexGeometry.GEO12.D01_02
open IndexGeometry.TOP05 SymbolSpec BundleKSpec
set_option maxHeartbeats 1000000

variable {U M N : Manifold} {X : Type} [TopologicalSpace X]
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma inverseContinuous (A : X → E ≃ₗ[ℝ] F)
    (h : ∀ v, Continuous (fun x => A x v)) :
    ∀ w, Continuous (fun x => (A x).symm w) := by
  let B := fun x => (A x).toContinuousLinearEquiv
  have c : Continuous (fun x => (B x : E →L[ℝ] F)) := continuous_clm_apply.mpr h
  have d : Continuous (fun x => (B x : E →L[ℝ] F).inverse) :=
    continuous_iff_continuousAt.mpr fun x =>
      (contDiffAt_map_inverse (n := 1) (B x)).continuousAt.comp (f := fun t => (B t : E →L[ℝ] F)) c.continuousAt
  simp only [ContinuousLinearMap.inverse_equiv] at d
  exact continuous_clm_apply.mp d

lemma tests (A : X → E ≃ₗ[ℝ] F) (h : ∀ v, Continuous (fun x => A x v))
    (l : X → F →ₗ[ℝ] ℝ) :
    (∀ v, Continuous (fun x => l x (A x v))) ↔ ∀ w, Continuous (fun x => l x w) := by
  constructor
  · intro c w
    have d : Continuous (fun x => ((l x).comp (A x).toLinearMap).toContinuousLinearMap) :=
      continuous_clm_apply.mpr c
    exact (d.clm_apply (inverseContinuous A h w)).congr fun x =>
      congrArg (l x) ((A x).apply_symm_apply w)
  · intro c v
    have d : Continuous (fun x => (l x).toContinuousLinearMap) := continuous_clm_apply.mpr c
    exact d.clm_apply (h v)
end

abbrev chart (a : M) := trivializationAt (Euclidean M.dim) (TangentSpace M.model) a

def tangentIso (i : Inclusion U M) (x : U) : Tangent U x ≃ₗ[ℝ] Tangent M (i.f x) :=
  LinearEquiv.ofBijective (mfderiv U.model M.model i.f x).toLinearMap (i.regular x)

def fiberLift (C : SymbolSpec.Model M) (i : Inclusion U M) (x : U) :
    Cotangent U x ≃ₗ[ℝ] C.V.Fiber (i.f x) :=
  (tangentIso i x).symm.dualMap.trans (C.dual _).symm

lemma transportedTests (C : SymbolSpec.Model M) (i : Inclusion U M) (a : U) (b : M)
    (x : C(X,U)) (hx : ∀ t, x t ∈ (chart a).baseSet)
    (hy : ∀ t, i.f (x t) ∈ (chart b).baseSet)
    (hz : ∀ t, i.f (x t) ∈ C.patch b) (v : ∀ t, Cotangent U (x t)) :
    Continuous (fun t => lift C i ⟨x t,v t⟩) ↔
      ∀ w, Continuous (fun t => v t ((chart a).symm (x t) w)) := by
  let y : C(X,M) := ⟨i.f ∘ x,i.embedding.continuous.comp x.continuous⟩
  let R t := (Trivialization.continuousLinearEquivAt ℝ (chart b) (y t) (hy t)).toLinearEquiv
  let L t := (Trivialization.continuousLinearEquivAt ℝ (chart a) (x t) (hx t)).symm.toLinearEquiv
  let A t := ((C.frame b (y t)).equivFun.symm).trans (R t)
  let B t := ((L t).trans (tangentIso i (x t))).trans (R t)
  let l t := ((C.dual _ (fiberLift C i (x t) (v t))).comp (R t).symm.toLinearMap)
  have ca (j : Fin M.dim) : Continuous (fun t => R t (C.frame b (y t) j)) := by
    have c := (C.regular b j).continuousOn.comp_continuous y.continuous hz
    exact ((chart b).continuousOn.comp_continuous c (fun t =>
      (chart b).mem_source.mpr (hy t))).snd
  have ha (w : Fin M.dim → ℝ) : Continuous (fun t => A t w) := by
    apply (continuous_finsetSum Finset.univ (fun j _ => (ca j).const_smul (w j))).congr
    intro t
    simp only [A,LinearEquiv.trans_apply,Module.Basis.equivFun_symm_apply,map_sum,map_smul,Pi.smul_apply]
  have hb (w : Euclidean U.dim) : Continuous (fun t => B t w) := by
    have c := (chart a).continuousOn_symm.comp_continuous
      (x.continuous.prodMk (continuous_const (y := w))) (fun t => ⟨hx t,Set.mem_univ _⟩)
    have d := (ContMDiff.continuous_tangentMap i.smooth (by simp)).comp c
    exact ((chart b).continuousOn.comp_continuous d (fun t =>
      (chart b).mem_source.mpr (hy t))).snd
  have law (t : X) (w : Tangent M (y t)) :
      l t (R t w) = C.dual _ (fiberLift C i (x t) (v t)) w :=
    congrArg (C.dual _ (fiberLift C i (x t) (v t))) ((R t).symm_apply_apply _)
  rw [show (fun t => lift C i ⟨x t,v t⟩) =
    (fun t => C.V.point (y t) (fiberLift C i (x t) (v t))) from rfl,
    C.topology b X y hz]
  refine Iff.trans ?_ ((tests A ha l).trans ((tests B hb l).symm.trans ?_))
  · constructor
    · intro c w
      apply (continuous_finsetSum Finset.univ (fun j _ => (c j).const_smul (w j))).congr
      intro t
      unfold A
      rw [LinearEquiv.trans_apply,law,Module.Basis.equivFun_symm_apply,map_sum]
      simp only [map_smul,Pi.smul_apply]
      rfl
    · intro c j
      apply (c (Pi.single j 1)).congr
      intro t
      unfold A
      rw [LinearEquiv.trans_apply,law,Module.Basis.equivFun_symm_apply]
      simp [Pi.single_apply]; rfl
  · apply forall_congr'
    intro w
    apply iff_of_eq
    apply congrArg Continuous
    funext t
    change l t (R t (tangentIso i (x t) (L t w))) = _
    rw [law]
    unfold fiberLift
    rw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    exact congrArg (v t) ((tangentIso i (x t)).symm_apply_apply (L t w))


lemma injective_lift (C : SymbolSpec.Model M) (i : Inclusion U M) :
    Function.Injective (lift C i) := by
  rintro ⟨x,v⟩ ⟨y,w⟩ h
  have e : i.f x = i.f y := congrArg C.V.proj h
  obtain rfl := i.embedding.injective e
  have g : fiberLift C i x v = fiberLift C i x w := by
    change C.V.point (i.f x) (fiberLift C i x v) = C.V.point (i.f x) (fiberLift C i x w) at h
    unfold PlaneBundle.point at h
    have h' := eq_of_heq (Sigma.mk.inj h).2
    exact eq_of_heq (TotalSpace.mk.inj h').2
  rw [(fiberLift C i x).injective g]

lemma range_lift (C : SymbolSpec.Model M) (i : Inclusion U M) :
    Set.range (lift C i) = C.V.proj ⁻¹' Set.range i.f := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.1,rfl⟩
  · obtain ⟨n,⟨⟨y,hy⟩,w⟩⟩ := p
    subst n
    rintro ⟨x,hx⟩
    change i.f x = y at hx
    subst y
    obtain ⟨v,rfl⟩ := (fiberLift C i x).surjective w
    exact ⟨⟨x,v⟩,rfl⟩

def good (C : SymbolSpec.Model M) (i : Inclusion U M) (x : U) :=
  i.f ⁻¹' ((chart (i.f x)).baseSet ∩ C.patch (i.f x))

lemma good_nhds (C : SymbolSpec.Model M) (i : Inclusion U M) (x : U) :
    good C i x ∈ 𝓝 x :=
  (IsOpen.preimage i.embedding.continuous
    ((chart (i.f x)).open_baseSet.inter (C.opened _))).mem_nhds
      ⟨mem_baseSet_trivializationAt _ _ _, C.covers _⟩

lemma transfer (C : SymbolSpec.Model M) (i : Inclusion U M)
    (D : SymbolSpec.Model N) (j : Inclusion U N)
    (hc : Continuous C.V.proj)
    [TopologicalSpace (Covectors U)] (h : Continuous (lift C i)) :
    Continuous (lift D j) := by
  have hp : Continuous (fun p : Covectors U => p.1) :=
    i.embedding.isEmbedding.continuous_iff.mpr (hc.comp h)
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let a := p.1
  let W := (chart a).baseSet ∩ good C i a ∩ good D j a
  let L : Set (Covectors U) := (fun p : Covectors U => p.1) ⁻¹' W
  have hw : W ∈ 𝓝 a := Filter.inter_mem (Filter.inter_mem
    ((chart a).open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _))
      (good_nhds C i a)) (good_nhds D j a)
  apply ContinuousOn.continuousAt (s := L) _ (hp.continuousAt.preimage_mem_nhds hw)
  rw [continuousOn_iff_continuous_domRestrict]
  let x : C(L,U) := ⟨fun t => t.val.1,hp.comp continuous_subtype_val⟩
  have hx : ∀ t, x t ∈ (chart a).baseSet := fun t => t.property.1.1
  exact (transportedTests D j a (j.f a) x hx (fun t => t.property.2.1)
    (fun t => t.property.2.2) (fun t => t.val.2)).mpr
    ((transportedTests C i a (i.f a) x hx (fun t => t.property.1.2.1)
      (fun t => t.property.1.2.2) (fun t => t.val.2)).mp (h.comp continuous_subtype_val))

theorem commonTopology (C : SymbolSpec.Model M) (i : Inclusion U M)
    [T2Space C.V.Total] [LocallyCompactSpace C.V.Total]
    (hc : ∀ {N : Manifold} (D : SymbolSpec.Model N), Continuous D.V.proj) :
    ∃ (_ : TopologicalSpace (Covectors U)) (_ : T2Space (Covectors U))
      (_ : LocallyCompactSpace (Covectors U)), ∀ {N : Manifold} (D : SymbolSpec.Model N)
      (j : Inclusion U N), IsOpenEmbedding (lift D j) := by
  let _ := TopologicalSpace.induced (lift C i) inferInstance
  have h : IsOpenEmbedding (lift C i) :=
    ⟨⟨⟨rfl⟩,injective_lift C i⟩,by rw [range_lift]; exact i.embedding.isOpen_range.preimage (hc C)⟩
  refine ⟨_,h.isEmbedding.t2Space,h.locallyCompactSpace,?_⟩
  intro N D j
  refine ⟨⟨⟨le_antisymm ?_ ?_⟩,injective_lift D j⟩,?_⟩
  · exact continuous_iff_le_induced.mp (transfer C i D j (hc C) h.continuous)
  · let _ := TopologicalSpace.induced (lift D j) inferInstance
    exact continuous_iff_le_induced.mp (transfer D j C i (hc D) continuous_induced_dom)
  · rw [range_lift]
    exact j.embedding.isOpen_range.preimage (hc D)

open RelativeKSpec
section Descent
variable {C : SymbolSpec.Model M}
lemma ambientExists (hm : Closed M) (C : SymbolSpec.Model M)
    :
    Nonempty (Ambient M C) := by
  obtain ⟨ht,hl,hc,h,j,_,_,hj,d,e,t,hinf,hint,hp,ha,hd⟩ := Support.SymbolTriples.comparison hm C
  obtain ⟨ind,hai,hval⟩ := D01_01.prove_analytic hm C
  let k := t.trans e.symm.toEquiv
  have hk (a b : Classes (A C)) : k (add a b) = k a + k b := by
    change e.symm (t (add a b)) = e.symm (t a) + e.symm (t b)
    rw [ha,map_add]
  obtain ⟨I,hI⟩ := D01_01.transportIndex k hk ind hai
  refine ⟨⟨h,j,hj,d,e,t,hinf,hint,hp,ha,hd,I,?_⟩⟩
  intro D T m P σ ep hp
  obtain ⟨ex,val⟩ := hval ep hp
  refine ⟨ex,?_⟩
  intro a hσ
  change D01_01.HasIndex m P (I (k (RelativeKSpec.mk a)))
  rw [hI]
  exact val a hσ

end Descent

section
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [LocallyCompactSpace Y] [T2Space Y] [LocallyCompactSpace Z] [T2Space Z]
    {j : Y → Z} {e f : compactSupport 0 Y →+ compactSupport 0 Z}

lemma ExtendsByZero.unique (h : ExtendsByZero j e) (k : ExtendsByZero j f)
    : e = f := by
  obtain ⟨c,p,hc,hc',hp,he⟩ := h
  obtain ⟨d,q,hd,hd',hq,hf⟩ := k
  have eq : c = d := by
    apply ContinuousMap.ext
    intro x
    by_cases hx : x ∈ Set.range (fun y => (↑(j y) : OnePoint Z))
    · obtain ⟨y,rfl⟩ := hx
      exact (hc y).trans (hd y).symm
    · exact (hc' x hx).trans (hd' x hx).symm
  subst d
  obtain rfl := (BundleGroup.pull c).unique hp hq
  exact AddMonoidHom.ext fun z => Subtype.ext ((he z).trans (hf z).symm)

lemma extensionExists (hj : IsOpenEmbedding j) :
    ∃ e, ExtendsByZero j e := by
  obtain ⟨c,p,e,h⟩ := TOP05.Support.extension j hj
  exact ⟨e,c,p,h⟩
end

def Agreement (I : FamilyIndex) : Prop :=
  ∀ {U : Manifold} [TopologicalSpace (Covectors U)] [T2Space (Covectors U)]
    [LocallyCompactSpace (Covectors U)] {M N : Manifold} (hm : Closed M) (hn : Closed N)
    (C : SymbolSpec.Model M) (D : SymbolSpec.Model N) (i : Inclusion U M) (j : Inclusion U N),
    let B := I M hm C
    let R := I N hn D
    letI := B.haus
    letI := B.localCompact
    letI := R.haus
    letI := R.localCompact
    IsOpenEmbedding (lift C i) → IsOpenEmbedding (lift D j) →
    ∀ e f, ExtendsByZero (lift C i) e → ExtendsByZero (lift D j) f →
    ∀ a, B.index (e a) = R.index (f a)

theorem excision_of_agreement (I : FamilyIndex) (ag : Agreement I)
    : excision := by
  refine ⟨I,?_⟩
  rintro U ⟨M,hm,⟨i⟩⟩
  obtain ⟨C⟩ := Support.SymbolTriples.models M hm
  let B := I M hm C
  let _ := B.haus
  let _ := B.localCompact
  obtain ⟨top,t2,loc,h⟩ := commonTopology C i (fun D => Transport.proj_cont D.V)
  obtain ⟨e,he⟩ := extensionExists (h C i)
  refine ⟨top,t2,loc,B.index.comp e,?_⟩
  intro N hn D j R
  let _ := R.haus
  let _ := R.localCompact
  obtain ⟨f,hf⟩ := extensionExists (h D j)
  exact ⟨h D j,f,hf,ag hn hm D C j i (h D j) (h C i) f e hf he⟩

/-! Transfer between two cutoff operators on smooth sections.
The transfer maps are restriction, multiplication by a common cutoff,
and extension. Their composites are multiplication by the cutoff squared.
The missing part vanishes on the kernel and lies in the range on the target. -/
namespace Transfer
variable {E F G H : Type} [AddCommGroup E] [AddCommGroup F]
  [AddCommGroup G] [AddCommGroup H] [Module ℂ E] [Module ℂ F] [Module ℂ G] [Module ℂ H]
  {P : E →ₗ[ℂ] F} {Q : G →ₗ[ℂ] H}

structure Map (P : E →ₗ[ℂ] F) (Q : G →ₗ[ℂ] H) where
  src : E →ₗ[ℂ] G
  dst : F →ₗ[ℂ] H
  commutes : ∀ u, Q (src u) = dst (P u)

namespace Map
variable (a : Map P Q) (b : Map Q P)

def kerMap : LinearMap.ker P →ₗ[ℂ] LinearMap.ker Q :=
  (a.src.comp (LinearMap.ker P).subtype).codRestrict _ fun u => by
    change Q (a.src u.val) = 0
    rw [a.commutes,show P u.val = 0 from u.property,map_zero]

def cokerMap : (F ⧸ LinearMap.range P) →ₗ[ℂ] (H ⧸ LinearMap.range Q) :=
  (LinearMap.range P).liftQ ((LinearMap.range Q).mkQ.comp a.dst) (by
    rintro _ ⟨u,rfl⟩
    change (LinearMap.range Q).mkQ (a.dst (P u)) = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨_,a.commutes u⟩)

lemma defect {u : E} (hu : P u = 0) : P (u - b.src (a.src u)) = 0 := by
  rw [map_sub,b.commutes,a.commutes,hu,map_zero,map_zero,sub_zero]

structure Exterior (a : Map P Q) (b : Map Q P) : Prop where
  left : ∀ u, P u = 0 → b.src (a.src u) = u
  right : ∀ v, v - b.dst (a.dst v) ∈ LinearMap.range P

lemma ker_left (k : Exterior a b) : Function.LeftInverse b.kerMap a.kerMap := by
  intro u
  exact Subtype.ext (k.left u.val u.property)

lemma coker_left (k : Exterior a b) : Function.LeftInverse b.cokerMap a.cokerMap := by
  intro v
  obtain ⟨w,rfl⟩ := (LinearMap.range P).mkQ_surjective v
  change (LinearMap.range P).mkQ (b.dst (a.dst w)) = (LinearMap.range P).mkQ w
  symm
  rw [← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact k.right w

theorem index_eq (k : Exterior a b) (l : Exterior b a) : P.index = Q.index := by
  let g := LinearEquiv.ofBijective a.kerMap
    ⟨(ker_left a b k).injective,(ker_left b a l).surjective⟩
  let h := LinearEquiv.ofBijective a.cokerMap
    ⟨(coker_left a b k).injective,(coker_left b a l).surjective⟩
  rw [LinearMap.index_eq_finrank_sub,LinearMap.index_eq_finrank_sub,g.finrank_eq,h.finrank_eq]
end Map
end Transfer

open scoped unitInterval
open BundleGroup Transport
open GluingSpec Excision.Comparison.Framing
section
variable {C : SymbolSpec.Model M} (B : Ambient M C)
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
variable [T2Space C.V.Total] [LocallyCompactSpace C.V.Total] [CompactSpace (Ball C)]

open LocalTripleSpec
variable {V : Set M} {j : Y → C.V.Total} {z : compactSupport 0 Y}
  (a : Arrangement C V (B.radial ∘ j) z)

def seamOfArrangement : Seam C a.E (LocalTripleSpec.trivial M a.n) where
  e p := a.seam.e ⟨p.val,Or.inl p.property⟩
  cont := by
    intro T _ b v hv
    let u : C(S C,edge C a.K) := ⟨fun p => ⟨p.val,Or.inl p.property⟩,
      continuous_subtype_val.subtype_mk _⟩
    exact a.seam.cont (u.comp b) v hv
  back := by
    intro T _ b v hv
    let u : C(S C,edge C a.K) := ⟨fun p => ⟨p.val,Or.inl p.property⟩,
      continuous_subtype_val.subtype_mk _⟩
    exact a.seam.back (u.comp b) v hv

def arrangementId :
    Identification (single (a.E.pullback (πd C))) (single a.G)
      (ContinuousMap.id _) (a.H.comp (endpoint _ 1)) where
  e := a.transport.e
  cont := by
    intro T _ b v hv
    exact a.transport.cont b _ ((pull_cont a.E (πd C) b b.continuous _).mp hv)
  back := by
    intro T _ b v hv
    exact (pull_cont a.E (πd C) b b.continuous _).mpr (a.transport.back b _ hv)

theorem Ambient.arrangementClass (hm : Closed M)
    {e : compactSupport 0 Y →+ compactSupport 0 C.V.Total} (he : ExtendsByZero j e) :
    ∃ t, SymbolSpec.Represents C a.E (LocalTripleSpec.trivial M a.n) t
      (seamOfArrangement B a) ∧ B.t (RelativeKSpec.mk t) = B.e (e z) := by
  obtain ⟨k,hi,hj,ho,hz⟩ := Excision.Comparison.pulledClass B hm he z a.G a.n a.class_eq
  have hk : k (pairSpace (A C) B.closed).point ∈ a.W := hi.symm ▸ a.infinity
  have h0 : k.comp (collapse (A C) B.closed) = a.H.comp (endpoint _ 0) := by
    apply ContinuousMap.ext
    intro p
    by_cases h : p ∈ Set.range (B.radial ∘ j)
    · obtain ⟨y,rfl⟩ := h
      exact (hj y).trans (a.inside y).symm
    exact (ho p h).trans (a.outside p h).symm
  have h : ∀ p ∈ A C, ∀ s, a.H (p,s) ∈ a.W :=
    fun p hp => a.collar p (Or.inl hp)
  have hf : Set.MapsTo (k.comp (collapse (A C) B.closed)) (A C) a.W := by
    rw [h0]
    exact fun p hp => h p hp 0
  have hg : Set.MapsTo (a.H.comp (endpoint _ 1)) (A C) a.W := fun p hp => h p hp 1
  let u := frameTriple a.frame (alongPull (pullId a.G k) (collapse (A C) B.closed)) hf
  let t := frameTriple a.frame (arrangementId B a) hg
  have hu : B.t (RelativeKSpec.mk u) = B.e (e z) :=
    (B.descent _ _).mpr ⟨_,a.n,Excision.Comparison.Framing.descends a.frame B.closed k hk hf,hz⟩
  have rel : Rel u t := Excision.Comparison.Framing.homotopy a.frame _ hf _ hg a.H h h0 rfl
  have eq : RelativeKSpec.mk u = RelativeKSpec.mk t :=
    Quotient.sound (s := tripleSetoid (A C)) rel
  refine ⟨t,?_,by rw [← eq]; exact hu⟩
  refine ⟨pullId a.E (πd C),⟨fun _ => LinearEquiv.refl _ _,?_,?_⟩,?_⟩
  · intro T _ b v hv
    exact (trivialGood a.n _ ((πd C).comp b).continuous _).mpr
      ((trivialGood a.n b b.continuous _).mp hv)
  · intro T _ b v hv
    exact (trivialGood a.n b b.continuous _).mpr
      ((trivialGood a.n _ ((πd C).comp b).continuous _).mp hv)
  · intro p v
    exact (a.represents ⟨p.val,Or.inl p.property⟩ v).symm

theorem Ambient.smoothedClass (hm : Closed M)
    {e : compactSupport 0 Y →+ compactSupport 0 C.V.Total} (he : ExtendsByZero j e)
    {u : Seam C a.E (LocalTripleSpec.trivial M a.n)}
    (H : PathIso C a.E (LocalTripleSpec.trivial M a.n))
    (h : Ends C H (seamOfArrangement B a) u)
    {t : Triple (A C)} (ht : SymbolSpec.Represents C a.E (LocalTripleSpec.trivial M a.n) t u) :
    B.e.symm (B.t (RelativeKSpec.mk t)) = e z := by
  obtain ⟨w,hw,eq⟩ := B.arrangementClass a hm he
  have r := Support.SymbolTriples.path C hw ht H h
  have er : RelativeKSpec.mk w = RelativeKSpec.mk t :=
    Quotient.sound (s := tripleSetoid (A C)) r
  rw [← er,eq,AddEquiv.symm_apply_apply]
end

section Localization
open LocalTripleSpec Psi
variable {C : SymbolSpec.Model M} (B : Ambient M C)
  [T2Space C.V.Total] [LocallyCompactSpace C.V.Total] [CompactSpace (Ball C)]
  [TopologicalSpace (Covectors U)] [T2Space (Covectors U)] [LocallyCompactSpace (Covectors U)]

omit [T2Space C.V.Total] [LocallyCompactSpace C.V.Total] [CompactSpace (Ball C)]
  [TopologicalSpace (Covectors U)] [T2Space (Covectors U)] [LocallyCompactSpace (Covectors U)] in
lemma Ambient.range_diskLift (hm : Closed M) (i : Inclusion U M) :
    Set.range (B.radial ∘ lift C i) = (A C)ᶜ ∩ πd C ⁻¹' Set.range i.f := by
  have foot (p : C.V.Total) : πd C (B.radial p) = C.V.proj p := by
    change C.V.proj (B.radial p).val = _
    rw [B.formula]
    rfl
  rw [← (Excision.Comparison.radialOpen B hm).2]
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨⟨_,rfl⟩,show πd C (B.radial (lift C i q)) ∈ Set.range i.f by
      rw [foot]; exact ⟨q.1,rfl⟩⟩
  · rintro ⟨⟨v,rfl⟩,hv⟩
    change πd C (B.radial v) ∈ Set.range i.f at hv
    rw [foot] at hv
    obtain ⟨w,rfl⟩ := (show v ∈ Set.range (lift C i) by rw [range_lift]; exact hv)
    exact ⟨w,rfl⟩

structure Localized (V : Set M) (z : compactSupport 0 C.V.Total) where
  E : SymbolSpec.B M
  n : ℕ
  D : Psi.Summand M
  T : Psi.Summand M
  l : Coordinates E D
  r : Coordinates (LocalTripleSpec.trivial M n) T
  op : D.Op T
  sym : D.Symb T
  seam : Seam C E (LocalTripleSpec.trivial M n)
  represents : ∃ t, SymbolSpec.Represents C E (LocalTripleSpec.trivial M n) t seam ∧
    B.e.symm (B.t (RelativeKSpec.mk t)) = z
  boundary : ∀ p : S C, ∀ v, sym (πs C p) (C.dual _ (C.V.vector p.val.val)) (l.iso _ v) =
    r.iso _ (seam.e p v)
  principal : Psi.Summand.Principal 0 op sym
  elliptic : ∀ x ξ, ξ ≠ 0 → Function.Bijective (sym x ξ)
  L : Set M
  compact : IsCompact L
  inside : L ⊆ V
  b : ∀ x, D.fiber x →ₗ[ℂ] T.fiber x
  invertible : ∀ x ∉ L, Function.Bijective (b x)
  mult : D.Op T
  multiply : ∀ s x, (mult s).val.val x = (b x (D.project x (s.val.val x))).val
  remainder : D.Op T
  decomposition : ∀ s x, (op s).val.val x = (mult s).val.val x - (remainder s).val.val x
  supported : ∀ s, sectionSupport (remainder s).val ⊆ L ∧
    (Disjoint (sectionSupport s.val) L → remainder s = 0)

/- Keep the relative homotopy and the actual kernel along with the first symbol. -/
omit [T2Space C.V.Total] [LocallyCompactSpace C.V.Total] [CompactSpace (Ball C)] in
theorem Ambient.first (hm : Closed M) (i : Inclusion U M)
    (hi : IsOpenEmbedding (lift C i)) (z : compactSupport 0 (Covectors U)) :
    Nonempty (Excision.First B i z) := by
  obtain ⟨a,D,T,l,r,sym,b,P,H,h0,hs,hb,hinv,hhom,hmul,hpr,hdiff,hout,hf,hg,
      L,R,Q,hL,hK,hV,hQ,hd,hr⟩ :=
    LocalTriple.realize hm C (Set.range i.f) i.embedding.isOpen_range _
      ((Excision.Comparison.radialOpen B hm).1.comp hi) (B.range_diskLift hm i) z
  exact ⟨a,D,T,l,r,sym,b,P,H,h0,hs,hb,hinv,hhom,hmul,hpr,hdiff,hout,hf,hg,
    L,R,Q,hL,hK,hV,hQ,hd,hr⟩

def Ambient.fromFirst (hm : Closed M) {i : Inclusion U M}
    {e : compactSupport 0 (Covectors U) →+ compactSupport 0 C.V.Total}
    (he : ExtendsByZero (lift C i) e) {z : compactSupport 0 (Covectors U)}
    (w : Excision.First B i z) : Localized B (Set.range i.f) (e z) := by
  let a := w.a
  let l := w.l
  let r := w.r
  let H := w.H
  let b := w.b
  let ι : C(S C × I,edge C a.K × I) :=
    ⟨fun p => (⟨p.1.val,Or.inl p.1.property⟩,p.2),
      (continuous_fst.subtype_val.subtype_mk _).prodMk continuous_snd⟩
  let J : PathIso C a.E (LocalTripleSpec.trivial M a.n) :=
    ⟨fun p => H.e (ι p), by intro Z _ q v hv; exact H.cont (ι.comp q) v hv,
      by intro Z _ q v hv; exact H.back (ι.comp q) v hv⟩
  let u : Seam C a.E (LocalTripleSpec.trivial M a.n) :=
    ⟨fun p => J.e (p,1), by intro Z _ q v hv; exact J.cont ((endpoint _ 1).comp q) v hv,
      by intro Z _ q v hv; exact J.back ((endpoint _ 1).comp q) v hv⟩
  have ends : Ends C J (seamOfArrangement B a) u :=
    ⟨fun p => w.start ⟨p.val,Or.inl p.property⟩,fun _ => rfl⟩
  have ht := Support.SymbolTriples.realize C u
  refine ⟨a.E,a.n,w.S,w.T,l,r,w.Q,w.sym,u,⟨_,ht,B.smoothedClass a hm he J ends ht⟩,
    w.boundary,w.leading,w.elliptic,w.L,w.compact,w.inside,b,?_,w.P,w.multiply,w.A,
    w.decomposition,w.supported⟩
  intro x hx
  let p := Support.SymbolTriples.zero C x
  have hp : πd C p ∈ a.Kᶜ := fun h => hx (interior_subset (w.core h))
  let eq := ((l.iso x).symm.trans (H.e (⟨p,Or.inr hp⟩,1))).trans (r.iso x)
  have hev : ⇑(b x) = ⇑eq := by
    funext u
    obtain ⟨v,rfl⟩ := (l.iso x).surjective u
    exact (w.exterior p hp v).trans (congrArg (fun z => r.iso x (H.e (⟨p,Or.inr hp⟩,1) z))
      ((l.iso x).symm_apply_apply v).symm)
  rw [hev]
  exact eq.bijective

theorem Ambient.localize (hm : Closed M) (i : Inclusion U M)
    (hi : IsOpenEmbedding (lift C i))
    {e : compactSupport 0 (Covectors U) →+ compactSupport 0 C.V.Total}
    (he : ExtendsByZero (lift C i) e) (z : compactSupport 0 (Covectors U))
    :
    Nonempty (Localized B (Set.range i.f) (e z)) := by
  obtain ⟨w⟩ := B.first hm i hi z
  exact ⟨B.fromFirst hm he w⟩
end Localization

namespace Localized
open Psi LocalTripleSpec
variable {C : SymbolSpec.Model M} {B : Ambient M C}
  [T2Space C.V.Total] [LocallyCompactSpace C.V.Total]
  {V : Set M} {z : compactSupport 0 C.V.Total} (q : Localized B V z)

def value {D : Psi.Summand M} (s : D.sections) (x : M) : D.fiber x :=
  D.project x (s.val.val x)

lemma value_eq {D : Psi.Summand M} (s : D.sections) (x : M) :
    (value s x).val = s.val.val x := by
  change D.p x (s.val.val x) = _
  rw [← D.point]
  exact congrArg (fun u : D.B.sections => u.val x) (sub_eq_zero.mp s.property)

lemma outside (s : q.D.sections) (x : M) (hx : x ∉ q.L) :
    value (q.op s) x = q.b x (value s x) := by
  apply Subtype.ext
  rw [value_eq,q.decomposition,q.multiply]
  have h : (q.remainder s).val.val x = 0 :=
    by_contra fun h => hx ((q.supported s).1 (subset_closure h))
  rw [h,sub_zero]
  rfl

theorem kernel_support {s : q.D.sections} (h : q.op s = 0) :
    sectionSupport s.val ⊆ q.L := by
  apply closure_minimal _ q.compact.isClosed
  intro x hx
  by_contra hn
  have he : value s x = 0 := (q.invertible x hn).1 (by
    rw [← q.outside s x hn,h,map_zero]
    exact map_zero (q.T.project x))
  exact hx ((value_eq s x).symm.trans (congrArg Subtype.val he))

lemma exterior_action (s : q.D.sections) (hs : Disjoint (sectionSupport s.val) q.L) (x : M) :
    value (q.op s) x = q.b x (value s x) := by
  apply Subtype.ext
  rw [value_eq,q.decomposition,q.multiply,(q.supported s).2 hs]
  exact sub_zero _

open Support.SymbolTriples.Perturb Support.SymbolTriples.Base

def read {E : SymbolSpec.B M} {D : Psi.Summand M} (c : Coordinates E D)
    (s : D.sections) (x : M) := c.chart x (s.val.val x)

lemma read_smooth {E : SymbolSpec.B M} {D : Psi.Summand M} (c : Coordinates E D)
    (s : D.sections) : Sm (read c s) := by
  apply contMDiff_pi_module_iff.mpr
  intro i x
  have hv (j) : ScalarOn M (D.B.patch x) (fun y => D.B.coord x y (s.val.val y) j) :=
    ContMDiffOn.mono (s.val.property x j) (fun _ h => ⟨trivial,h⟩)
  let p (y : M) := (LinearMap.proj i).comp
    ((c.chart y).toLinearMap.comp (D.B.coord x y).symm.toLinearMap)
  have hh := Forget.Proof.smoothEval _ hv p (fun v => c.regular x v i)
  apply (hh.contMDiffAt ((D.B.opened x).mem_nhds (D.B.covers x))).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro y
  exact congrArg (fun w => c.chart y w i) ((D.B.coord x y).symm_apply_apply _).symm

def constant {E : SymbolSpec.B M} {D : Psi.Summand M} (c : Coordinates E D) (v : Vec c.P) :
    D.sections := D.proj ⟨fun x => (c.chart x).symm v,fun a i =>
      ContMDiffOn.mono (c.inverse a v i) Set.inter_subset_right⟩

def matrix (x : M) : Mat q.l.P q.r.P :=
  ((q.r.chart x).toLinearMap.comp ((q.T.fiber x).subtype.comp
    ((q.b x).comp ((q.D.project x).comp (q.l.chart x).symm.toLinearMap)))).toContinuousLinearMap

lemma smooth_matrix : Sm q.matrix := by
  apply assemble
  intro v i
  have h := contMDiff_pi_module_iff.mp (read_smooth q.r (q.mult (constant q.l v))) i
  apply (contMDiffOn_univ.mpr h).congr
  intro x _
  unfold read
  rw [q.multiply]
  have e : (constant q.l v).val.val x = q.D.p x ((q.l.chart x).symm v) :=
    q.D.point _ _
  rw [e]
  have eq : q.D.project x (q.D.p x ((q.l.chart x).symm v)) =
      q.D.project x ((q.l.chart x).symm v) := Subtype.ext (q.D.idem _ _)
  rw [eq]
  rfl


def encode {E : SymbolSpec.B M} {D : Psi.Summand M} (c : Coordinates E D)
    (x : M) : D.fiber x →ₗ[ℂ] Vec c.P :=
  (c.chart x).toLinearMap.comp (D.fiber x).subtype

def decode {E : SymbolSpec.B M} {D : Psi.Summand M} (c : Coordinates E D)
    (x : M) : Vec c.P →ₗ[ℂ] D.fiber x :=
  (D.project x).comp (c.chart x).symm.toLinearMap

lemma decode_encode {E : SymbolSpec.B M} {D : Psi.Summand M} (c : Coordinates E D)
    (x : M) (v : D.fiber x) : decode c x (encode c x v) = v := by
  change D.project x ((c.chart x).symm (c.chart x v.val)) = v
  rw [LinearEquiv.symm_apply_apply]
  exact Subtype.ext (sub_eq_zero.mp v.property)

lemma encode_decode {E : SymbolSpec.B M} {D : Psi.Summand M} (c : Coordinates E D)
    (x : M) (v : Vec c.P) : encode c x (decode c x v) = proj c.P x v := by
  have e := c.proj x ((c.chart x).symm v)
  rw [LinearEquiv.apply_symm_apply] at e
  change encode c x (D.project x ((c.chart x).symm v)) = _
  rw [← e]
  exact c.incl x _

lemma matrix_encode (x : M) (v : q.D.fiber x) :
    q.matrix x (encode q.l x v) = encode q.r x (q.b x v) := by
  change encode q.r x (q.b x (decode q.l x (encode q.l x v))) = _
  rw [decode_encode]

lemma encode_read {E : SymbolSpec.B M} {D : Psi.Summand M} (c : Coordinates E D)
    (x : M) (s : D.sections) : encode c x (value s x) = read c s x :=
  congrArg (c.chart x) (value_eq s x)

open scoped ContDiff
lemma smoothSolution (s : q.T.sections) (v : ∀ x, q.D.fiber x)
    (eq : ∀ x, q.b x (v x) = value s x)
    (hv : ∀ x ∈ q.L, ∀ᶠ y in 𝓝 x, v y = 0) :
    Sm (fun y => encode q.l y (v y)) := by
  intro x
  by_cases hx : x ∈ q.L
  · apply (contMDiffAt_const (c := (0 : Vec q.l.P))).congr_of_eventuallyEq
    filter_upwards [hv x hx] with y hy
    rw [hy,map_zero]
  let inv := LinearEquiv.ofBijective (q.b x) (q.invertible x hx)
  let R : Mat q.r.P q.l.P :=
    ((encode q.l x).comp (inv.symm.toLinearMap.comp (decode q.r x))).toContinuousLinearMap
  let T : Mat q.l.P q.r.P →ₗ[ℝ] Mat q.l.P q.l.P := {
    toFun t := R.comp t
    map_add' := by intro t r; ext w : 1; exact map_add R (t w) (r w)
    map_smul' := by intro k t; ext w : 1; exact map_smul (R.restrictScalars ℝ) k (t w) }
  let K : M → Mat q.l.P q.l.P := fun y => 1 - proj q.l.P y + T (q.matrix y)
  have ck : Sm K := (contMDiff_const.sub (smooth_proj q.l.P)).add
    (T.toContinuousLinearMap.contMDiff.comp q.smooth_matrix)
  have kx : K x = 1 := by
    ext w : 1
    change w - proj q.l.P x w + encode q.l x
      (inv.symm (decode q.r x (encode q.r x (inv (decode q.l x w))))) = w
    rw [decode_encode,LinearEquiv.symm_apply_apply,encode_decode,sub_add_cancel]
  have ci : ContDiffAt ℝ ∞ Ring.inverse (K x) := by
    rw [kx]
    exact contDiffAt_ringInverse ℝ (1 : (Mat q.l.P q.l.P)ˣ)
  let J : Mat q.l.P q.l.P →ₗ[ℝ] (Vec q.l.P →L[ℝ] Vec q.l.P) := {
    toFun t := t.restrictScalars ℝ
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have cg : Sm (fun y => R (read q.r s y)) :=
    (R.restrictScalars ℝ).contMDiff.comp (read_smooth q.r s)
  have cc := (J.toContinuousLinearMap.contMDiff.contMDiffAt.comp x
    (ci.comp_contMDiffAt (ck x))).clm_apply (cg x)
  apply cc.congr_of_eventuallyEq
  filter_upwards [ck.continuous.continuousAt.eventually
    (Units.isOpen.eventually_mem (show IsUnit (K x) by rw [kx]; exact isUnit_one))] with y hy
  let w := encode q.l y (v y)
  have e : K y w = R (read q.r s y) := by
    change w - proj q.l.P y w + R (q.matrix y w) = _
    unfold w
    rw [← encode_decode,decode_encode,sub_self,zero_add,matrix_encode,eq,encode_read]
  change w = Ring.inverse (K y) (R (read q.r s y))
  rw [← e]
  exact congrArg (fun m : Mat q.l.P q.l.P => m w) (Ring.inverse_mul_cancel _ hy).symm

theorem exteriorPreimage (s : q.T.sections) (hs : Disjoint (sectionSupport s.val) q.L) :
    ∃ u, q.op u = s ∧ Disjoint (sectionSupport u.val) q.L := by
  classical
  let v (x : M) : q.D.fiber x := if h : x ∈ q.L then 0 else
    (LinearEquiv.ofBijective (q.b x) (q.invertible x h)).symm (value s x)
  have hz (x : M) (hx : x ∉ sectionSupport s.val) : value s x = 0 := by
    apply Subtype.ext
    rw [value_eq]
    exact by_contra fun h => hx (subset_closure h)
  have he (x : M) : q.b x (v x) = value s x := by
    by_cases h : x ∈ q.L
    · rw [show v x = 0 from dite_eq_left h,map_zero,hz x (fun h' => Set.disjoint_left.mp hs h' h)]
    · exact (congrArg (q.b x) (dite_eq_right h)).trans
        ((LinearEquiv.ofBijective (q.b x) (q.invertible x h)).apply_symm_apply _)
  have hn (x : M) (hx : x ∉ sectionSupport s.val) : v x = 0 := by
    by_cases h : x ∈ q.L
    · exact dite_eq_left h
    exact (q.invertible x h).1 (by rw [he,hz x hx,map_zero])
  have hc : IsClosed (sectionSupport s.val) := isClosed_closure
  have hv (x : M) (hx : x ∈ q.L) : ∀ᶠ y in 𝓝 x, v y = 0 :=
    Filter.mem_of_superset (hc.isOpen_compl.mem_nhds
      (show x ∈ (sectionSupport s.val)ᶜ from fun h => Set.disjoint_left.mp hs h hx)) hn
  have sm := q.smoothSolution s v he hv
  have sec : q.D.B.SectionOn Set.univ (fun x => (v x).val) := by
    intro a i
    let p (x : M) := (LinearMap.proj i).comp
      ((q.D.B.coord a x).toLinearMap.comp (q.l.chart x).symm.toLinearMap)
    have h := Forget.Proof.smoothEval (fun x => encode q.l x (v x))
      (fun j => (contMDiffOn_univ.mpr (contMDiff_pi_module_iff.mp sm j)).mono
        (Set.subset_univ (q.D.B.patch a))) p (fun w => q.l.inverse a w i)
    apply (h.mono Set.inter_subset_right).congr
    intro x _
    exact congrArg (fun w => q.D.B.coord a x w i)
      ((q.l.chart x).symm_apply_apply (v x).val).symm
  let u := q.D.proj ⟨fun x => (v x).val,sec⟩
  have hu (x : M) : u.val.val x = (v x).val :=
    (q.D.point _ x).trans (sub_eq_zero.mp (v x).property)
  have hd : Disjoint (sectionSupport u.val) q.L := by
    apply hs.mono_left
    apply closure_minimal _ hc
    intro x hx
    by_contra h
    exact hx ((hu x).trans (congrArg Subtype.val (hn x h)))
  refine ⟨u,Subtype.ext (Subtype.ext (funext fun x => ?_)),hd⟩
  have hux : value u x = v x := Subtype.ext ((value_eq u x).trans (hu x))
  rw [← value_eq, q.exterior_action u hd,hux,he,value_eq]

def linear : q.D.sections →ₗ[ℂ] q.T.sections := q.op

open Transfer
set_option backward.isDefEq.respectTransparency false
variable {D : SymbolSpec.Model N} {R : Ambient N D}
  [T2Space D.V.Total] [LocallyCompactSpace D.V.Total]
  {W : Set N} {w : compactSupport 0 D.V.Total} (p : Localized R W w)

abbrev To := Transfer.Map (E := q.D.sections) (F := q.T.sections)
  (G := p.D.sections) (H := p.T.sections) q.linear p.linear

def smoothIndex : ℤ :=
  LinearMap.index (R := ℂ) (M := q.D.sections) (N := q.T.sections) q.linear

/-- Only agreement near the two compact regions is needed for the composites. -/
structure Near (a : q.To p) (b : p.To q) : Prop where
  src : ∀ u, Disjoint (sectionSupport (u - b.src (a.src u)).val) q.L
  dst : ∀ v, Disjoint (sectionSupport (v - b.dst (a.dst v)).val) q.L

lemma exterior (a : q.To p) (b : p.To q)
    (h : Near q p a b) : Transfer.Map.Exterior a b := by
  constructor
  · intro u hu
    have hk : q.linear (u - b.src (a.src u)) = 0 := Transfer.Map.defect a b hu
    have hs := q.kernel_support hk
    symm
    apply sub_eq_zero.mp
    apply Subtype.ext
    apply Subtype.ext
    funext x
    by_contra hx
    have hx' : x ∈ sectionSupport (u - b.src (a.src u)).val := subset_closure hx
    exact Set.disjoint_left.mp (h.src u) hx' (hs hx')
  · intro v
    obtain ⟨u,hu,_⟩ := q.exteriorPreimage _ (h.dst v)
    exact ⟨u,hu⟩

theorem compare (a : q.To p) (b : p.To q)
    (h : Near q p a b) (k : Near p q b a) : q.smoothIndex = p.smoothIndex :=
  Transfer.Map.index_eq a b (q.exterior p a b h) (p.exterior q b a k)

end Localized
end IndexGeometry.GEO12.D01_02
namespace IndexGeometry.GEO12.D01_02.Density
open IndexGeometry.GEO12.Geometry MeasureTheory Set Sobolev
open scoped ContDiff ENNReal
variable {M : Manifold}
local instance baseMeas (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

def ofMetric (g : RiemannianMetric M) : PositiveDensity M where
  value := volumeDensity g
  positive x b := Real.sqrt_pos.mpr (Transport.Native.gramPositive g x b).det_pos
  change x b c := by
    have h (u : Frame M x) : gram g x u = LinearMap.BilinForm.toMatrix u (g.g x) := by
      ext i j
      exact (LinearMap.BilinForm.toMatrix_apply u (g.g x) i j).symm
    have he : (b.toMatrix c).transpose * gram g x b * b.toMatrix c = gram g x c :=
      by rw [h,h,LinearMap.BilinForm.toMatrix_mul_basis_toMatrix]
    unfold volumeDensity
    rw [← he,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,mul_right_comm,← sq,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  smooth U ho b hb := by
    intro x hx
    have ht : ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞ (fun y => (gram g y (b y)).det) x := by
      simp only [Matrix.det_apply']
      exact ContMDiffAt.sum fun σ _ => contMDiffAt_const.mul (ContMDiffAt.prod fun i _ =>
        (g.smooth U ho _ _ (hb (σ i)) (hb i)).contMDiffAt (ho.mem_nhds hx))
    exact ((Real.contDiffAt_sqrt (n := ∞)
      (Transport.Native.gramPositive g x (b x)).det_pos.ne').contMDiffAt.comp x ht).contMDiffWithinAt

lemma preimageOn {A B : Type} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] {f : A → B}
    {s : Set A} {t : Set B} (hf : ContinuousOn f s) (hs : MeasurableSet s)
    (ht : MeasurableSet t) : MeasurableSet (f ⁻¹' t ∩ s) := by
  have h := (MeasurableEmbedding.subtype_coe hs).measurableSet_image'
    (ht.preimage (continuousOn_iff_continuous_domRestrict.mp hf).measurable)
  simpa only [domRestrict_eq,preimage_comp, image_preimage_eq_inter_range, Subtype.range_coe] using h

/-- Glue by assigning the new chart priority on its whole domain.
The induction invariant includes every test chart meeting the finite union. -/
lemma patch [CompactSpace M] (V : M → Set M) (ho : ∀ a, IsOpen (V a)) (hc : ∀ a, a ∈ V a)
    (ν : M → Measure M)
    (agree : ∀ a b s, MeasurableSet s → s ⊆ V a → s ⊆ V b → ν a s = ν b s) :
    ∃ μ : Measure M, ∀ a s, MeasurableSet s → s ⊆ V a → μ s = ν a s := by
  classical
  have step (t : Finset M) : ∃ μ : Measure M, ∀ a s, MeasurableSet s → s ⊆ V a →
      s ⊆ ⋃ b ∈ t, V b → μ s = ν a s := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨0,fun a s _ _ h => ?_⟩
      have he : s = ∅ := by simpa using h
      simp [he]
    | @insert b t _ ih =>
      obtain ⟨μ,hμ⟩ := ih
      refine ⟨(ν b).restrict (V b) + μ.restrict (V b)ᶜ,?_⟩
      intro a s hs ha h
      have hb := (ho b).measurableSet
      have ht : s \ V b ⊆ ⋃ c ∈ t, V c := by
        simp only [Finset.set_biUnion_insert] at h
        exact fun x hx => (h hx.1).resolve_left hx.2
      rw [Measure.add_apply,Measure.restrict_apply hs,Measure.restrict_apply hs,
        agree b a _ (hs.inter hb) inter_subset_right (inter_subset_left.trans ha),
        ← sdiff_eq,hμ a _ (hs.diff hb) (sdiff_subset.trans ha) ht,measure_inter_add_sdiff _ hb]
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover V ho (fun x _ => mem_iUnion.mpr ⟨x,hc x⟩)
  obtain ⟨μ,hμ⟩ := step t
  exact ⟨μ,fun a s hs ha => hμ a s hs ha ((subset_univ _).trans ht)⟩

variable (d : PositiveDensity M)
def weight (a : M) (y : Sobolev.X M) :=
  ENNReal.ofReal (rho d a ((Sobolev.chart a).symm y))

def localMeasure (a : M) : Measure M :=
  Measure.map (Sobolev.chart a).symm
    ((volume.restrict (Sobolev.chart a).target).withDensity (weight d a))

variable (ho : ∀ a : M, IsOpen (Sobolev.chart a).target)
include ho

omit ho in
lemma imageSet (a : M) (s : Set M) (hs : s ⊆ (Sobolev.chart a).source) :
    (Sobolev.chart a).symm ⁻¹' s ∩ (Sobolev.chart a).target = Sobolev.chart a '' s := by
  ext y
  constructor
  · exact fun h => ⟨_,h.1,(Sobolev.chart a).right_inv h.2⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨show (Sobolev.chart a).symm (Sobolev.chart a x) ∈ s by
      rw [(Sobolev.chart a).left_inv (hs hx)]; exact hx,(Sobolev.chart a).map_source (hs hx)⟩

lemma measurableImage (a : M) (s : Set M) (hs : MeasurableSet s)
    (ha : s ⊆ (Sobolev.chart a).source) : MeasurableSet (Sobolev.chart a '' s) := by
  rw [← imageSet a s ha]
  exact preimageOn (continuousOn_extChartAt_symm a) (ho a).measurableSet hs

lemma local_apply (a : M) (s : Set M) (hs : MeasurableSet s)
    (ha : s ⊆ (Sobolev.chart a).source) :
    localMeasure d a s = ∫⁻ y in Sobolev.chart a '' s, weight d a y := by
  let c := Sobolev.chart a
  let μ := (volume.restrict c.target).withDensity (weight d a)
  have hm := (ho a).measurableSet
  have hm' : AEMeasurable c.symm μ :=
    ((continuousOn_extChartAt_symm a).aemeasurable hm).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hv : ∀ᵐ y ∂μ, y ∈ c.target :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hm)
  have eq : c.symm ⁻¹' s =ᵐ[μ] Sobolev.chart a '' s := by
    rw [← imageSet a s ha]
    filter_upwards [hv] with y hy
    exact propext ⟨fun h => ⟨h,hy⟩,fun h => h.1⟩
  have ht := measurableImage ho a s hs ha
  unfold localMeasure
  rw [Measure.map_apply_of_aemeasurable hm' hs,measure_congr eq,
    withDensity_apply _ ht,Measure.restrict_restrict_of_subset ((Sobolev.chart a).mapsTo.mono_left ha).image_subset]

lemma existsMeasure [CompactSpace M]
    (change : ∀ {a b x : M}, x ∈ (Sobolev.chart a).source → x ∈ (Sobolev.chart b).source →
      rho d b x = rho d a x * |(tangentCoordChange M.model b a x).toLinearMap.det|) :
    Nonempty (DensityMeasure d) := by
  have agree (a b : M) (s : Set M) (hs : MeasurableSet s)
      (ha : s ⊆ (Sobolev.chart a).source) (hb : s ⊆ (Sobolev.chart b).source) :
      localMeasure d a s = localMeasure d b s := by
    rw [local_apply d ho a s hs ha,local_apply d ho b s hs hb]
    let f := Sobolev.chart a ∘ (Sobolev.chart b).symm
    let D := fun y => tangentCoordChange M.model b a ((Sobolev.chart b).symm y)
    have eq (x) (hx : x ∈ s) : f (Sobolev.chart b x) = Sobolev.chart a x :=
      congrArg (Sobolev.chart a) ((Sobolev.chart b).left_inv (hb hx))
    have he : Sobolev.chart a '' s = f '' (Sobolev.chart b '' s) := by
      rw [image_image]
      exact image_congr (fun x hx => (eq x hx).symm)
    have inj : InjOn f (Sobolev.chart b '' s) := by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
      rw [eq x hx,eq y hy] at h
      exact congrArg _ ((Sobolev.chart a).injOn (ha hx) (ha hy) h)
    have der : ∀ y ∈ Sobolev.chart b '' s, HasFDerivWithinAt f (D y) (Sobolev.chart b '' s) y := by
      rintro _ ⟨x,hx,rfl⟩
      dsimp only [D]
      rw [(Sobolev.chart b).left_inv (hb hx)]
      have hr := Filter.mem_of_superset ((ho b).mem_nhds ((Sobolev.chart b).map_source (hb hx)))
        (extChartAt_target_subset_range (I := M.model) b)
      exact ((hasFDerivWithinAt_tangentCoordChange (I := M.model)
        (x := b) (y := a) (z := x) ⟨hb hx,ha hx⟩).hasFDerivAt hr).hasFDerivWithinAt
    have hme := measurableImage ho b s hs hb
    rw [he,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hme der inj]
    apply setLIntegral_congr_fun hme
    rintro _ ⟨x,hx,rfl⟩
    dsimp only [weight,D]
    rw [eq x hx,(Sobolev.chart b).left_inv (hb hx),(Sobolev.chart a).left_inv (ha hx),
      change (ha hx) (hb hx),mul_comm (rho _ _ _),ENNReal.ofReal_mul (abs_nonneg _)]
  obtain ⟨μ,hμ⟩ := patch (fun a : M => (Sobolev.chart a).source)
    (fun a => isOpen_extChartAt_source a) (fun a => mem_extChartAt_source a)
    (localMeasure d) agree
  refine ⟨μ,fun a => Measure.ext fun s hs => ?_⟩
  let c := Sobolev.chart a
  have hc : MeasurableSet c.source := (isOpen_extChartAt_source a).measurableSet
  have hm := preimageOn (continuousOn_extChartAt a) hc hs
  have eq : c '' (c ⁻¹' s ∩ c.source) = s ∩ c.target := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx.1,c.map_source hx.2⟩
    · intro hy
      exact ⟨_,⟨show c (c.symm y) ∈ s by rw [c.right_inv hy.2]; exact hy.1,
        c.map_target hy.2⟩,c.right_inv hy.2⟩
  rw [Measure.map_apply_of_aemeasurable ((continuousOn_extChartAt a).aemeasurable hc) hs,
    Measure.restrict_apply' hc,hμ a _ hm inter_subset_right,local_apply d ho a _ hm inter_subset_right,
    withDensity_apply _ hs,Measure.restrict_restrict hs]
  exact congrArg (fun t => ∫⁻ y in t, weight d a y) eq
end IndexGeometry.GEO12.D01_02.Density
namespace IndexGeometry.GEO12.D01_02
open ExpandedFA.Fredholm
section
variable {E F X Y : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- A dense smooth model computes the index if preimages of its elements
under the completed map are smooth. -/
theorem indexOfDenseModel (P : E →ₗ[ℂ] F) (L : X →L[ℂ] Y) (hf : IsFredholm L)
    (i : E →ₗ[ℂ] X) (j : F →ₗ[ℂ] Y)
    (hi : Function.Injective i) (hj : Function.Injective j) (hd : DenseRange j)
    (comm : ∀ u, j (P u) = L (i u))
    (pre : ∀ x v, L x = j v → ∃ u, i u = x) :
    P.index = fredholmIndex L hf := by
  let a : LinearMap.ker P →ₗ[ℂ] L.ker :=
    (i.comp (LinearMap.ker P).subtype).codRestrict _ fun u => by
      change L (i u.val) = 0
      rw [← comm,show P u.val = 0 from u.property,map_zero]
  have ba : Function.Bijective a := by
    refine ⟨fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h)),?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨u,rfl⟩ := pre x 0 (by rw [map_zero]; exact hx)
    exact ⟨⟨u,hj ((comm u).trans ((show L (i u) = 0 from hx).trans (map_zero j).symm))⟩,rfl⟩
  let b := L.range.mkQ.comp j
  have ker : LinearMap.ker b = LinearMap.range P := by
    ext v
    change L.range.mkQ (j v) = 0 ↔ _
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨u,rfl⟩ := pre x v hx
      exact ⟨u,hj ((comm u).trans hx)⟩
    · rintro ⟨u,rfl⟩
      exact ⟨i u,(comm u).symm⟩
  have hd' : DenseRange b :=
    L.range.mkQ_surjective.denseRange.comp hd L.range.continuous_mkQ
  have : IsClosed (L.range : Set Y) := hf.1
  have : FiniteDimensional ℂ (Y ⧸ L.range) := hf.2.2
  have sur : Function.Surjective b := by
    intro y
    change y ∈ (LinearMap.range b : Set (Y ⧸ L.range))
    rw [← (LinearMap.range b).closed_of_finiteDimensional.closure_eq]
    exact hd' y
  rw [LinearMap.index_eq_finrank_sub,(LinearEquiv.ofBijective a ba).finrank_eq,← ker,
    (b.quotKerEquivOfSurjective sur).finrank_eq]
  rfl
end

open IndexGeometry.TOP05 RelativeKSpec SymbolSpec BundleKSpec
open D01_01 D01_01.Compression D01_01.Radial D01_01.Multiplication
open RadialSeams (ambient extend)
open LocalTripleSpec (Coordinates)
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {d : PositiveDensity M} {ν : Sobolev.DensityMeasure d}
  {E F : SymbolSpec.B M} {P : SymbolSpec.Summand E} {Q : SymbolSpec.Summand F}

namespace Completion
open Psi C01_04

lemma compose {D T V : SmoothBundle M ℂ} (hm : Closed M)
    {A : Action D T} {B : Action T V} {σ : Psi.Symbol D T} {τ : Psi.Symbol T V}
    (ha : PrincipalSymbol 0 A σ) (hb : PrincipalSymbol 0 B τ) :
    PrincipalSymbol 0 (B.comp A) (fun x ξ => (τ x ξ).comp (σ x ξ)) := by
  have h := LocalCalculus.composition hm ha hb
  rwa [add_zero] at h

lemma principalId (hm : Closed M) (D : SmoothBundle M ℂ) :
    PrincipalSymbol 0 (LinearMap.id : Action D D) (fun _ _ => LinearMap.id) := by
  have h : Forget.Regular D D (fun _ => LinearMap.id) :=
    fun a b v i => ContMDiffOn.mono (D.transition b a v i) (fun _ hx => ⟨hx.2,hx.1⟩)
  have eq : act _ h = LinearMap.id := LinearMap.ext fun _ => Subtype.ext rfl
  rw [← eq]
  exact principal _ hm h

lemma smoothAtZero {D : SmoothBundle M ℂ} (hm : Closed M)
    {U : Sobolev.Partition D Set.univ} (X : Sobolev.Scale.Model d U 0)
    {A : Action D D} {L : X.V →L[ℂ] X.V} (ha : Elliptic 0 A)
    (hl : ExtendsAction ν X X A L) (x : X.V) (v : D.sections)
    (hv : Sobolev.Scale.Regular ν v.val (X.e.symm (L x)).val) :
    ∃ u : D.sections, Sobolev.Scale.Regular ν u.val (X.e.symm x).val := by
  have aux : ∀ (Y : Sobolev.Scale.Model d U (0 + 0)) (K : Y.V →L[ℂ] X.V),
      ExtendsAction ν Y X A K → ∀ y, Sobolev.Scale.Regular ν v.val (X.e.symm (K y)).val →
        ∃ u : D.sections, Sobolev.Scale.Regular ν u.val (Y.e.symm y).val :=
    fun _ _ hk y hy => D01_01.smoothPreimage hm ha hk y v hy
  rw [add_zero] at aux
  exact aux X L hl x hv

variable (X : Space ν P) (Y : Space ν Q)

/-- Complete an inverse on the projection ranges by the identity on
the complementary summand, then use ordinary elliptic regularity. -/
lemma regular (hm : Closed M)
    {A : Action (ambient P) (ambient Q)} {σ : Psi.Symbol (ambient P) (ambient Q)}
    {L : X.model.V →L[ℂ] Y.model.V} (ha : PrincipalSymbol 0 A σ)
    (hl : ExtendsAction ν X.model Y.model A L)
    (hinv : X.projection.InvertibleSymbol Y.projection σ)
    (x : X.Fixed) (v : (ambient Q).sections)
    (hv : Sobolev.Scale.Regular ν v.val
      (Y.model.e.symm ((X.projection.compress Y.projection L x).val)).val) :
    ∃ u : (ambient P).sections, Sobolev.Scale.Regular ν u.val (X.model.e.symm x.val).val := by
  obtain ⟨τ,hτ,left,_⟩ := hinv
  obtain ⟨B,hb⟩ := Quantize.quantize hm hτ
  obtain ⟨K,hk⟩ := realizeAction hm ν Y.model X.model hb
  let p := act _ (regularProj P)
  let q := act _ (regularProj Q)
  have hp := principal _ hm (regularProj P)
  have hq := principal _ hm (regularProj Q)
  let R := B.comp (q.comp A)
  have hR : PrincipalSymbol 0 R (fun y ξ => (τ y ξ).comp
      ((matrixProj Q y).comp (σ y ξ))) := compose hm (compose hm ha hq) hb
  have hz : PrincipalSymbol 0 (p - R) (fun _ _ => 0) := by
    apply LocalTriple.principalSub hm hp hR
    intro y ξ hn
    have e := left y ξ hn
    rw [X.symbol,Y.symbol] at e
    exact (sub_eq_zero.mpr e.symm).symm
  have he : Elliptic 0 ((LinearMap.id : Action (ambient P) (ambient P)) - (p - R)) := by
    refine ⟨fun _ _ => LinearMap.id,LocalTriple.principalSub hm (principalId hm _) hz
      (fun _ _ _ => (sub_zero _).symm),fun _ _ _ => Function.bijective_id⟩
  let Z := K.comp (Y.projection.op.comp L)
  have hZ : ExtendsAction ν X.model X.model R Z :=
    fun s y hy => hk _ _ (Y.extendsProj _ _ (hl s y hy))
  have ext : ExtendsAction ν X.model X.model (LinearMap.id - (p - R))
      (ContinuousLinearMap.id ℂ _ - (X.projection.op - Z)) :=
    Quantize.extensionSub hm ν X.model X.model (fun _ _ h => h)
      (Quantize.extensionSub hm ν X.model X.model X.extendsProj hZ)
  apply smoothAtZero hm X.model he ext x.val (B v)
  have hx : X.projection.op x.val = x.val := sub_eq_zero.mp x.property
  change Sobolev.Scale.Regular ν _ (X.model.e.symm (x.val - (X.projection.op x.val - Z x.val))).val
  rw [hx,sub_sub_cancel]
  exact hk _ _ hv

lemma coordinates (hm : Closed M) :
    ∃ i, SmoothCoordinates ν X.model i := by
  obtain ⟨Z⟩ := Sobolev.Scale.model_exists (d := d) hm X.partition (-0)
  obtain ⟨p⟩ := dualData hm ν (partitionMetric X.partition) X.model Z
  exact ⟨_,p.hj⟩

end Completion

namespace Completion
open Psi C01_04

/-- Smooth section space presented as the range of a smooth projection
in the coordinate bundle used by D01.01. -/
structure Split (P : SymbolSpec.Summand E) (S : Type) [AddCommGroup S] [Module ℂ S] where
  inc : S →ₗ[ℂ] (ambient P).sections
  ret : (ambient P).sections →ₗ[ℂ] S
  left : ∀ u, ret (inc u) = u
  right : ∀ f, inc (ret f) = act _ (regularProj P) f

variable {S T : Type} [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    (r : Split P S) (t : Split Q T)
    (X : Space ν P) (Y : Space ν Q)

/-- Smooth sections inject densely into the Hilbert projection range.
A smooth vector belonging to that range comes from a summand section. -/
lemma splitCoordinates {i : (ambient P).sections →ₗ[ℂ] X.model.V}
    (hi : SmoothCoordinates ν X.model i) :
    ∃ g : S →ₗ[ℂ] X.Fixed, Function.Injective g ∧ DenseRange g ∧
      (∀ u, (g u).val = i (r.inc u)) ∧
      ∀ f, g (r.ret f) = X.projection.retract (i f) := by
  have eq (f) : i (r.inc (r.ret f)) = X.projection.op (i f) := by
    rw [r.right]
    exact (hi.2.2 _ _).mp (X.extendsProj _ _ ((hi.2.2 f _).mpr rfl))
  let g := X.projection.retract.toLinearMap.comp (i.comp r.inc)
  have val (u) : (g u).val = i (r.inc u) := by
    change X.projection.op (i (r.inc u)) = _
    rw [← eq,r.left]
  have proj (f) : g (r.ret f) = X.projection.retract (i f) :=
    Subtype.ext ((val _).trans (eq f))
  refine ⟨g,?_,?_,val,proj⟩
  · intro u v h
    exact (show Function.LeftInverse r.ret r.inc from r.left).injective
      (hi.1 ((val u).symm.trans ((congrArg Subtype.val h).trans (val v))))
  · have sur : Function.Surjective X.projection.retract :=
      fun x => ⟨x.val,X.projection.retract_val x⟩
    apply (sur.denseRange.comp hi.2.1 X.projection.retract.continuous).mono
    rintro _ ⟨f,rfl⟩
    exact ⟨_,proj f⟩

lemma value (hm : Closed M) (A : S →ₗ[ℂ] T)
    {σ : Psi.Symbol (ambient P) (ambient Q)}
    (ha : PrincipalSymbol 0 (t.inc.comp (A.comp r.ret)) σ)
    (hinv : X.projection.InvertibleSymbol Y.projection σ) :
    X.projection.HasValue Y.projection σ A.index := by
  obtain ⟨i,hi⟩ := coordinates X hm
  obtain ⟨j,hj⟩ := coordinates Y hm
  obtain ⟨g,gi,_,gv,gr⟩ := splitCoordinates r X hi
  obtain ⟨h,hi',hd,hv,hr⟩ := splitCoordinates t Y hj
  obtain ⟨L,hL⟩ := realizeAction hm ν X.model Y.model ha
  have hR : Realization ν X.model Y.model σ L := ⟨_,ha,hL⟩
  have hf := X.projection.fredholm_of_inverse Y.projection hm hinv hR
  refine ⟨L,hR,hf,(indexOfDenseModel A _ hf g h gi hi' hd ?_ ?_).symm⟩
  · intro u
    have eq := (hj.2.2 _ _).mp (hL _ _ ((hi.2.2 (r.inc u) _).mpr rfl))
    simp only [LinearMap.comp_apply,r.left] at eq
    change h (A u) = Y.projection.retract (L (g u).val)
    rw [gv,← eq,← hr,t.left]
  · intro x v hx
    have he := (hj.2.2 (t.inc v) _).mpr
      ((hv v).symm.trans (congrArg Subtype.val hx.symm))
    obtain ⟨u,hu⟩ := regular X Y hm ha hL hinv x (t.inc v) he
    exact ⟨r.ret u,(gr u).trans (by rw [(hi.2.2 _ _).mp hu,X.projection.retract_val])⟩
end Completion

namespace Completion
variable {D : Psi.Summand M} (c : Coordinates E D)

def coords : SmoothSplitSymbol.Coordinates D.B :=
  ⟨c.P.n,fun x => (c.chart x).toLinearMap,fun x => (c.chart x).symm.toLinearMap,
    c.regular,c.inverse,fun x v => (c.chart x).symm_apply_apply v⟩

lemma forward : Forget.Regular D.B (ambient c.P) (fun x => (c.chart x).toLinearMap) :=
  fun a _ v i => ContMDiffOn.mono (c.regular a v i) Set.inter_subset_left

lemma backward : Forget.Regular (ambient c.P) D.B (fun x => (c.chart x).symm.toLinearMap) :=
  fun _ b v i => ContMDiffOn.mono (c.inverse b v i) Set.inter_subset_right

def splitting : Split c.P D.sections where
  inc := (act _ (forward c)).comp D.sections.subtype
  ret := D.proj.comp (act _ (backward c))
  left u := by
    have h : act _ (backward c) (act _ (forward c) u.val) = u.val :=
      Subtype.ext (funext fun x => (c.chart x).symm_apply_apply _)
    exact (congrArg D.proj h).trans (LocalTriple.section_fixed u)
  right f := by
    apply Subtype.ext
    funext x
    change c.chart x ((D.e.act (act _ (backward c) f)).val x) =
      c.P.i x (c.P.r x (f.val x))
    rw [D.point]
    change c.chart x (D.project x ((c.chart x).symm (f.val x))).val = _
    rw [← c.proj,LinearEquiv.apply_symm_apply,c.incl]
end Completion

namespace Localized
open Completion
open SmoothSplitSymbol (eta)
open IndexGeometry.TOP05.Thom
variable {C : SymbolSpec.Model M} {B : Ambient M C}
  [T2Space C.V.Total] [LocallyCompactSpace C.V.Total]
  {V : Set M} {z : compactSupport 0 C.V.Total} (q : Localized B V z)

def matrixSymbol : Psi.Symbol (ambient q.l.P) (ambient q.r.P) :=
  fun x ξ => (q.r.chart x).toLinearMap.comp
    ((Psi.Summand.extendSym q.sym x ξ).comp (q.l.chart x).symm.toLinearMap)

lemma sphere (p : S C) (v : Fin q.l.P.n → ℂ) :
    q.matrixSymbol (πs C p) (eta C p) v = q.r.P.i _ (q.seam.e p (q.l.P.r _ v)) := by
  let x := πs C p
  change q.r.chart x (q.sym x (C.dual x (C.V.vector p.val.val))
    (q.D.project x ((q.l.chart x).symm v))).val = _
  unfold x
  rw [← q.l.proj,LinearEquiv.apply_symm_apply,q.boundary,q.r.incl]

def symbol (hm : Closed M) : SymbolSpec.Symbol C := by
  let _ := hm.1
  refine ⟨q.E,LocalTripleSpec.trivial M q.n,q.l.P,q.r.P,q.seam,?_⟩
  intro v j
  simp_rw [← q.sphere]
  exact SmoothSplitSymbol.regular C (coords q.l) (coords q.r) q.principal v j

lemma hasValue (hm : Closed M) (X : Space ν q.l.P) (Y : Space ν q.r.P) :
    X.projection.HasValue Y.projection (extend q.l.P q.r.P q.seam) q.smoothIndex := by
  have hp : Psi.PrincipalSymbol 0
      ((splitting q.r).inc.comp (q.linear.comp (splitting q.l).ret)) q.matrixSymbol :=
    by
      have ha := Multiplication.principal _ hm (backward q.l)
      have hb := Multiplication.principal _ hm (forward q.r)
      have hc := Completion.compose hm (Completion.compose hm ha q.principal) hb
      unfold matrixSymbol
      simpa only [splitting,linear,Psi.Summand.extendOp,LinearMap.comp_assoc,matrixSymbol] using hc
  have eq (x : M) (ξ : Cotangent M x) (hn : ξ ≠ 0) :
      extend q.l.P q.r.P q.seam x ξ = q.matrixSymbol x ξ := by
    let r := (Support.SymbolTriples.rad C (point C x ξ))⁻¹
    have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (RadialSeams.positive C x ξ hn))
    have e : eta C (RadialSeams.direction C x ξ hn) = r • ξ := by
      change C.dual x (r • (C.dual x).symm ξ) = _
      rw [map_smul,LinearEquiv.apply_symm_apply]
    rw [← principal_zero hp x ξ hn r hr,← e]
    exact LinearMap.ext fun v => (RadialSeams.extend_eval q.l.P q.r.P q.seam x ξ hn v).trans
      (q.sphere (RadialSeams.direction C x ξ hn) v).symm
  refine Completion.value (splitting q.l) (splitting q.r) X Y hm q.linear ?_
    (Radial.invertible q.l.P q.r.P q.seam X.projection Y.projection X.symbol Y.symbol (RadialSeams.seam hm _ _ _ (q.symbol hm).smooth).2)
  obtain ⟨R,K,a,hj,hc,ha,hr⟩ := hp
  refine ⟨R,K,a,hj,hc,ha,?_⟩
  intro i x hi ξ hn v
  rw [eq _ _ hn]
  exact hr i x hi ξ hn v
end Localized

def Coherent {C : SymbolSpec.Model M} (B : Ambient M C) : Prop :=
  letI := B.haus
  letI := B.localCompact
  ∀ {V z} (q : Localized B V z), B.index z = q.smoothIndex

lemma coherent_of_values (hm : Closed M) (C : SymbolSpec.Model M)
    (spaces : ∀ {E : SymbolSpec.B M} (P : SymbolSpec.Summand E), Space ν P)
    (f : SymbolSpec.Symbol C → ℤ)
    (hv : ∀ a, (spaces a.P).projection.HasValue (spaces a.Q).projection
      (extend a.P a.Q a.u) (f a))
    (B : Ambient M C)
    (h : ∀ a t, Realizes a t → B.index (B.e.symm (B.t (RelativeKSpec.mk t))) = f a) :
    Coherent B := by
  let _ := B.haus
  let _ := B.localCompact
  unfold Coherent
  intro V z q
  obtain ⟨u,hu,he⟩ := q.represents
  have eq : f (q.symbol hm) = q.smoothIndex :=
    (spaces q.l.P).projection.uniqueValue (spaces q.r.P).projection hm
      (hv (q.symbol hm)) (q.hasValue hm (spaces q.l.P) (spaces q.r.P)) (fun _ _ _ => rfl)
  exact (congrArg B.index he.symm).trans ((h (q.symbol hm) u hu).trans eq)

/-- Use the same projected Fredholm values both on ordinary elliptic
operators and on varying-rank summands. -/
theorem coherentExists (hm : Closed M) (C : SymbolSpec.Model M) :
    ∃ B : Ambient M C, Coherent B := by
  let _ := hm.1
  obtain ⟨g⟩ := OrderSymbolClass.metric_exists hm
  let δ := Density.ofMetric g
  obtain ⟨μ⟩ := Density.existsMeasure δ (Sobolev.Scale.openTarget hm)
    (fun ha hb => Sobolev.Scale.rho_change δ ha hb)
  let spaces : ∀ {E : SymbolSpec.B M} (P : SymbolSpec.Summand E), Space μ P :=
    fun {E} P => Classical.choice (space_exists P hm μ)
  obtain ⟨f,hf,hv⟩ := values hm C spaces
  obtain ⟨ind,hai,hr⟩ := descend hm f hf
  obtain ⟨ht,hl,hc,h,j,_,_,hj,d,e,t,hinf,hint,hp,ha,hd⟩ := Support.SymbolTriples.comparison hm C
  let k := t.trans e.symm.toEquiv
  have hk (a b : Classes (A C)) : k (add a b) = k a + k b := by
    change e.symm (t (add a b)) = e.symm (t a) + e.symm (t b)
    rw [ha,map_add]
  obtain ⟨I,hI⟩ := D01_01.transportIndex k hk ind hai
  refine ⟨⟨h,j,hj,d,e,t,hinf,hint,hp,ha,hd,I,?_⟩,?_⟩
  · intro D T m L σ ep hp
    refine ⟨clutches_exists hm C ep hp,?_⟩
    intro u hu
    obtain ⟨K,τ,w,ek,hk,ei,hw,rel⟩ := reduceClass hm μ ep hp hu
    obtain ⟨a,z,hz,hrel,s,b,hs⟩ := SmoothSplitSymbol.exists_split hm C ek hk w hw
    have eq := fromSphere a.P a.Q a.u hk s b fun p =>
      LinearMap.ext fun v => (onSphere a.P a.Q a.u p v).trans (hs p v)
    have val := Space.compareInput (spaces a.P) (spaces a.Q) hm s b ek hk a.u (hv a) eq
    have he : RelativeKSpec.mk u = RelativeKSpec.mk z :=
      Quotient.sound (s := tripleSetoid (A C)) (rel.trans hrel)
    change D01_01.HasIndex m L (I (k (RelativeKSpec.mk u)))
    rw [hI,he,hr a z hz,val,ei]
    exact D01_01.smoothIndex hm ep
  · apply coherent_of_values hm C spaces f hv
    intro a u hu
    exact (hI _).trans (hr a u hu)

theorem coherentFamily : ∃ I : FamilyIndex, ∀ M hm C, Coherent (I M hm C) :=
  ⟨fun _M hm C => (coherentExists hm C).choose,
    fun _M hm C => (coherentExists hm C).choose_spec⟩

/-- A common localized operator with
intertwining maps which reverse each other near the two supports. -/
def CompatibleLocalizations : Prop :=
  ∀ {U : Manifold} [TopologicalSpace (Covectors U)] [T2Space (Covectors U)]
    [LocallyCompactSpace (Covectors U)] {M N : Manifold} (_hm : Closed M) (_hn : Closed N)
    (C : SymbolSpec.Model M) (D : SymbolSpec.Model N) (i : Inclusion U M) (j : Inclusion U N)
    (B : Ambient M C) (R : Ambient N D),
    letI := B.haus
    letI := B.localCompact
    letI := R.haus
    letI := R.localCompact
    IsOpenEmbedding (lift C i) → IsOpenEmbedding (lift D j) →
    ∀ e f, ExtendsByZero (lift C i) e → ExtendsByZero (lift D j) f →
    ∀ a, ∃ (q : Localized B (Set.range i.f) (e a)) (p : Localized R (Set.range j.f) (f a))
      (u : q.To p) (v : p.To q), Localized.Near q p u v ∧ Localized.Near p q v u

theorem excision_of_localizations (h : CompatibleLocalizations) : excision := by
  obtain ⟨I,hI⟩ := coherentFamily
  apply excision_of_agreement I
  intro U _ _ _ M N hm hn C D i j
  let B := I M hm C
  let R := I N hn D
  let _ := B.haus
  let _ := B.localCompact
  let _ := R.haus
  let _ := R.localCompact
  intro _ _ hi hj e f he hf a
  obtain ⟨q,p,u,v,hu,hv⟩ := h hm hn C D i j B R hi hj e f he hf a
  exact (hI M hm C q).trans ((q.compare p u v hu hv).trans (hI N hn D p).symm)

namespace Localized
variable {N : Manifold} {C : SymbolSpec.Model M} {D : SymbolSpec.Model N}
  {B : Ambient M C} {R : Ambient N D}
  [T2Space C.V.Total] [LocallyCompactSpace C.V.Total]
  [T2Space D.V.Total] [LocallyCompactSpace D.V.Total]
  {V : Set M} {W : Set N} {z : compactSupport 0 C.V.Total} {w : compactSupport 0 D.V.Total}
  (q : Localized B V z) (p : Localized R W w)

lemma op_sub (s : q.D.sections) : q.linear s = q.mult s - q.remainder s :=
  Subtype.ext (Subtype.ext (funext (q.decomposition s)))

/-- It suffices to transport the compactly supported part once. The
reverse intertwining relation follows from support and the cutoffs. -/
theorem transport
    (a : q.D.sections →ₗ[ℂ] p.D.sections) (b : p.D.sections →ₗ[ℂ] q.D.sections)
    (c : q.T.sections →ₗ[ℂ] p.T.sections) (d : p.T.sections →ₗ[ℂ] q.T.sections)
    (ab : ∀ u, Disjoint (sectionSupport (u - b (a u)).val) q.L)
    (ba : ∀ u, Disjoint (sectionSupport (u - a (b u)).val) p.L)
    (cd : ∀ u, Disjoint (sectionSupport (u - d (c u)).val) q.L)
    (dc : ∀ u, Disjoint (sectionSupport (u - c (d u)).val) p.L)
    (ma : ∀ u, p.mult (a u) = c (q.mult u)) (mb : ∀ u, q.mult (b u) = d (p.mult u))
    (carry : ∀ u, p.remainder u = c (q.remainder (b u)))
    (support : ∀ s, sectionSupport s.val ⊆ q.L → d (c s) = s) :
    ∃ (u : q.To p) (v : p.To q), Near q p u v ∧ Near p q v u := by
  have left (s) : p.linear (a s) = c (q.linear s) := by
    have he := (q.supported _).2 (ab s)
    rw [map_sub q.remainder s (b (a s)),sub_eq_zero] at he
    rw [p.op_sub,q.op_sub,ma,carry,← he,map_sub c (q.mult s) (q.remainder s)]
  have right (s) : q.linear (b s) = d (p.linear s) := by
    rw [q.op_sub,p.op_sub,mb,carry,map_sub d (p.mult s) (c (q.remainder (b s))),support _ (q.supported _).1]
  exact ⟨⟨a,c,left⟩,⟨b,d,right⟩,⟨ab,cd⟩,⟨ba,dc⟩⟩
end Localized
end IndexGeometry.GEO12.D01_02

namespace IndexGeometry.GEO12.D01_02
namespace Localized
variable {U M N : Manifold} {i : Inclusion U M} {j : Inclusion U N}
  {S : Psi.Summand M} {T : Psi.Summand N}

/-- A fiberwise cutoff on the common open set. Its action must take
smooth sections to sections which remain smooth when extended by zero. -/
structure Move (i : Inclusion U M) (j : Inclusion U N)
    (S : Psi.Summand M) (T : Psi.Summand N) where
  fiber : ∀ x, S.fiber (i.f x) →ₗ[ℂ] T.fiber (j.f x)
  smooth : ∀ s : S.sections, ∃ t : T.sections,
    (∀ x, value t (j.f x) = fiber x (value s (i.f x))) ∧
    ∀ y ∉ Set.range j.f, value t y = 0

namespace Move
variable (a : Move i j S T) (b : Move j i T S)

lemma extVal {s t : S.sections} (h : ∀ x, value s x = value t x) : s = t := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  rw [← value_eq,← value_eq,h]

lemma val_add (s t : S.sections) (x : M) :
    value (s+t) x = value s x + value t x := map_add (S.project x) _ _

lemma val_smul (r : ℂ) (s : S.sections) (x : M) :
    value (r • s) x = r • value s x := map_smul (S.project x) r _

def act : S.sections →ₗ[ℂ] T.sections where
  toFun s := (a.smooth s).choose
  map_add' s t := by
    apply extVal
    intro y
    rw [val_add]
    by_cases h : y ∈ Set.range j.f
    · obtain ⟨x,rfl⟩ := h
      rw [(a.smooth _).choose_spec.1,(a.smooth _).choose_spec.1,(a.smooth _).choose_spec.1,
        val_add,map_add]
    · rw [(a.smooth _).choose_spec.2 y h,(a.smooth _).choose_spec.2 y h,
        (a.smooth _).choose_spec.2 y h,add_zero]
  map_smul' r s := by
    apply extVal
    intro y
    change _ = value (r • (a.smooth s).choose) y
    rw [val_smul]
    by_cases h : y ∈ Set.range j.f
    · obtain ⟨x,rfl⟩ := h
      rw [(a.smooth _).choose_spec.1,(a.smooth _).choose_spec.1,val_smul,map_smul]
    · rw [(a.smooth _).choose_spec.2 y h,(a.smooth _).choose_spec.2 y h,smul_zero]

lemma atImage (s : S.sections) (x : U) :
    value (a.act s) (j.f x) = a.fiber x (value s (i.f x)) := (a.smooth s).choose_spec.1 x

lemma off (s : S.sections) (y : N) (h : y ∉ Set.range j.f) :
    value (a.act s) y = 0 := (a.smooth s).choose_spec.2 y h

def NearOn (L : Set M) := ∃ O : Set U, IsOpen O ∧ L ⊆ i.f '' O ∧
  ∀ x ∈ O, Function.LeftInverse (b.fiber x) (a.fiber x)

lemma near {L : Set M} (h : a.NearOn b L) (s : S.sections) :
    Disjoint (sectionSupport (s - b.act (a.act s)).val) L := by
  obtain ⟨O,ho,hL,hi⟩ := h
  have hh : sectionSupport (s - b.act (a.act s)).val ⊆ (i.f '' O)ᶜ := by
    apply closure_minimal _ (i.embedding.isOpenMap O ho).isClosed_compl
    rintro _ hn ⟨x,hx,rfl⟩
    have he : value (b.act (a.act s)) (i.f x) = value s (i.f x) := by
      rw [b.atImage,a.atImage,hi x hx _]
    apply hn
    change s.val.val (i.f x) - (b.act (a.act s)).val.val (i.f x) = 0
    rw [← value_eq,← value_eq,he,sub_self]
  exact Set.disjoint_left.mpr fun _ hx hy => hh hx (hL hy)

lemma supported {L : Set M} (h : a.NearOn b L) (s : S.sections)
    (hs : sectionSupport s.val ⊆ L) : b.act (a.act s) = s := by
  apply extVal
  intro y
  by_cases hy : y ∈ L
  · obtain ⟨O,_,hL,hi⟩ := h
    obtain ⟨x,hx,rfl⟩ := hL hy
    rw [b.atImage,a.atImage,hi x hx _]
  have he : value s y = 0 := by
    apply Subtype.ext
    rw [value_eq]
    exact by_contra fun hn => hy (hs (subset_closure hn))
  by_cases hm : y ∈ Set.range i.f
  · obtain ⟨x,rfl⟩ := hm
    rw [b.atImage,a.atImage,he,map_zero,map_zero]
  rw [b.off _ _ hm,he]
end Move

open IndexGeometry.TOP05 SymbolSpec BundleKSpec
variable {C : SymbolSpec.Model M} {D : SymbolSpec.Model N}
  {B : Ambient M C} {R : Ambient N D}
  [T2Space C.V.Total] [LocallyCompactSpace C.V.Total]
  [T2Space D.V.Total] [LocallyCompactSpace D.V.Total]
  {V : Set M} {W : Set N} {z : compactSupport 0 C.V.Total} {w : compactSupport 0 D.V.Total}
  (q : Localized B V z) (p : Localized R W w)

lemma multVal (s : q.D.sections) (x : M) :
    value (q.mult s) x = q.b x (value s x) := by
  apply Subtype.ext
  rw [value_eq,q.multiply]
  rfl

lemma moveMult (a : Move i j q.D p.D) (c : Move i j q.T p.T)
    (h : ∀ x v, p.b (j.f x) (a.fiber x v) = c.fiber x (q.b (i.f x) v))
    (u : q.D.sections) : p.mult (a.act u) = c.act (q.mult u) := by
  apply Move.extVal
  intro y
  rw [p.multVal]
  by_cases hy : y ∈ Set.range j.f
  · obtain ⟨x,rfl⟩ := hy
    rw [a.atImage,c.atImage,q.multVal,h]
  rw [a.off _ _ hy,c.off _ _ hy,map_zero]

theorem transferOfMoves (a : Move i j q.D p.D) (b : Move j i p.D q.D)
    (c : Move i j q.T p.T) (d : Move j i p.T q.T)
    (ab : a.NearOn b q.L) (ba : b.NearOn a p.L)
    (cd : c.NearOn d q.L) (dc : d.NearOn c p.L)
    (ma : ∀ x v, p.b (j.f x) (a.fiber x v) = c.fiber x (q.b (i.f x) v))
    (mb : ∀ x v, q.b (i.f x) (b.fiber x v) = d.fiber x (p.b (j.f x) v))
    (carry : ∀ u, p.remainder u = c.act (q.remainder (b.act u))) :
    ∃ (u : q.To p) (v : p.To q), Near q p u v ∧ Near p q v u :=
  q.transport p a.act b.act c.act d.act (a.near b ab) (b.near a ba)
    (c.near d cd) (d.near c dc) (q.moveMult p a c ma) (p.moveMult q b d mb)
    carry (c.supported d cd)
end Localized
end IndexGeometry.GEO12.D01_02

namespace IndexGeometry.GEO12.D01_02.Inclusion
open Set Filter
open scoped ContDiff Topology _root_.Manifold
set_option maxHeartbeats 800000

/-- Smooth inverse on the model ranges. No ambient extension of the
smooth map through a boundary is required. -/
lemma inverseWithin {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} {t : Set F}
    {f : E → F} {g : F → E} {y : F} (hy : y ∈ t) (hs : UniqueDiffOn ℝ s)
    (hf : ContDiffWithinAt ℝ ∞ f s (g y))
    (hi : (fderivWithin ℝ f s (g y)).IsInvertible)
    (hc : ∀ᶠ z in 𝓝[t] y, ContinuousWithinAt g t z)
    (hm : ∀ᶠ z in 𝓝[t] y, g z ∈ s)
    (he : ∀ᶠ z in 𝓝[t] y, f (g z) = z) : ContDiffWithinAt ℝ ∞ g t y := by
  let D := fderivWithin ℝ f s
  have hx := hm.self_of_nhdsWithin hy
  have hg : Tendsto g (𝓝[t] y) (𝓝[s] g y) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc.self_of_nhdsWithin hy,hm⟩
  have hd : ContDiffWithinAt ℝ ∞ D s (g y) := hf.fderivWithin_right hs (by simp) hx
  have hI := hg.eventually (hd.continuousWithinAt.eventually hi.eventually_nhds)
  have hf' := (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  rw [insert_eq_of_mem hx] at hf'
  have der : ∀ᶠ z in 𝓝[t] y, HasFDerivWithinAt g (D (g z)).inverse t z := by
    filter_upwards [self_mem_nhdsWithin,hc,hm,hI,hg.eventually hf',
      eventually_eventually_nhdsWithin.mpr hm,eventually_eventually_nhdsWithin.mpr he]
      with z hz hcz hmz hiz hfz hm' he'
    have H : HasFDerivWithinAt f (D (g z)) s (g z) :=
      (hfz.differentiableWithinAt one_ne_zero).hasFDerivWithinAt
    obtain ⟨e,eq⟩ := hiz
    rw [← eq] at H ⊢
    rw [ContinuousLinearMap.inverse_equiv]
    exact HasFDerivWithinAt.of_local_left_inverse
      (tendsto_nhdsWithin_iff.mpr ⟨hcz,hm'⟩) H hz he'
  rw [contDiffWithinAt_infty]
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero,contDiffWithinAt_zero hy]
    exact ⟨_,hc,fun z hz => (show ContinuousWithinAt g t z from hz.2).mono inter_subset_left⟩
  | succ n ih =>
    rw [Nat.cast_succ,contDiffWithinAt_succ_iff_hasFDerivWithinAt' (by simp),insert_eq_of_mem hy]
    refine ⟨_,inter_mem self_mem_nhdsWithin der,inter_subset_left,by simp,
      fun z => (D (g z)).inverse,fun _ hz => hz.2,?_⟩
    exact hi.contDiffAt_map_inverse.comp_contDiffWithinAt y
      ((hd.of_le (by simp)).comp_of_preimage_mem_nhdsWithin y ih hm)

variable {U M : Manifold} (i : Inclusion U M)

/-- Every set-theoretic left inverse is smooth along the open image. -/
theorem smoothInverse {g : M → U} (hg : Function.LeftInverse g i.f) (x : U) :
    ContMDiffAt M.model U.model ∞ g (i.f x) := by
  have cg (u : U) : ContinuousAt g (i.f u) := by
    rw [← i.embedding.continuousAt_iff, show g ∘ i.f = id from funext hg]
    exact continuousAt_id
  rw [contMDiffAt_iff,hg x]
  refine ⟨cg x,?_⟩
  let A := extChartAt U.model x
  let B := extChartAt M.model (i.f x)
  let F := A ∘ g ∘ B.symm
  let G := B ∘ i.f ∘ A.symm
  have ba : B.symm (B (i.f x)) = i.f x := B.left_inv (mem_extChartAt_source _)
  have hx : F (B (i.f x)) = A x := by simp only [F,Function.comp_apply,ba,hg x]
  have hax : A x ∈ range U.model := extChartAt_target_subset_range x
    (A.map_source (mem_extChartAt_source _))
  have hf := i.smooth x
  have hD := ((hf.mdifferentiableAt (by simp)).hasMFDerivAt.2).fderivWithin
    (U.model.uniqueDiffOn _ hax)
  have hv : (fderivWithin ℝ G (range U.model) (A x)).IsInvertible := by
    rw [show fderivWithin ℝ G (range U.model) (A x) = _ from hD]
    let e := (LinearEquiv.ofBijective (mfderiv U.model M.model i.f x).toLinearMap
      (i.regular x)).toContinuousLinearEquiv
    exact ⟨((tangentSpaceCastModel U.model x).symm.trans e).trans
      (tangentSpaceCastModel M.model (i.f x)),rfl⟩
  have hopen : i.f '' A.source ∈ 𝓝 (i.f x) :=
    (i.embedding.isOpenMap _ (isOpen_extChartAt_source _)).mem_nhds
      ⟨_,mem_extChartAt_source _,rfl⟩
  have nh : ∀ᶠ z in 𝓝[range M.model] B (i.f x), B.symm z ∈ i.f '' A.source := by
    have h : ContinuousAt B.symm (B (i.f x)) := continuousAt_extChartAt_symm _
    exact h.continuousWithinAt.preimage_mem_nhdsWithin (ba.symm ▸ hopen)
  have ht : ∀ᶠ z in 𝓝[range M.model] B (i.f x), z ∈ B.target :=
    extChartAt_target_mem_nhdsWithin _
  refine inverseWithin (g := F) (y := B (i.f x)) (f := G) (extChartAt_target_subset_range _ (B.map_source
    (mem_extChartAt_source _))) U.model.uniqueDiffOn ?_ ?_ ?_ ?_ ?_
  · rw [show F (B (i.f x)) = A x from hx]
    exact (contMDiffAt_iff.mp hf).2
  · rw [show F (B (i.f x)) = A x from hx]
    exact hv
  · filter_upwards [nh,ht,eventually_eventually_nhdsWithin.mpr ht] with z hz hmem hzt
    obtain ⟨u,hu,eu⟩ := hz
    have hc : ContinuousAt (A ∘ g) (B.symm z) := by
      rw [← eu]
      apply ContinuousAt.comp _ (cg u)
      rw [hg u]
      exact (continuousOn_extChartAt _).continuousAt ((isOpen_extChartAt_source _).mem_nhds hu)
    exact hc.comp_continuousWithinAt ((continuousOn_extChartAt_symm _
      z hmem).mono_of_mem_nhdsWithin hzt)
  · filter_upwards [nh] with z hz
    obtain ⟨u,hu,eu⟩ := hz
    change A (g (B.symm z)) ∈ range U.model
    rw [← eu,hg u]
    exact extChartAt_target_subset_range _ (A.map_source hu)
  · filter_upwards [nh,ht] with z hz hzt
    obtain ⟨u,hu,eu⟩ := hz
    change B (i.f (A.symm (A (g (B.symm z))))) = z
    rw [← eu,hg u,A.left_inv hu,eu,B.right_inv hzt]

lemma descendScalar {K : Type} [RCLike K] {h : M → K} {x : U}
    (hf : ContMDiffAt U.model 𝓘(ℝ,K) ∞ (h ∘ i.f) x) :
    ContMDiffAt M.model 𝓘(ℝ,K) ∞ h (i.f x) := by
  let _ : Nonempty U := ⟨x⟩
  let g := Function.invFun i.f
  have hg : Function.LeftInverse g i.f := Function.leftInverse_invFun i.embedding.injective
  have h' : ContMDiffAt U.model 𝓘(ℝ,K) ∞ (h ∘ i.f) (g (i.f x)) := hg x |>.symm ▸ hf
  apply (h'.comp _ (i.smoothInverse hg x)).congr_of_eventuallyEq
  rw [← i.embedding.map_nhds_eq x,eventuallyEq_iff_exists_mem]
  refine ⟨range i.f,?_,?_⟩
  · exact Filter.mem_map.mpr (show ∀ᶠ y in 𝓝 x, i.f y ∈ range i.f from Eventually.of_forall fun y => ⟨y,rfl⟩)
  · rintro _ ⟨y,rfl⟩
    simp only [Function.comp_apply,hg y]

/-- Dependent extension by zero, including the empty source. -/
def zeroExtend {V : M → Type} [∀ y, Zero (V y)] (u : ∀ x, V (i.f x)) (y : M) : V y := by
  classical
  exact if h : y ∈ range i.f then h.choose_spec ▸ u h.choose else 0

lemma zeroExtend_apply {V : M → Type} [∀ y, Zero (V y)] (u : ∀ x, V (i.f x)) (x : U) :
    i.zeroExtend u (i.f x) = u x := by
  classical
  have h : i.f x ∈ range i.f := ⟨x,rfl⟩
  unfold zeroExtend
  rw [dite_eq_left h]
  exact (show ∀ y (e : i.f y = i.f x), (e ▸ u y : V (i.f x)) = u x from by
    intro y e
    obtain rfl := i.embedding.injective e
    rfl) _ _

lemma zeroExtend_off {V : M → Type} [∀ y, Zero (V y)] (u : ∀ x, V (i.f x))
    {y : M} (hy : y ∉ range i.f) : i.zeroExtend u y = 0 := by
  classical
  exact dite_eq_right hy

end IndexGeometry.GEO12.D01_02.Inclusion

namespace IndexGeometry.GEO12.D01_02
open Set Filter
open scoped ContDiff Topology _root_.Manifold
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Localized
variable {U M N : Manifold} {i : Inclusion U M} {j : Inclusion U N}
  {S : Psi.Summand M} {T : Psi.Summand N}
namespace Move

lemma extendSection (v : ∀ x, T.fiber (j.f x)) {K : Set U} (hk : IsCompact K)
    (hz : ∀ x ∉ K, v x = 0)
    (hv : ∀ b l, ScalarOn U (j.f ⁻¹' T.B.patch b)
      (fun x => T.B.coord b (j.f x) (v x).val l)) :
    ∃ t : T.sections, (∀ x, value t (j.f x) = v x) ∧ ∀ y ∉ range j.f, value t y = 0 := by
  let w := j.zeroExtend (V := fun y => ↥(T.fiber y)) v
  have he (x) : w (j.f x) = v x := j.zeroExtend_apply (V := fun y => ↥(T.fiber y)) v x
  have h0 (y) (hy : y ∉ range j.f) : w y = 0 := j.zeroExtend_off (V := fun y => ↥(T.fiber y)) v hy
  have hK (y) (hy : y ∉ j.f '' K) : w y = 0 := by
    by_cases h : y ∈ range j.f
    · obtain ⟨x,rfl⟩ := h
      rw [he,hz x (fun hx => hy ⟨x,hx,rfl⟩)]
    exact h0 y h
  have sm : T.B.SectionOn univ (fun y => (w y).val) := by
    intro b l y hy
    apply ContMDiffAt.contMDiffWithinAt
    by_cases h : y ∈ range j.f
    · obtain ⟨x,rfl⟩ := h
      apply j.descendScalar
      have ho := (T.B.opened b).preimage j.embedding.continuous
      apply ((hv b l).contMDiffAt (ho.mem_nhds hy.2)).congr_of_eventuallyEq
      exact Eventually.of_forall fun z => congrArg
        (fun u : T.fiber (j.f z) => T.B.coord b (j.f z) u.val l) (he z)
    · apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      have nh := (hk.image j.embedding.continuous).isClosed.isOpen_compl.mem_nhds
        (show y ∈ (j.f '' K)ᶜ from fun ha => h (image_subset_range _ _ ha))
      filter_upwards [nh] with z hz'
      simp [hK z hz']
  let u : T.B.sections := ⟨_,sm⟩
  have hfix : T.e.act u = u := by
    apply Subtype.ext
    funext y
    rw [T.point]
    exact sub_eq_zero.mp (w y).property
  let t : T.sections := ⟨u,sub_eq_zero.mpr hfix⟩
  have ht (y) : value t y = w y := Subtype.ext (value_eq t y)
  exact ⟨t,fun x => (ht _).trans (he x),fun y hy => (ht _).trans (h0 y hy)⟩

/-- Smoothness of the rectangular matrix in the two bundle charts.
The input projection allows the dimension of the summand to vary. -/
def Regular (i : Inclusion U M) (j : Inclusion U N) (S : Psi.Summand M) (T : Psi.Summand N)
    (A : ∀ x, S.fiber (i.f x) →ₗ[ℂ] T.fiber (j.f x)) :=
  ∀ a b v l, ScalarOn U (i.f ⁻¹' S.B.patch a ∩ j.f ⁻¹' T.B.patch b)
    (fun x => T.B.coord b (j.f x)
      (A x (S.project _ ((S.B.coord a (i.f x)).symm v))).val l)

def ofRegular (i : Inclusion U M) (j : Inclusion U N) (S : Psi.Summand M) (T : Psi.Summand N)
    (A : ∀ x, S.fiber (i.f x) →ₗ[ℂ] T.fiber (j.f x)) (ha : Regular i j S T A)
    {K : Set U} (hk : IsCompact K) (hz : ∀ x ∉ K, A x = 0) : Move i j S T where
  fiber := A
  smooth s := by
    apply extendSection _ hk
    · intro x hx
      rw [hz x hx]
      rfl
    intro b l x hx
    let a := i.f x
    let O := i.f ⁻¹' S.B.patch a ∩ j.f ⁻¹' T.B.patch b
    have nh : O ∈ 𝓝 x := ((S.B.opened a).preimage i.embedding.continuous).inter
      ((T.B.opened b).preimage j.embedding.continuous) |>.mem_nhds ⟨S.B.covers a,hx⟩
    let f := fun z => S.B.coord a (i.f z) (s.val.val (i.f z))
    have hf (k) : ScalarOn U O (fun z => f z k) :=
      (s.val.property a k).comp i.smooth.contMDiffOn (fun _ h => ⟨trivial,h.1⟩)
    let p := fun z => (LinearMap.proj l).comp ((T.B.coord b (j.f z)).toLinearMap.comp
      ((T.fiber _).subtype.comp ((A z).comp ((S.project _).comp
        (S.B.coord a (i.f z)).symm.toLinearMap))))
    have hs := Forget.Proof.smoothEval f hf p (fun v => ha a b v l)
    apply ContMDiffAt.contMDiffWithinAt
    apply (hs.contMDiffAt nh).congr_of_eventuallyEq
    filter_upwards with z
    dsimp only [p,f,LinearMap.comp_apply,LinearEquiv.coe_coe]
    rw [LinearEquiv.symm_apply_apply]
    rfl

/-- Smooth cutoff supported in a prescribed common neighborhood. -/
structure Cut (L W : Set U) where
  f : U → ℂ
  smooth : ContMDiff U.model 𝓘(ℝ,ℂ) ∞ f
  K : Set U
  compact : IsCompact K
  sub : K ⊆ W
  vanishes : ∀ x ∉ K, f x = 0
  one : L ⊆ interior {x | f x = 1}

lemma cut_exists [LocallyCompactSpace U] {L W : Set U} (hl : IsCompact L)
    (ho : IsOpen W) (hw : L ⊆ W) : Nonempty (Cut L W) := by
  obtain ⟨K,hk,hlk,hkw⟩ := exists_compact_between hl ho hw
  obtain ⟨f,h1,h0,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior U.model
    (n := ⊤) hl.isClosed hlk
  refine ⟨fun x => (f x : ℂ),?_,K,hk,hkw,fun x hx => by simp [h0 x hx],?_⟩
  · exact Complex.ofRealCLM.contMDiff.comp f.contMDiff
  · apply subset_interior_iff_mem_nhdsSet.mpr
    filter_upwards [h1] with x hx
    exact show (f x : ℂ) = 1 by rw [hx]; simp

lemma compactPull (i : Inclusion U M) {L : Set M} (hl : IsCompact L) (hs : L ⊆ range i.f) :
    IsCompact (i.f ⁻¹' L) := by
  rw [i.embedding.isEmbedding.isCompact_iff,image_preimage_eq_of_subset hs]
  exact hl

variable {L W : Set U}
def RegularOn (i : Inclusion U M) (j : Inclusion U N) (S : Psi.Summand M) (T : Psi.Summand N)
    (W : Set U) (A : ∀ x, S.fiber (i.f x) →ₗ[ℂ] T.fiber (j.f x)) :=
  ∀ a b v l, ScalarOn U (W ∩ (i.f ⁻¹' S.B.patch a ∩ j.f ⁻¹' T.B.patch b))
    (fun x => T.B.coord b (j.f x)
      (A x (S.project _ ((S.B.coord a (i.f x)).symm v))).val l)

lemma scaleRegular (c : Cut L W) (ho : IsOpen W)
    {A : ∀ x, S.fiber (i.f x) →ₗ[ℂ] T.fiber (j.f x)}
    (h : RegularOn i j S T W A) :
    Regular i j S T (fun x => c.f x • A x) := by
  intro a b v l x hx
  apply ContMDiffAt.contMDiffWithinAt
  simp only [LinearMap.smul_apply,Submodule.coe_smul_of_tower,map_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hw : x ∈ W
  · have nh := (ho.inter (((S.B.opened a).preimage i.embedding.continuous).inter
      ((T.B.opened b).preimage j.embedding.continuous))).mem_nhds ⟨hw,hx⟩
    exact (((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp c.smooth) x).clm_apply
      ((h a b v l).contMDiffAt nh)
  · apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [c.compact.isClosed.isOpen_compl.mem_nhds
      (show x ∈ c.Kᶜ from fun h => hw (c.sub h))] with z hz
    simp [c.vanishes z hz]

def cutMap (c : Cut L W) (ho : IsOpen W)
    {A : ∀ x, S.fiber (i.f x) →ₗ[ℂ] T.fiber (j.f x)}
    (h : RegularOn i j S T W A) : Move i j S T :=
  ofRegular i j S T _ (scaleRegular c ho h) c.compact fun x hx => by rw [c.vanishes x hx,zero_smul]

/-- Identification of two summands over a common open neighborhood.
Only the indicated region needs inverse bundle maps. -/
structure PatchIso (i : Inclusion U M) (j : Inclusion U N)
    (S : Psi.Summand M) (T : Psi.Summand N) (W : Set U) where
  f : ∀ x, S.fiber (i.f x) →ₗ[ℂ] T.fiber (j.f x)
  g : ∀ x, T.fiber (j.f x) →ₗ[ℂ] S.fiber (i.f x)
  fg : ∀ x ∈ W, Function.LeftInverse (f x) (g x)
  gf : ∀ x ∈ W, Function.LeftInverse (g x) (f x)
  forward : RegularOn i j S T W f
  backward : RegularOn j i T S W g

namespace PatchIso
variable (e : PatchIso i j S T W) (c : Cut L W) (ho : IsOpen W)

def symm : PatchIso j i T S W :=
  ⟨e.g,e.f,e.gf,e.fg,e.backward,e.forward⟩

def push := cutMap c ho e.forward

lemma push_apply (x : U) (v) : (e.push c ho).fiber x v = c.f x • e.f x v := rfl

lemma nearOn {H : Set M} (hh : H ⊆ i.f '' L) :
    (e.push c ho).NearOn (e.symm.push c ho) H := by
  refine ⟨W ∩ interior {x | c.f x = 1},ho.inter isOpen_interior,
    hh.trans (image_mono ?_),?_⟩
  · intro x hx
    have he : c.f x = 1 := show x ∈ {z | c.f z = 1} from interior_subset (c.one hx)
    have h : x ∈ c.K := by
      by_contra hn
      exact zero_ne_one ((c.vanishes x hn).symm.trans he)
    exact ⟨c.sub h,c.one hx⟩
  · intro x hx v
    have he : c.f x = 1 := show x ∈ {z | c.f z = 1} from interior_subset hx.2
    rw [push_apply,push_apply,he,one_smul,one_smul]
    exact e.gf x hx.1 v

variable {S' : Psi.Summand M} {T' : Psi.Summand N}
    (r : PatchIso i j S' T' W)
    (m : ∀ y, S.fiber y →ₗ[ℂ] S'.fiber y) (n : ∀ y, T.fiber y →ₗ[ℂ] T'.fiber y)

lemma commute (h : ∀ x ∈ W, ∀ v, n (j.f x) (e.f x v) = r.f x (m (i.f x) v))
    (x : U) (v) :
    n (j.f x) ((e.push c ho).fiber x v) = (r.push c ho).fiber x (m (i.f x) v) := by
  rw [push_apply,push_apply,map_smul]
  by_cases hx : x ∈ W
  · rw [h x hx]
  rw [c.vanishes x (fun h => hx (c.sub h)),zero_smul,zero_smul]

lemma commuteBack (h : ∀ x ∈ W, ∀ v, n (j.f x) (e.f x v) = r.f x (m (i.f x) v))
    (x : U) (v) :
    m (i.f x) ((e.symm.push c ho).fiber x v) = (r.symm.push c ho).fiber x (n (j.f x) v) := by
  apply commute e.symm c ho r.symm n m _ x v
  intro y hy w
  change m (i.f y) (e.g y w) = r.g y (n (j.f y) w)
  have he := h y hy (e.g y w)
  rw [e.fg y hy w] at he
  rw [he,r.gf y hy _]
end PatchIso
end Move
end Localized
end IndexGeometry.GEO12.D01_02

namespace IndexGeometry.GEO12.D01_02
open IndexGeometry.TOP05 SymbolSpec BundleKSpec
open Localized
open Set
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

variable {U M N : Manifold} {i : Inclusion U M} {j : Inclusion U N}

def patchOfPair {E : SymbolSpec.B M} {F : SymbolSpec.B N}
    {S : Psi.Summand M} {T : Psi.Summand N}
    {l : LocalTripleSpec.Coordinates E S} {r : LocalTripleSpec.Coordinates F T}
    (d : Excision.FiberPair i j l r) : Move.PatchIso i j S T univ :=
  ⟨d.f,d.g,fun x _ => d.fg x,fun x _ => d.gf x,d.forward,d.backward⟩

section
variable {C : SymbolSpec.Model M} {D : SymbolSpec.Model N}
    {B : Ambient M C} (R : Ambient N D)
    [T2Space D.V.Total] [LocallyCompactSpace D.V.Total]
    [TopologicalSpace (Covectors U)] [T2Space (Covectors U)] [LocallyCompactSpace (Covectors U)]
    {z : compactSupport 0 (Covectors U)} {p : Excision.First B i z}

/-- Package the second class with precisely the transported remainder.
Its invertible exterior contains the complement of the transported support. -/
def Ambient.fromGlued (q : Excision.Glued p D j) {w : compactSupport 0 D.V.Total}
    (rep : ∃ t, SymbolSpec.Represents D q.E (LocalTripleSpec.trivial N p.a.n) t q.seam ∧
      R.e.symm (R.t (RelativeKSpec.mk t)) = w)
    (A' : q.S.Op q.T)
    (hs : ∀ s, sectionSupport (A' s).val ⊆ j.f '' (i.f ⁻¹' p.L) ∧
      (Disjoint (sectionSupport s.val) (j.f '' (i.f ⁻¹' p.L)) → A' s = 0))
    (hp : Psi.Summand.Principal 0 (Excision.opSub q.P A') q.sym) :
    Localized R (range j.f) w := by
  have sub : Excision.core p j ⊆ j.f '' (i.f ⁻¹' p.L) :=
    image_mono (preimage_mono (p.core.trans interior_subset))
  exact ⟨q.E,p.a.n,q.S,q.T,q.l,q.r,Excision.opSub q.P A',q.sym,q.seam,rep,
    q.boundary,hp,q.elliptic,j.f '' (i.f ⁻¹' p.L),
    (Move.compactPull i p.compact p.inside).image j.embedding.continuous,
    image_subset_range _ _,q.b,fun y hy => q.invertible y (fun h => hy (sub h)),
    q.P,q.multiply,A',fun _ _ => rfl,hs⟩
end

/-- Use the same cutoff on the two sides for both bundle identifications.
The compact part is transported once, from the first realization to the second. -/
theorem compatible : CompatibleLocalizations := by
  intro U _ _ _ M N hm hn C D i j B R hi hj e f he hf z
  let _ := B.haus
  let _ := B.localCompact
  let _ := B.compact
  let _ := R.haus
  let _ := R.localCompact
  let _ := hm.1
  let _ : LocallyCompactSpace U := i.embedding.locallyCompactSpace
  have si : Excision.InverseSmooth i := fun h => i.smoothInverse h
  have sj : Excision.InverseSmooth j := fun h => j.smoothInverse h
  have oi := (Excision.Comparison.radialOpen B hm).1.comp hi
  have oj := (Excision.Comparison.radialOpen R hn).1.comp hj
  have ri := B.range_diskLift hm i
  have rj := R.range_diskLift hn j
  obtain ⟨p⟩ := B.first hm i hi z
  obtain ⟨q⟩ := Excision.glue hm hn B R i j hi hj e f he hf si sj oi ri oj rj z p
  have rep := Excision.preserveClass hm hn B R i j hi hj e f he hf si sj oi ri oj rj z p q
  obtain ⟨χ⟩ := Move.cut_exists (Move.compactPull i p.compact p.inside)
    isOpen_univ (subset_univ _)
  let s := patchOfPair q.domain
  let t := patchOfPair q.target
  let d := s.symm.push χ isOpen_univ
  let c := t.push χ isOpen_univ
  have h := Excision.kernel hm hn B R i j hi hj e f he hf si sj oi ri oj rj z p q
    χ.f χ.smooth χ.one ⟨χ.K,χ.compact,χ.vanishes⟩ d.act c.act
    (fun v x => d.atImage v x) (fun v y hy => d.off v y hy)
    (fun v x => c.atImage v x) (fun v y hy => c.off v y hy)
  let A' : q.S.Op q.T := c.act.comp (p.A.comp d.act)
  let X := B.fromFirst hm he p
  let Y := Ambient.fromGlued (B := B) R q rep A' h.1 h.2
  have hL : p.L ⊆ i.f '' (i.f ⁻¹' p.L) :=
    (image_preimage_eq_of_subset p.inside).symm.subset
  have eq (x) (_ : x ∈ (univ : Set U)) (v) :
      q.b (j.f x) (s.f x v) = t.f x (p.b (i.f x) v) := q.mult_eq x v
  refine ⟨X,Y,?_⟩
  exact Localized.transferOfMoves (i := i) (j := j) X Y
    (s.push χ isOpen_univ) d c (t.symm.push χ isOpen_univ)
    (s.nearOn χ isOpen_univ hL) (s.symm.nearOn χ isOpen_univ Subset.rfl)
    (t.nearOn χ isOpen_univ hL) (t.symm.nearOn χ isOpen_univ Subset.rfl)
    (s.commute χ isOpen_univ t p.b q.b eq) (s.commuteBack χ isOpen_univ t p.b q.b eq)
    (fun _ => rfl)

/-- The extension of a compactly supported symbol has the same analytic
index in every closed ambient manifold admitting the given open inclusion. -/
theorem prove_excision : excision := excision_of_localizations compatible

end IndexGeometry.GEO12.D01_02
