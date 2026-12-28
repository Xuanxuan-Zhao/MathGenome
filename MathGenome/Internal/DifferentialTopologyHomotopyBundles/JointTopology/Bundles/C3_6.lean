import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_16
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.BoundaryClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BBoundaryStable
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.VCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C3_6
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficientsCohomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct

noncomputable section
namespace JointTopology.Bordism
open CategoryTheory P202Specs.SingularChains P202Specs.CupProduct
open P202Specs.RelativeFundamentalClass P202Specs.LocalOrientation
open P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
open Characteristic ProjectiveFormula
universe w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false
set_option maxHeartbeats 1800000
variable {R : Type} [CommRing R] {X Y : TopCat.{w}} {d : ℕ}

open P202.CupProduct in
lemma ends_agree (μ : NaturalCohomologyRing.{0,w} R) (a : H R X d)
    (z : homology R R X (d : ℤ)) (h : evaluate a z = 0) : Agrees μ a z := by
  refine ⟨h,fun e => ?_⟩
  letI := (μ.ring X).gradedRing
  let u : H R X 0 := GradedMonoid.GOne.one
  let b : Cochain R X 0 := Finsupp.llift R R R _ (fun s => if e.incoming s then 1 else 0)
  have hb (s) : b (Finsupp.single s 1) = if e.incoming s then 1 else 0 := by
    simp [b,Finsupp.llift_apply,Finsupp.lift_apply]
  have hc : delta R X 0 b = 0 := by
    apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R X 1)).ext
    intro s
    change b (P202Specs.SingularChains.boundary R R X 0 (Finsupp.single s 1)) = 0
    rw [P202.SingularChains.boundary_single]
    simp [Fin.sum_univ_two,hb,e.constant s]
  let v := cycleOfCochain R X 0 b hc
  let i : H R X 0 := (ordinaryCochains R R X).homologyπ 0 v
  refine ⟨i,u-i,⟨v,rfl,fun s => ?_⟩,?_,?_⟩
  · rw [show cocycleValue R X 0 v = b from cocycleValue_cycleOfCochain R X 0 b hc,hb]
  · obtain ⟨t,ht,hu⟩ := (μ.ring X).unit_represents
    refine ⟨t-v,by rw [map_sub]; exact congrArg (· - i) hu.symm,fun s => ?_⟩
    rw [cocycleValue_sub,ht,show cocycleValue R X 0 v = b from
      cocycleValue_cycleOfCochain R X 0 b hc, LinearMap.sub_apply,hb]
    cases he : e.incoming s <;> simp [he,oneCochain,augmentationLinear,sumCoefficients]
  · have hu : (μ.ring X).product d 0 a u = a := by
      apply DirectSum.of_injective (β := H R X) d
      rw [← (μ.ring X).product_eq]
      exact (DirectSum.of_mul_of a u).symm.trans (mul_one _)
    rw [map_sub,hu]
    unfold evaluate at *
    erw [map_neg,map_sub,LinearMap.sub_apply,h,zero_sub]

lemma restricted_zero {M : Type w} [TopologicalSpace M] (B : Set M)
    (h : P202Specs.ChainLES.DegreewiseShortExact
      (sequence (ordinaryFunctor R R) (boundaryPair M B)))
    (a : H R (TopCat.of M) d)
    (g : relativeHomology R R (boundaryPair M B) ((d+1 : ℕ) : ℤ)) :
    evaluate (hPullback R (TopCat.ofHom (⟨Subtype.val,continuous_subtype_val⟩ : C(B,M))) d a)
      (boundaryHomSucc R B h d g) = 0 := by
  let S := sequence (ordinaryFunctor R R) (boundaryPair M B)
  have hz (j : ℤ) (e : ((d+1 : ℕ) : ℤ) - 1 = j) :
      boundaryHom R B h (d+1) ≫ eqToHom (congrArg
        (fun k : ℤ => homology R R (TopCat.of B) k) e) ≫
        HomologicalComplex.homologyMap S.f j = 0 := by
    subst j
    rw [eqToHom_refl,Category.id_comp]
    exact (HomologicalComplex.shortExact_of_degreewise_shortExact S h).δ_comp _ _ _
  have he : boundaryHomSucc R B h d ≫ HomologicalComplex.homologyMap S.f d = 0 := by
    unfold boundaryHomSucc
    rw [Category.assoc]
    exact hz _ (by omega)
  have ht := P202.UniversalCoefficientsCohomology.evaluation_natural R R R S.f
    LinearMap.id d a (boundaryHomSucc R B h d g)
  have heval := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) g
  change HomologicalComplex.homologyMap S.f d (boundaryHomSucc R B h d g) = 0 at heval
  rw [heval,map_zero,map_zero] at ht
  exact ht

lemma monomial_pull (μ : NaturalCohomologyRing.{0,w} R) (f : X ⟶ Y)
    (k : ℕ) (a : ∀ i, H R X (k*i)) (b : ∀ i, H R Y (k*i))
    (h : ∀ i, a i = hPullback R f _ (b i)) (l : List ℕ) (n : ℕ) :
    monomial μ k a l n = hPullback R f n (monomial μ k b l n) := by
  letI := (μ.ring X).gradedRing
  letI := (μ.ring X).algebra
  letI := (μ.ring Y).gradedRing
  letI := (μ.ring Y).algebra
  have e (v : HStar R Y) : μ.pullback f v n = hPullback R f n (v n) := by
    induction v using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add,DFinsupp.add_apply,DFinsupp.add_apply,map_add,ha,hb]
    | of i x =>
      rw [μ.pullback_homogeneous]
      by_cases hi : i = n
      · subst i; simp
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hi),DirectSum.of_eq_of_ne _ _ _ (Ne.symm hi),map_zero]
  unfold monomial
  rw [← e,map_list_prod,List.map_map]
  simp only [Function.comp_def,μ.pullback_homogeneous,h]

open SmoothManifolds TangentBundleData BoundaryOrientationData BundleOperationsData ModelData
open Bundle Filter Topology
open scoped Bundle

private lemma chart_cont {Z : Type w} [TopologicalSpace Z]
    {V W : VBundle ℝ Z} (e : ∀ x, V.E x ≃ₗ[ℝ] W.E x)
    (p : V.Total) (c : Trivialization V.F (π V.F V.E)) (b : Trivialization W.F (π W.F W.E))
    (hc : p.1 ∈ c.baseSet) (hb : p.1 ∈ b.baseSet)
    (f : Z → V.F → W.F)
    (hf : ContinuousAt (fun y : Z × V.F => f y.1 y.2) (p.1,(c p).2))
    (he : ∀ x, x ∈ c.baseSet → x ∈ b.baseSet → ∀ v,
      f x (c ⟨x,v⟩).2 = (b ⟨x,e x v⟩).2) :
    ContinuousAt (fun q : V.Total => (⟨q.1,e q.1 q.2⟩ : W.Total)) p := by
  have hp := c.continuousAt_proj (c.mem_source.mpr hc)
  apply b.continuousAt_of_comp_left hp hb
  have ht := hp.prodMk ((c.continuousAt (c.mem_source.mpr hc)).snd)
  apply (hp.prodMk (hf.comp (f := fun q : V.Total => (q.1,(c q).2)) ht)).congr
  filter_upwards [hp.preimage_mem_nhds (c.open_baseSet.mem_nhds hc),
    hp.preimage_mem_nhds (b.open_baseSet.mem_nhds hb)] with q hq hq'
  have mem : (⟨q.1,e q.1 q.2⟩ : W.Total) ∈ b.source := b.mem_source.mpr hq'
  exact Prod.ext (b.coe_fst mem).symm (he q.1 hq hq' q.2)

private lemma iso_charts {Z : Type w} [TopologicalSpace Z]
    {V W : VBundle ℝ Z} (e : ∀ x, V.E x ≃ₗ[ℝ] W.E x)
    (h : ∀ p : Z, ∃ (c : Trivialization V.F (π V.F V.E))
      (b : Trivialization W.F (π W.F W.E)) (f : Z → V.F → W.F) (g : Z → W.F → V.F),
      p ∈ c.baseSet ∧ p ∈ b.baseSet ∧
      (∀ v, ContinuousAt (fun y : Z × V.F => f y.1 y.2) (p,v)) ∧
      (∀ v, ContinuousAt (fun y : Z × W.F => g y.1 y.2) (p,v)) ∧
      ∀ x, x ∈ c.baseSet → x ∈ b.baseSet → ∀ v,
        f x (c ⟨x,v⟩).2 = (b ⟨x,e x v⟩).2 ∧ g x (b ⟨x,e x v⟩).2 = (c ⟨x,v⟩).2) :
    Nonempty (V.Iso W) := by
  refine ⟨⟨e,continuous_iff_continuousAt.mpr fun p => ?_,
    continuous_iff_continuousAt.mpr fun p => ?_⟩⟩
  · obtain ⟨c,b,f,g,hc,hb,hf,hg,he⟩ := h p.1
    exact chart_cont (V := V) (W := W) e p c b hc hb f (hf _) fun x hx hy v => (he x hx hy v).1
  · obtain ⟨c,b,f,g,hc,hb,hf,hg,he⟩ := h p.1
    apply chart_cont (V := W) (W := V) (fun x => (e x).symm) p b c hb hc g (hg _)
    intro x hx hy v
    simpa only [LinearEquiv.apply_symm_apply] using (he x hy hx ((e x).symm v)).2

variable {M : Type w} [TopologicalSpace M]
    (S : JointTopology.Manifold (d+1) .halfSpace M)
    (B : JointTopology.Manifold d .euclidean (JointTopology.boundary S))

def inc : C(JointTopology.boundary S,M) := ⟨Subtype.val,continuous_subtype_val⟩

lemma tangent_iso (stable : BoundaryStable.stableType.{w}) (hb : IsNaturalBoundary S B)
    (U : TangentBundleStructure B) (Q : TangentRealization U)
    (V : TangentBundleStructure S) (D : TangentRealization V) :
    letI := Q.space.topology
    letI := D.space.topology
    ∀ (P : Comparison.Presentation Q.space.bundle) (T : Comparison.Presentation D.space.bundle),
    Nonempty ((P.V.sum (VBundle.trivial ℝ _ 1)).Iso (T.V.pullback (inc S))) := by
  let := Q.space.topology
  let := D.space.topology
  intro P T
  obtain ⟨_,_,e,_,_,_,h,_⟩ := (stable S).2 B hb U V
  let Z := JointTopology.boundary S
  let r : (Fin 1 → ℝ) ≃ₗ[ℝ] ℝ := LinearEquiv.funUnique (Fin 1) ℝ ℝ
  let E := P.V.sum (VBundle.trivial ℝ Z 1)
  let F := T.V.pullback (inc S)
  let L : ∀ x : Z, E.E x ≃ₗ[ℝ] F.E x := fun x =>
    (((P.e x).symm.prodCongr r).trans (e x)).trans (T.e x.val)
  apply iso_charts (V := E) (W := F) L
  intro p
  obtain ⟨i,hi⟩ := Q.space.bundle.covers p
  obtain ⟨j,hj⟩ := D.space.bundle.covers p.val
  obtain ⟨A,hA⟩ := h i j
  let c : Trivialization E.F (π E.F E.E) :=
    (P.chart i).prod (Bundle.Trivial.trivialization Z (Fin 1 → ℝ))
  let b : Trivialization F.F (π F.F F.E) := (T.chart j).pullback (inc S)
  let G : E.F ≃L[ℝ] (ModelData.Euclidean d × ℝ) := (P.model.prodCongr r).toContinuousLinearEquiv
  let J := T.model.toContinuousLinearEquiv
  have hl := hA p (by rwa [← Q.baseSet]) (by rwa [← D.baseSet])
  refine ⟨c,b,(fun x v => J.symm (A x (G v))),
    (fun x v => G.symm ((A x).inverse (J v))),⟨?_,Set.mem_univ _⟩,?_,?_,?_,?_⟩
  · rwa [P.domain]
  · change p.val ∈ (T.chart j).baseSet
    rwa [T.domain]
  · intro v
    have ha : ContinuousAt A p := hl.1.1
    exact J.symm.continuous.continuousAt.comp
      ((ha.comp continuousAt_fst).clm_apply (G.continuous.continuousAt.comp continuousAt_snd))
  · intro v
    have ha : ContinuousAt (fun x => (A x).inverse) p := hl.2.1.1
    exact G.symm.continuous.continuousAt.comp
      ((ha.comp (f := @Prod.fst Z F.F) (x := (p,v)) continuousAt_fst).clm_apply (J.continuous.continuousAt.comp continuousAt_snd))
  intro x hx hy v
  have hq : x ∈ Q.space.bundle.baseSet i := (P.domain i) ▸ (show x ∈ (P.chart i).baseSet from hx.1)
  have hd : x.val ∈ D.space.bundle.baseSet j := (T.domain j) ▸ (show x.val ∈ (T.chart j).baseSet from hy)
  have hi' : x ∈ i.val.source := by rwa [← Q.baseSet]
  have hj' : x.val ∈ j.val.source := by rwa [← D.baseSet]
  let H := U.fiberCoordinates.equiv i.val i.property x hi'
  let K := V.fiberCoordinates.equiv j.val j.property x.val hj'
  let Y := ((H.symm.prodCongr (LinearEquiv.refl ℝ ℝ)).trans (e x)).trans K
  have eq : A x = Y.toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    rintro ⟨w,t⟩
    change A x (w,t) = K (e x (H.symm w,t))
    simpa only [H,LinearEquiv.apply_symm_apply] using (hA x hi' hj').2.2 (H.symm w) t
  have coord : A x (G (c ⟨x,v⟩).2) = J (b ⟨x,L x v⟩).2 := by
    obtain ⟨w,hw⟩ := (P.e x).surjective v.1
    change A x (P.model (P.chart i ⟨x,v.1⟩).2,r v.2) =
      T.model (T.chart j ⟨x.val,T.e x.val (e x ((P.e x).symm v.1,r v.2))⟩).2
    rw [← hw,LinearEquiv.symm_apply_apply,P.coords i x hq,T.coords j x.val hd,
      Q.coordinates i x hi',D.coordinates j x.val hj']
    exact (hA x hi' hj').2.2 _ _
  constructor
  · exact J.symm_apply_eq.mpr coord
  · apply G.symm_apply_eq.mpr
    rw [← coord,eq,ContinuousLinearMap.inverse_equiv]
    exact Y.toContinuousLinearEquiv.symm_apply_apply _

section Stability
variable {Z : Type w} [TopologicalSpace Z] {E F : VBundle ℝ Z}

private def transport (e : E.Iso F) (r : E.rank = F.rank) (A : Complexification F) :
    Complexification E where
  W := A.W
  rank := A.rank.trans r.symm
  parts := {
    equiv x := (A.parts.equiv x).trans ((e.equiv x).symm.prodCongr (e.equiv x).symm)
    continuous := by
      have h := (FiberBundle.Prod.isInducing_diag F.F F.E F.F F.E).continuous.comp A.parts.continuous
      exact (FiberBundle.Prod.isInducing_diag E.F E.E E.F E.E).continuous_iff.mpr
        ((e.continuous_inv.comp h.fst).prodMk (e.continuous_inv.comp h.snd))
    continuous_inv := by
      have h := (FiberBundle.Prod.isInducing_diag E.F E.E E.F E.E).continuous
      apply A.parts.continuous_inv.comp (f := fun p : (E.sum E).Total =>
        (⟨p.1,(e.equiv p.1 p.2.1,e.equiv p.1 p.2.2)⟩ : (F.sum F).Total))
      exact (FiberBundle.Prod.isInducing_diag F.F F.E F.F F.E).continuous_iff.mpr
        ((e.continuous.comp h.fst).prodMk (e.continuous.comp h.snd)) }
  action := by
    intro x c v
    let f := (e.equiv x).symm
    let z := A.parts.equiv x v
    change (f (A.parts.equiv x (c • v)).1, f (A.parts.equiv x (c • v)).2) =
      (c.re • f z.1 - c.im • f z.2,c.im • f z.1 + c.re • f z.2)
    rw [A.action]
    exact Prod.ext ((map_sub f _ _).trans (congrArg₂ (· - ·) (map_smul f _ _) (map_smul f _ _)))
      ((map_add f _ _).trans (congrArg₂ (· + ·) (map_smul f _ _) (map_smul f _ _)))
  conj := A.conj
  coords := by
    intro x v
    let f := (e.equiv x).symm
    change (f (A.parts.equiv x (A.conj.equiv x v)).1, f (A.parts.equiv x (A.conj.equiv x v)).2) =
      (f (A.parts.equiv x v).1,-f (A.parts.equiv x v).2)
    rw [A.coords]
    exact Prod.ext rfl (map_neg f _)

private def linePull (Z : Type w) [TopologicalSpace Z] :
    (VBundle.trivial ℝ Z 1).Iso ((VBundle.trivial ℝ PUnit.{w+1} 1).pullback
      (ContinuousMap.const Z PUnit.unit)) where
  equiv _ := LinearEquiv.refl ℝ (Fin 1 → ℝ)
  continuous := by
    let p : Z → PUnit.{w+1} := fun _ => PUnit.unit
    let L := VBundle.trivial ℝ PUnit.{w+1} 1
    have h := (Bundle.Trivial.homeomorphProd Z (Fin 1 → ℝ)).continuous
    exact (inducing_pullbackTotalSpaceEmbedding L.F L.E p).continuous_iff.mpr
      (h.fst.prodMk ((Bundle.Trivial.homeomorphProd PUnit.{w+1} (Fin 1 → ℝ)).symm.continuous.comp
        (continuous_const.prodMk h.snd)))
  continuous_inv := by
    let p : Z → PUnit.{w+1} := fun _ => PUnit.unit
    let L := VBundle.trivial ℝ PUnit.{w+1} 1
    have h := (Bundle.Trivial.homeomorphProd PUnit.{w+1} (Fin 1 → ℝ)).continuous.comp
      (Pullback.continuous_lift L.F L.E p)
    exact (Bundle.Trivial.homeomorphProd Z (Fin 1 → ℝ)).symm.continuous.comp
      ((Pullback.continuous_proj L.F L.E p).prodMk h.snd)
end Stability

private lemma restrict_invariant (pos : BoundarySpec.positiveType.{0,w})
    (hc : IsClosed (JointTopology.boundary S)) (hm : IsCompact (Set.univ : Set M))
    (μ : NaturalCohomologyRing.{0,w} R) (k : ℕ)
    (a : ∀ i, H R (TopCat.of (JointTopology.boundary S)) (k*i))
    (b : ∀ i, H R (TopCat.of M) (k*i))
    (h : ∀ i, a i = hPullback R (TopCat.ofHom (inc S)) _ (b i))
    (l : List ℕ) : Invariant S B μ (monomial μ k a l d) := by
  letI := S.topologicalManifold.hausdorff
  intro c A o
  obtain ⟨_,_,⟨u,hu,_⟩,he⟩ := pos R d M _ hc c A (forgetSmooth B) o hm
  obtain ⟨t,_,ht⟩ := he u hu
  refine ⟨u,hu,ends_agree μ _ _ ?_⟩
  rw [← ht,monomial_pull μ _ _ _ _ h]
  exact restricted_zero _ t _ _

private lemma sw_extension
    (real : Characteristic.realType.{w}) (whitney : whitneyRealType.{w})
    (iso : ∀ {Z : Type w} [TopologicalSpace Z] {E F : VBundle ℝ Z},
      E.Iso F → E.rank = F.rank → ∀ (μ : NaturalCohomologyRing.{0,w} (ZMod 2)) (i : ℕ),
        sw μ E i = sw μ F i)
    (component : ∀ {Z : Type w} [TopologicalSpace Z]
      (μ : NaturalCohomologyRing.{0,w} (ZMod 2)) (E : VBundle ℝ Z) (i : ℕ),
      total μ (d := 1) (fun z => z 0) E (1*i) = sw μ E i)
    (constant : ∀ (Y : TopCat.{w}) (n : ℕ) (a : H (ZMod 2) (TopCat.of PUnit.{w+1}) (n+1)),
      hPullback (ZMod 2) (TopCat.ofHom (ContinuousMap.const Y PUnit.unit)) (n+1) a = 0)
    {Z : Type w} [TopologicalSpace Z] (p : C(Z,M))
    (V : VBundle ℝ Z) (W : VBundle ℝ M)
    (e : (V.sum (VBundle.trivial ℝ Z 1)).Iso (W.pullback p))
    (r : (V.sum (VBundle.trivial ℝ Z 1)).rank = (W.pullback p).rank)
    (μ : NaturalCohomologyRing.{0,w} (ZMod 2)) (i : ℕ) :
    sw μ V i = hPullback (ZMod 2) (TopCat.ofHom p) _ (sw μ W i) := by
  letI := (μ.ring (TopCat.of Z)).gradedRing
  let L := VBundle.trivial ℝ Z 1
  let D := VBundle.trivial ℝ PUnit.{w+1} 1
  let f := ContinuousMap.const Z (PUnit.unit : PUnit.{w+1})
  have ht : total μ (d := 1) (fun z => z 0) L = 1 := by
    unfold total
    rw [Finset.sum_eq_zero,add_zero]
    intro j _
    unfold liftCoeff
    rw [← (real μ L).2.2.1 j]
    have hz (m : ℕ) : sw μ L (m+1) = 0 := by
      rw [iso (linePull Z) rfl μ]
      have hz' (k : ℕ) (hk : 0 < k) (a : H (ZMod 2) (TopCat.of PUnit.{w+1}) k) :
          hPullback (ZMod 2) (TopCat.ofHom f) k a = 0 := by
        cases k with
        | zero => omega
        | succ n => exact constant (TopCat.of Z) n a
      exact ((real μ D).2.2.2.2.2 f (m+1)).trans
        (hz' (1*(m+1)) (by omega) (sw μ D (m+1)))
    have hzero : sw μ L (L.rank-j.val) = 0 := by
      obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show L.rank-j.val ≠ 0 by omega)
      rw [hm]
      exact hz m
    exact (congrArg (DirectSum.of _ _) hzero).trans (map_zero _)
  have h := whitney μ V L
  unfold Whitney at h
  rw [ht,mul_one] at h
  refine Eq.trans ?_ ((iso e r μ i).trans ((real μ W).2.2.2.2.2 p i))
  rw [← component,← component,h]

private theorem assemble
    (real : Characteristic.realType.{w}) (whitney : whitneyRealType.{w})
    (iso : ∀ {Z : Type w} [TopologicalSpace Z] {E F : VBundle ℝ Z},
      E.Iso F → E.rank = F.rank → ∀ (μ : NaturalCohomologyRing.{0,w} (ZMod 2)) (i : ℕ),
        sw μ E i = sw μ F i)
    (component : ∀ {Z : Type w} [TopologicalSpace Z]
      (μ : NaturalCohomologyRing.{0,w} (ZMod 2)) (E : VBundle ℝ Z) (i : ℕ),
      total μ (d := 1) (fun z => z 0) E (1*i) = sw μ E i)
    (constant : ∀ (Y : TopCat.{w}) (n : ℕ) (a : H (ZMod 2) (TopCat.of PUnit.{w+1}) (n+1)),
      hPullback (ZMod 2) (TopCat.ofHom (ContinuousMap.const Y PUnit.unit)) (n+1) a = 0)
    (complexificationExists : complexificationExistsType.{w})
    (pontryaginStable : pontryaginStableType.{w})
    (pontryaginNatural : pontryaginNaturalType.{w}) : numbersType.{w} := by
  intro n W _ T hm
  dsimp only
  obtain ⟨hc,⟨A⟩,_,⟨c,_⟩,_⟩ := BoundaryClass.geometry _ W T
  obtain ⟨o,ho,_⟩ := (BoundaryClass.canonical _ _ A).2
  refine ⟨⟨BoundarySpec.underlying c⟩,⟨A,⟨⟨o,ho⟩⟩⟩,(BoundaryStable.stable T).1,?_⟩
  intro B hb U Q
  let := Q.space.topology
  intro P l
  obtain ⟨V⟩ := TangentResults.tangent.1 T
  obtain ⟨D⟩ := TangentResults.tangent.2 T V
  let := D.space.topology
  obtain ⟨J,_⟩ := Comparison.present D.space.bundle _ (LinearEquiv.refl ℝ _)
  obtain ⟨e⟩ := tangent_iso T B BoundaryStable.stable hb U Q V D P J
  let p := inc T
  let L := VBundle.trivial ℝ (JointTopology.boundary T) 1
  have r : (P.V.sum L).rank = (J.V.pullback p).rank := by
    change Module.finrank ℝ (P.V.F × (Fin 1 → ℝ)) = Module.finrank ℝ J.V.F
    rw [Module.finrank_prod,P.model.finrank_eq,J.model.finrank_eq]
    simp [ModelData.Euclidean]
  constructor
  · intro μ _
    refine restrict_invariant T B BoundaryClass.positive hc hm μ 1 _ (sw μ J.V) ?_ l
    intro i
    exact sw_extension real whitney iso component constant
      p P.V J.V e r μ i
  · intro μ C _
    obtain ⟨D'⟩ := complexificationExists J.V
    obtain ⟨K⟩ := complexificationExists (J.V.pullback p)
    refine restrict_invariant T B BoundaryClass.positive hc hm μ 4 _ (pontryaginValue μ D') ?_ l
    intro i
    exact (pontryaginStable μ C 1 (transport e r K) i).symm.trans
      ((pontryaginNatural μ D' D' i).2 p K)


theorem numbers : numbersType.{w} :=
  assemble Characteristic.real whitneyReal
    (fun t h ν j => ProjectiveIso.classes_eq t h ν one_pos real_scalarSign
      (Characteristic.real ν _) (Characteristic.real ν _) j)
    (fun ν E j => total_component ν (d := 1) (fun z => z 0) E one_pos j)
    (fun Y m a => BLerayLocal.const_positive (U := TopCat.of PUnit.{w+1}) PUnit.unit Y m a)
    complexificationExists pontryaginStable pontryaginNatural

end JointTopology.Bordism
