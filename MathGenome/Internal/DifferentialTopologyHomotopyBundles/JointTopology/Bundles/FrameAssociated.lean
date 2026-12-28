import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.FrameAssociated
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_2
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Induced
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleOperations
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.FrameAssociated
open SmoothManifolds.ModelData SmoothManifolds.BundleData Frames FrameEquivalence
open Specs.Geo0702.Core.Principal
open SmoothManifolds.FrameData SmoothManifolds.BundleOperations SmoothManifolds.QuotientBundles
open Filter Topology Bundle
open private smooth_comp smooth_to_open smooth_of_restrictions smooth_pair from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {n d r s t : ℕ} {X P G K Z : Type} [TopologicalSpace X] [TopologicalSpace P]
  [TopologicalSpace G] [Group G] [RCLike K] [TopologicalSpace Z]
  {S : Manifold n .euclidean X} {L : Manifold d .euclidean G} {H : LieStructure L}
  (B : SmoothPrincipalBundle S L H P) {ρ : G →* GeneralLinear K r}
  {V : VBundle K X} {m : Option V.Metric} (J : Link ρ B.toPrincipalBundle V m)
  (e : Std K r ≃L[ℝ] Euclidean s) {T : Manifold t .euclidean Z}
private def Test (ρ : G →* GeneralLinear K r) (L : Manifold d .euclidean G) : Prop :=
  ∀ {t : ℕ} {Z : Type} [TopologicalSpace Z] (T : Manifold t .euclidean Z)
      (f : Z → G), IsSmooth T L f ↔ ∀ v, SmoothOnBase T (fun z => ρ (f z) v) Set.univ
private def realRep (ρ : G →* GeneralLinear K r) : G →* (Std K r ≃ₗ[ℝ] Std K r) where
  toFun g := (ρ g).restrictScalars ℝ
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

private def mat (ρ : G →* GeneralLinear K r) (g : G) : Euclidean s →L[ℝ] Euclidean s :=
  (e.symm.trans (((realRep ρ g).toContinuousLinearEquiv).trans e)).toContinuousLinearMap

-- Assemble the real matrix from its columns, including the empty matrix.
private lemma matrixSmooth (test : Test ρ L) (f : Z → G) (hf : IsSmooth T L f) (z : Z) :
    VectorSmoothAt T.smoothStructure.val (fun y => mat e ρ (f y)) z := by
  have eq (g : G) : columnOperator (fun j => mat e ρ g (Pi.single j 1)) = mat e ρ g := by
    ext v j
    rw [columnOperator_apply]
    have h : (∑ i, v i • (Pi.single i 1 : Euclidean s)) = v := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    simp_rw [← map_smul, ← map_sum, h]
  rw [show (fun y => mat e ρ (f y)) = (fun y => columnOperator
      (fun j => mat e ρ (f y) (Pi.single j 1))) from funext fun y => (eq _).symm]
  apply columnOperator_smooth
  intro j
  have h : VectorSmoothAt T.smoothStructure.val
      (fun y => ρ (f y) (e.symm (Pi.single j 1))) z :=
    (test T f).mp hf _ z (Set.mem_univ _)
  exact h.postcomp e.contDiff

open Specs.Geo0702.Core.AssociatedBundle
-- Apply the column test on the product manifold to get a smooth action.
private lemma realize (test : Test ρ L) :
    ∃ hc : Continuous (fun z : G × Std K r => realRep ρ z.1 z.2),
      Nonempty (SmoothRealization B.toPrincipalBundle
        (𝕜 := ℝ) (F := Std K r) ⟨realRep ρ,hc⟩ S e) := by
  have hc : Continuous (mat e ρ) := continuous_iff_continuousAt.mpr fun g =>
    (matrixSmooth e test id (SmoothManifolds.manifoldContDiff_id _ _ L.smoothStructure.property.1) g).1
  let R : Specs.Geo0702.Core.AssociatedBundle.Representation ℝ G (Std K r) :=
    ⟨realRep ρ, by
      apply (e.symm.continuous.comp ((hc.comp continuous_fst).clm_apply
        (e.continuous.comp continuous_snd))).congr
      intro z
      change e.symm (e (ρ z.1 (e.symm (e z.2)))) = ρ z.1 z.2
      rw [e.symm_apply_apply, e.symm_apply_apply]⟩
  obtain ⟨U,hU⟩ := Geo0702.AssociatedBundle.standardModel s
  refine ⟨R.continuous_apply,Geo0702.AssociatedBundle.smoothReal B R e U hU ?_⟩
  obtain ⟨C⟩ := SmoothManifolds.exists_euclidean_productCoordinates d s
  let W := principalProduct L U C
  refine ⟨C,W.manifold,W.atlas_eq,?_⟩
  obtain ⟨h1,h2,_⟩ := SmoothManifolds.differential_product L U C W.manifold W.atlas_eq
  intro z
  have hv : VectorSmoothAt W.manifold.smoothStructure.val Prod.snd z :=
    ⟨(h2 z).1,fun c hc hz => (h2 z).2 c hc (fiberChart s) hU hz (Set.mem_univ _)⟩
  have h := (matrixSmooth e test Prod.fst h1 z).clm_apply hv
  obtain ⟨c,hc,hz⟩ := W.manifold.smoothStructure.property.1.1 z
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart _ _ _
    W.manifold.smoothStructure.property.1 U.smoothStructure.property.1 _ _).mpr
  exact ⟨h.1,c,hc,fiberChart s,hU,hz,Set.mem_univ _,h.2 c hc hz⟩

open private mk_eq_chartPoint from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.AssociatedBundle
section Transfer
variable {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean s) E)]
  (D : SmoothVectorBundle S s B.charts E)
  (q : TotalSpace (Euclidean s) E ≃ₜ V.Total)
  (dom : ∀ i, D.baseSet i = i.val.baseSet)
  (rep : ∀ (i : B.charts) (x : i.val.baseSet) v,
    q ⟨x.val,(D.trivialization i).symm x.val (e v)⟩ = J.ev (i.val.section x) v)

include dom rep in
-- In one chart at x the quotient identification is a composite of linear equivalences.
private lemma fiberwise :
    letI : ∀ x, Module ℝ (V.E x) := fun _ => Module.compHom _ (algebraMap ℝ K)
    ∀ x, ∃ a : V.E x ≃ₗ[ℝ] E x, ∀ v, q ⟨x,a v⟩ = ⟨x,v⟩ := by
  let : ∀ x, Module ℝ (V.E x) := fun _ => Module.compHom _ (algebraMap ℝ K)
  intro x
  obtain ⟨i,hi⟩ := D.covers x
  let y : i.val.baseSet := ⟨x,dom i ▸ hi⟩
  obtain ⟨b,hb,_⟩ := J.linear x _ (i.val.section_proj y)
  let : IsScalarTower ℝ K (V.E x) := ⟨fun a c v => by
    change (a • c) • v = (algebraMap ℝ K a) • (c • v)
    rw [Algebra.smul_def,mul_smul]⟩
  let a := ((b.symm.restrictScalars ℝ).trans e.toLinearEquiv).trans
    (D.fiberCoordinates i x hi).symm
  refine ⟨a,fun v => ?_⟩
  change q ⟨x,(D.fiberCoordinates i x hi).symm (e (b.symm v))⟩ = _
  rw [D.fiberCoordinates_symm_apply]
  exact (rep i y (b.symm v)).trans (by rw [hb,b.apply_symm_apply])

include dom rep in
private lemma transport :
    letI : ∀ x, Module ℝ (V.E x) := fun _ => Module.compHom _ (algebraMap ℝ K)
    ∃ top : TopologicalSpace (TotalSpace (Euclidean s) V.E),
      letI := top
      ∃ (D' : SmoothVectorBundle S s B.charts V.E)
        (h : TotalSpace (Euclidean s) V.E ≃ₜ V.Total),
        (∀ x v, h ⟨x,v⟩ = ⟨x,v⟩) ∧
        (∀ i, D'.baseSet i = i.val.baseSet) ∧
        (∀ (i : B.charts) (x : i.val.baseSet) v,
          J.ev (i.val.section x) v = ⟨x.val,(D'.trivialization i).symm x.val (e v)⟩) := by
  let : ∀ x, Module ℝ (V.E x) := fun _ => Module.compHom _ (algebraMap ℝ K)
  choose a ha using fiberwise B J e D q dom rep
  let := Transport.topology (r := s) a
  let h := (Transport.homeomorph (r := s) a).trans q
  refine ⟨_,Transport.bundle D a,h,ha,dom,?_⟩
  intro i x v
  have hx : x.val ∈ D.baseSet i := by rw [dom]; exact x.property
  change _ = (⟨x.val,(Transport.trivialization D a i).symm x.val (e v)⟩ : V.Total)
  rw [Transport.trivialization_symm D a i x.val hx, ← ha, LinearEquiv.apply_symm_apply]
  exact (rep i x v).symm
end Transfer

private lemma inChart (hc : Continuous (fun z : G × Std K r => realRep ρ z.1 z.2))
    (i : B.charts) (p : P) (hp : B.proj p ∈ i.val.baseSet) (v : Std K r) :
    J.ev p v = J.ev (i.val.section ⟨B.proj p,hp⟩)
      (ρ (i.val.trivialization ⟨p,hp⟩).2 v) := by
  let R : Specs.Geo0702.Core.AssociatedBundle.Representation ℝ G (Std K r) := ⟨realRep ρ,hc⟩
  obtain ⟨q,hq⟩ := J.quotient
  rw [← hq, ← hq]
  exact congrArg q (mk_eq_chartPoint B.toPrincipalBundle R i p hp v)

section Plots
variable {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean s) E)]
  (D : SmoothVectorBundle S s B.charts E)
  (w : P → Std K r → TotalSpace (Euclidean s) E)
  (dom : ∀ i, D.baseSet i = i.val.baseSet)
  (base : ∀ p v, (w p v).proj = B.proj p)
  (coord : ∀ (i : B.charts) (p : P) (hp : B.proj p ∈ i.val.baseSet) v,
    (D.trivialization i (w p v)).2 = e (ρ (i.val.trivialization ⟨p,hp⟩).2 v))
  (test : Test ρ L)

include dom base coord test in
private lemma joint (p : Z → P) (hp : IsSmooth T B.totalManifold p)
    (v : Z → Std K r) (hv : SmoothOnBase T v Set.univ) :
    IsSmooth T D.totalManifold (fun z => w (p z) (v z)) := by
  have hb := smooth_comp hp B.smooth_proj
  let U (i : B.charts) := (B.proj ∘ p) ⁻¹' i.val.baseSet
  have ho (i) : IsOpen (U i) := i.val.isOpen_baseSet.preimage
    (continuous_iff_continuousAt.mpr fun z => (hb z).1)
  have covers (z) : ∃ i, z ∈ U i := by
    obtain ⟨i,hi,hz⟩ := B.covers (B.proj (p z))
    exact ⟨⟨i,hi⟩,hz⟩
  apply smooth_of_restrictions U ho covers
  intro i
  let N := openManifold T (U i) (ho i)
  have hι : IsSmooth N T Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold T (U i) (ho i)).choose_spec.2.2
  let g := fun z : U i => (i.val.trivialization ⟨p z.val,z.property⟩).2
  have hg : IsSmooth N L g := Geo0702.Holonomy.Induced.smooth_group_coordinate B i _
    (smooth_comp hι hp) (fun z => z.property)
  intro z
  have hv' : VectorSmoothAt N.smoothStructure.val (fun y => v y.val) z :=
    VectorSmoothAt.comp (f := v) (g := Subtype.val) T.smoothStructure.property.1.1
      (hv _ (Set.mem_univ _)) (hι z)
  have hs := (matrixSmooth e test g hg z).clm_apply (hv'.postcomp e.contDiff)
  refine SmoothManifolds.Frames.smoothAt_from_trivialization D N.smoothStructure.property.1
    (h := fun y : U i => B.proj (p y.val)) i ?_ (smooth_comp hι hb z) hs
    (fun y => base _ _) ?_
  · rw [dom]; exact z.property
  · apply Eventually.of_forall
    intro y
    change (D.trivialization i (w (p y.val) (v y.val))).2 =
      e (ρ (g y) (e.symm (e (v y.val))))
    rw [e.symm_apply_apply]
    exact coord i _ y.property _

include dom base coord test in
-- Evaluation at zero recovers the base. In each chart the other evaluations
-- recover the group map by the reverse implication of the representation test.
private lemma detect (p : Z → P)
    (hw : ∀ v, IsSmooth T D.totalManifold (fun z => w (p z) v)) :
    IsSmooth T B.totalManifold p := by
  have hb : IsSmooth T S (B.proj ∘ p) := by
    rw [show B.proj ∘ p = TotalSpace.proj ∘ (fun z => w (p z) 0) from
      funext fun z => (base _ _).symm]
    exact smooth_comp (f := fun z => w (p z) 0) (g := TotalSpace.proj) (hw 0) D.projection_smooth
  let U (i : B.charts) := (B.proj ∘ p) ⁻¹' i.val.baseSet
  have ho (i) : IsOpen (U i) := i.val.isOpen_baseSet.preimage
    (continuous_iff_continuousAt.mpr fun z => (hb z).1)
  have covers (z) : ∃ i, z ∈ U i := by
    obtain ⟨i,hi,hz⟩ := B.covers (B.proj (p z))
    exact ⟨⟨i,hi⟩,hz⟩
  apply smooth_of_restrictions U ho covers
  intro i
  let N := openManifold T (U i) (ho i)
  have hι : IsSmooth N T Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold T (U i) (ho i)).choose_spec.2.2
  let a := fun z : U i => (⟨p z.val,z.property⟩ : B.proj ⁻¹' i.val.baseSet)
  let g := fun z => (i.val.trivialization (a z)).2
  have hg : IsSmooth N L g := by
    apply (test N g).mpr
    intro v z _
    have hz : (w (p z.val) v).proj ∈ D.baseSet i := by
      rw [base,dom]; exact z.property
    have h := VectorSmoothAt.comp (g := fun y : U i => w (p y.val) v)
      (f := fun u => (D.trivialization i u).2)
      D.totalManifold.smoothStructure.property.1.1
      (SmoothManifolds.Frames.trivializationCoordinates_smoothAt D i _ hz)
      (smooth_comp hι (hw v) z)
    apply (h.postcomp e.symm.contDiff).congr
    apply Eventually.of_forall
    intro y
    change e.symm (D.trivialization i (w (p y.val) v)).2 = ρ (g y) v
    rw [coord i _ y.property,e.symm_apply_apply]
  obtain ⟨W,_,hW⟩ := B.smooth_charts i.val i.property
  have h1 := smooth_to_open i.val.isOpen_baseSet _ (smooth_comp hι hb) (fun z => z.property)
  have hfst : IsSmooth N (openManifold S _ i.val.isOpen_baseSet)
      (fun z => (i.val.trivialization (a z)).1) := by
    convert h1 using 1
    exact funext fun z => Subtype.ext (i.val.over_base (a z))
  have ht := (SmoothManifolds.exists_openSubset_smoothManifold B.totalManifold _
    (i.val.isOpen_baseSet.preimage B.continuous_proj)).choose_spec.2.2
  have he := smooth_comp (smooth_comp (smooth_pair W _ _ hfst hg) hW) ht
  convert he using 1
  exact funext fun z => (congrArg Subtype.val (i.val.trivialization.symm_apply_apply (a z))).symm
end Plots

theorem result : statement := by
  intro n d r X P G K _ _ _ _ _ S L H B ρ test V m J
  let s := Module.finrank ℝ (Std K r)
  obtain ⟨e⟩ := Geo0702.AssociatedBundle.realCoordinates (Std K r)
  obtain ⟨hc,⟨A⟩⟩ := realize B e (ρ := ρ) test
  let := A.topology
  let := A.addCommGroup
  let := A.module
  obtain ⟨u,hu⟩ := J.quotient
  let q := A.toQuotient.trans u
  have rep (i : B.charts) (x : i.val.baseSet) (v : Std K r) :
      q ⟨x.val,(A.bundle.trivialization i).symm x.val (e v)⟩ = J.ev (i.val.section x) v := by
    change u (A.toQuotient _) = _
    rw [A.chart_rep]
    exact hu _ _
  let : ∀ x, Module ℝ (V.E x) := fun _ => Module.compHom _ (algebraMap ℝ K)
  obtain ⟨top,D,h,over,dom,sectionEq⟩ := transport B J e A.bundle q A.chart_domain rep
  let := top
  refine ⟨s,e.toLinearEquiv,top,D,h,over,dom,sectionEq,?_⟩
  let w := fun p v => h.symm (J.ev p v)
  have inv (x) (v : V.E x) : h.symm ⟨x,v⟩ = ⟨x,v⟩ :=
    h.symm_apply_eq.mpr (over x v).symm
  have base (p v) : (w p v).proj = B.proj p := by
    obtain ⟨a,ha,_⟩ := J.linear _ p rfl
    rw [show w p v = _ from congrArg h.symm (ha v),inv]
  have coord (i : B.charts) (p : P) (hp : B.proj p ∈ i.val.baseSet) (v : Std K r) :
      (D.trivialization i (w p v)).2 = e (ρ (i.val.trivialization ⟨p,hp⟩).2 v) := by
    have hi : B.proj p ∈ (D.trivialization i).baseSet := by
      rw [D.trivialization_baseSet, dom]; exact hp
    unfold w
    rw [inChart B J hc i p hp,sectionEq,inv,Trivialization.apply_mk_symm _ hi]
  intro t Z _ T p
  have hj := joint B e (T := T) D w dom base coord test p
  refine ⟨⟨fun hp v => hj hp (fun _ => v) ?_,detect B e (T := T) D w dom base coord test p⟩,hj⟩
  exact fun z _ => VectorSmoothAt.const _ _ z

end JointTopology.Bundles.FrameAssociated
