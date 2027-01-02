import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD01_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolTriples
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.OrderChange
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Quantize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RadialSeams
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SmoothSplitSymbol
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.OrderSymbolClass

noncomputable section
namespace IndexGeometry.GEO12.D01_01
open IndexGeometry.TOP05 RelativeKSpec SymbolSpec ExpandedFA.Fredholm
set_option maxHeartbeats 1200000
variable {M : Manifold} {D T : SmoothBundle M ℂ}

theorem prove_reduction : reduction := by
  intro M hM D T m P σ ep hp g d ν h U V
  obtain ⟨Q,hq,eq,hs⟩ := OrderChange.quantization hM D g ν h (-m)
  obtain ⟨⟨τ,ht,he⟩,hc⟩ := OrderChange.composition (A := U) (B := V) hM g ν h hq eq hs hp ep
  rw [add_neg_cancel] at ht
  refine ⟨Q,hq,eq,hs,?_,⟨τ,ht,he⟩,?_⟩
  · obtain ⟨a,ha,ia⟩ := ep
    obtain ⟨b,hb,ib⟩ := eq
    have hc' := LocalCalculus.composition hM hb ha
    rw [add_neg_cancel] at hc'
    exact ⟨_,hc',fun x ξ hn => (ia x ξ hn).comp (ib x ξ hn)⟩
  · intro s
    have H := hc s
    rw [add_neg_cancel_right] at H
    exact H

section Descent
variable {C : SymbolSpec.Model M}

/-- The three analytic checks on smooth representatives needed for descent. -/
structure Laws (f : Symbol C → ℤ) : Prop where
  sum : ∀ a b c, SymbolSpec.Sum a b c → f c = f a + f b
  unit : ∀ a, Identity a → f a = 0
  path : ∀ (a b : Symbol C) (l : BaseIso a.P b.P) (r : BaseIso a.Q b.Q)
    (H : PathIso C a.even a.odd), SmoothPath C a.P a.Q H →
    (∀ p, H.e (p,0) = a.u.e p) →
    (∀ p v, r.e _ (H.e (p,1) v) = b.u.e p (l.e _ v)) → f a = f b

lemma Laws.invariant {f : Symbol C → ℤ} (h : Laws f) {a b : Symbol C}
    (e : Equivalent a b) : f a = f b := by
  obtain ⟨c,d,s,t,hc,hd,hs,ht,l,r,H,hH,h0,h1⟩ := e
  have w := h.path s t l r H hH h0 h1
  rwa [h.sum _ _ _ hs,h.sum _ _ _ ht,h.unit _ hc,h.unit _ hd,add_zero,add_zero] at w

theorem descend (hM : Closed M) (f : Symbol C → ℤ) (h : Laws f) :
    ∃ ind : Classes (A C) → ℤ, (∀ a b, ind (add a b) = ind a + ind b) ∧
      ∀ a t, Realizes a t → ind (mk t) = f a := by
  obtain ⟨_,sum,realSum,rel,_⟩ := Support.SymbolTriples.relations hM C
  choose a w hw hr using Support.SymbolTriples.representation hM C
  have resp (t u : Triple (A C)) (e : Rel t u) : f (a t) = f (a u) :=
    h.invariant ((rel _ _ _ _ (hw t) (hw u)).mp ((hr t).symm.trans (e.trans (hr u))))
  let ind : Classes (A C) → ℤ := Quotient.lift (s := tripleSetoid (A C))
    (fun t => f (a t)) resp
  have val (b : Symbol C) (t : Triple (A C)) (hb : Realizes b t) : ind (mk t) = f b :=
    h.invariant ((rel _ _ _ _ (hw t) hb).mp (hr t).symm)
  refine ⟨ind,?_,val⟩
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro t u
  obtain ⟨c,hc⟩ := sum (a t) (a u)
  exact (resp _ _ (Rel.add (hr t) (hr u))).trans
    ((val _ _ (realSum _ _ _ _ _ (hw t) (hw u) hc)).trans (h.sum _ _ _ hc))
/-- Transport from the disk presentation along the comparison with compact support. -/
theorem transportIndex {G : Type*} [AddCommGroup G]
    (e : Classes (A C) ≃ G) (he : ∀ a b, e (add a b) = e a + e b)
    (ind : Classes (A C) → ℤ) (hi : ∀ a b, ind (add a b) = ind a + ind b) :
    ∃ I : G →+ ℤ, ∀ a, I (e a) = ind a := by
  let F := ind ∘ e.symm
  have hf (a b : G) : F (a+b) = F a + F b := by
    obtain ⟨x,rfl⟩ := e.surjective a
    obtain ⟨y,rfl⟩ := e.surjective b
    simp only [F,Function.comp_apply,← he,Equiv.symm_apply_apply,hi]
  have hz : F 0 = 0 := by
    have h := hf 0 0
    rw [zero_add] at h
    exact (add_left_cancel (show F 0 + F 0 = F 0 + 0 by rw [← h,add_zero]))
  exact ⟨⟨⟨F,hz⟩,hf⟩,fun a => show ind (e.symm (e a)) = _ by rw [e.symm_apply_apply]⟩
end Descent

section Analysis
open Psi EllipticRegularity
variable {d : PositiveDensity M} {U : Sobolev.Partition D Set.univ}
    {V : Sobolev.Partition T Set.univ} {s m : ℝ}
    {X : Sobolev.Scale.Model d U (s+m)} {Y : Sobolev.Scale.Model d V s}

lemma equalSymbol (hM : Closed M) {ν : Sobolev.DensityMeasure d}
    {P Q : Action D T} {σ : Psi.Symbol D T}
    (hp : PrincipalSymbol m P σ) (hq : PrincipalSymbol m Q σ)
    {L K : X.V →L[ℂ] Y.V} (hl : ExtendsAction ν X Y P L) (hk : ExtendsAction ν X Y Q K)
    (fl : IsFredholm L) (fk : IsFredholm K) :
    fredholmIndex L fl = fredholmIndex K fk := by
  obtain ⟨R,hr,cr⟩ := Quantize.compact hM ν X Y
    (.inr ⟨_,LocalCalculus.remainder hM hp hq,by linarith⟩)
  rw [uniqueExtension hM hr (Quantize.extensionSub hM ν X Y hl hk)] at cr
  obtain ⟨hf,hi⟩ := IndexGeometry.AN10.Fredholm.compactPerturbation K fk (L-K)
    ((ExpandedFA.Compactness.compact_iff_isCompactOperator _).mpr cr)
  have e : K + (L-K) = L := by abel
  rw [fredholmIndex_eq_native,fredholmIndex_eq_native,e] at hi
  rwa [fredholmIndex_eq_native,fredholmIndex_eq_native]

lemma pathIndex (hM : Closed M) {ν : Sobolev.DensityMeasure d}
    {σ : ℝ → Psi.Symbol D T} (hσ : Psi.SmoothPath m σ)
    (hinv : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ξ, ξ ≠ 0 → Function.Bijective (σ t x ξ))
    {P Q : Action D T} (hp : PrincipalSymbol m P (σ 0)) (hq : PrincipalSymbol m Q (σ 1))
    {L K : X.V →L[ℂ] Y.V} (hl : ExtendsAction ν X Y P L) (hk : ExtendsAction ν X Y Q K)
    (fl : IsFredholm L) (fk : IsFredholm K) :
    fredholmIndex L fl = fredholmIndex K fk := by
  obtain ⟨R,hr,hpath⟩ := Quantize.homotopy hM hσ
  let family (r : ℝ) := ∀ W : Sobolev.Scale.Model d V r,
    ∃ F : ℝ → X.V →L[ℂ] W.V, ContinuousOn F (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, ExtendsAction ν X W (R t) (F t)
  have hh : family s := (congrArg family (add_sub_cancel_right s m)).mp (hpath ν X)
  obtain ⟨F,hc,he⟩ := hh Y
  have hf (t : unitInterval) : IsFredholm (F t) := by
    obtain ⟨W,hw,fw,_⟩ := C01_04.fredholmMap hM
      ⟨_,hr t t.property,hinv t t.property⟩ ν X Y
    rwa [← uniqueExtension hM hw (he t t.property)]
  have hi := IndexGeometry.AN10.Fredholm.homotopy (fun t : unitInterval => F t)
    (continuousOn_iff_continuous_restrict.mp hc) hf 0 1
  exact (equalSymbol hM hp (hr 0 (0 : unitInterval).property) hl
    (he 0 (0 : unitInterval).property) fl (hf 0)).trans
    (hi.trans (equalSymbol hM (hr 1 (1 : unitInterval).property) hq
      (he 1 (1 : unitInterval).property) hk (hf 1) fk))
end Analysis

theorem compactSupportIndex (hM : Closed M) {C : SymbolSpec.Model M}
    (ind : Classes (A C) → ℤ) (hi : ∀ a b, ind (add a b) = ind a + ind b) :
    ∃ (_ : T2Space C.V.Total) (_ : LocallyCompactSpace C.V.Total)
      (e : Classes (A C) ≃ BundleKSpec.compactSupport 0 C.V.Total)
      (I : BundleKSpec.compactSupport 0 C.V.Total →+ ℤ),
      (∀ a b, e (add a b) = e a + e b) ∧ ∀ a, I (e a) = ind a := by
  obtain ⟨ht,hl,hc,h,j,_,_,_,_,e,t,_,_,_,ha,_⟩ := Support.SymbolTriples.comparison hM C
  let k := t.trans e.symm.toEquiv
  have hk (a b) : k (add a b) = k a + k b := by
    change e.symm (t (add a b)) = e.symm (t a) + e.symm (t b)
    rw [ha,map_add]
  obtain ⟨I,hI⟩ := transportIndex k hk ind hi
  exact ⟨ht,hl,k,I,hk,hI⟩

lemma ofOrderZero (hM : Closed M) {m : ℝ} {P : Psi.Action D T} {σ : Psi.Symbol D T}
    (ep : Psi.Elliptic m P) (hp : Psi.PrincipalSymbol m P σ)
    (g : RiemannianMetric M) (h : D.Metric) {n : ℤ}
    (hz : ∀ (R : Psi.Action D T) (τ : Psi.Symbol D T),
      Psi.Elliptic 0 R → Psi.PrincipalSymbol 0 R τ →
      (∀ x (ξ : Cotangent M x), ξ (Geometry.sharp g x ξ) = 1 → τ x ξ = σ x ξ) →
      HasIndex 0 R n) : HasIndex m P n := by
  intro d ν U V s Y Z
  obtain ⟨Q,_,_,_,er,⟨τ,hr,he⟩,hc⟩ := prove_reduction hM ep hp g ν h U V
  obtain ⟨X⟩ := Sobolev.Scale.model_exists (d := d) hM U s
  obtain ⟨L,K,_,hk,hw,_,fk,fw,hi⟩ := hc s X Y Z
  have h0 := hz _ τ er hr he ν U V s
  rw [add_zero] at h0
  obtain ⟨W,hW,fW,iW⟩ := h0 X Z
  obtain rfl := EllipticRegularity.uniqueExtension hM hW hw
  exact ⟨K,hk,fk,hi.symm.trans iW⟩
section Clutching
variable {C : SymbolSpec.Model M} {E F : B M}

def fiberIso (e : E.Iso F) (x : M) : E.Fiber x ≃ₗ[ℂ] F.Fiber x where
  toFun := e.hom.linear x
  invFun := e.inv.linear x
  left_inv := e.left x
  right_inv := e.right x
  map_add' := map_add _
  map_smul' := map_smul _

def compareOver {U V : Family (Ball C)}
    (l : Identification U (single E) (ContinuousMap.id _) (πd C))
    (r : Identification V (single F) (ContinuousMap.id _) (πd C))
    (e : E.Iso F) :
    Identification U V (ContinuousMap.id _) (ContinuousMap.id _) where
  e x := (l.e x).trans ((fiberIso e (πd C x)).trans (r.e x).symm)
  cont := by
    intro Z _ y v hv
    apply r.back y
    exact e.hom.continuous.comp (show Continuous (fun z => E.point (πd C (y z))
      (l.e (y z) (v z))) from l.cont y v hv)
  back := by
    intro Z _ y v hv
    apply l.back y
    exact e.inv.continuous.comp (show Continuous (fun z => F.point (πd C (y z))
      (r.e (y z) (v z))) from r.cont y v hv)

lemma clutches_unique {σ : Psi.Symbol D T} {t w : Triple (A C)}
    (ht : Clutches C σ t) (hw : Clutches C σ w) : Rel t w := by
  obtain ⟨E,F,i,j,u,⟨l,r,he⟩,hu⟩ := ht
  obtain ⟨G,H,k,m,v,⟨a,b,hf⟩,hv⟩ := hw
  obtain ⟨e,ce⟩ := Forget.Proof.compare i k
  obtain ⟨f,cf⟩ := Forget.Proof.compare j m
  refine Rel.iso ⟨compareOver l a e,compareOver r b f,?_⟩
  intro p z
  apply (b.e p.val).injective
  change b.e p.val ((b.e p.val).symm (f.hom.linear (πs C p) (r.e p.val (t.seam.e p z)))) =
    b.e p.val (w.seam.e p ((a.e p.val).symm (e.hom.linear (πs C p) (l.e p.val z))))
  erw [LinearEquiv.apply_symm_apply,he,hf,LinearEquiv.apply_symm_apply]
  obtain ⟨x,hx⟩ := (i.identify (πs C p)).surjective (l.e p.val z)
  erw [← hx,ce,hu,hv,cf]

/-- Smooth the actual seam with any chosen smooth summand structures. -/
lemma smoothRepresentative (hM : Closed M) (u : Seam C E F)
    (P : Summand E) (Q : Summand F) {t : Triple (A C)}
    (ht : Represents C E F t u) :
    ∃ (v : Seam C E F) (hv : SmoothSeam C P Q v) (H : PathIso C E F)
      (w : Triple (A C)), Ends C H u v ∧ Realizes (D := C) ⟨E,F,P,Q,v,hv⟩ w ∧ Rel t w := by
  obtain ⟨v,H,hv,he⟩ := Support.SymbolTriples.smoothing hM C P Q u
  have hw := Support.SymbolTriples.realize C v
  exact ⟨v,hv,H,_,he,hw,Support.SymbolTriples.path C ht hw H he⟩

lemma elementaryIndex (hM : Closed M) {f : Symbol C → ℤ} (hf : Laws f)
    {a : Symbol C} {t : Triple (A C)} (ha : Realizes a t)
    (he : ∃ l : Identification (single a.even) (single a.odd) (πd C) (πd C),
      ∀ p : S C, a.u.e p = l.e p.val) : f a = 0 := by
  obtain ⟨b,hb,e⟩ := (Support.SymbolTriples.relations hM C).2.2.2.2 a t ha he
  exact (hf.invariant e).trans (hf.unit b hb)

end Clutching

open OrderSymbolClass (eta eta_ne chartValue_cont)

section Boundary
open scoped Topology Manifold ContDiff
open Support.SymbolTriples Forget.Proof JointExpansions.AN19
variable (C : SymbolSpec.Model M)

lemma coord_iff {E : B M} (l : Forget.Underlying D E)
    {Z : Type} [TopologicalSpace Z] (x : C(Z,M)) (v : ∀ z, D.fiber (x z))
    (a : M) (z : Z) (hz : x z ∈ D.patch a) :
    ContinuousAt (fun t => E.point (x t) (l.identify _ (v t))) z ↔
    ContinuousAt (fun t => D.coord a (x t) (v t)) z := by
  let g := fun y => (⟨y,l.level y⟩ : Level E.rank l.n)
  let f : Z → (E.part l.n).Total := fun t => ⟨g (x t),frame l.charts (x t) (v t)⟩
  let e := PlaneBundle.chart (E.part l.n) (g a)
  have dom : f z ∈ e.source := e.mem_source.mpr (l.charts.domain a _ hz)
  have eq : (fun t => (e (f t)).2) =ᶠ[𝓝 z] fun t => l.charts.model (D.coord a (x t) (v t)) := by
    filter_upwards [x.continuous.continuousAt ((D.opened a).mem_nhds hz)] with t ht
    exact readFrame l.charts _ _ ht _
  simp_rw [point_frame]
  erw [← (Topology.IsEmbedding.sigmaMk («σ» := fun n => (E.part n).Total)
    (i := l.n)).isInducing.continuousAt_iff (f := f)]
  constructor
  · intro hf
    have he := ((e.continuousAt dom).comp hf).snd.congr_of_eventuallyEq eq.symm
    exact (l.charts.model.symm.toContinuousLinearEquiv.continuous.continuousAt.comp he).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => (l.charts.model.symm_apply_apply _).symm)
  · intro hv
    have cg : Continuous (g ∘ x) := x.continuous.subtype_mk _
    refine e.continuousAt_of_comp_left cg.continuousAt (e.mem_source.mp dom) ?_
    apply (cg.continuousAt.prodMk (l.charts.model.toContinuousLinearEquiv.continuous.continuousAt.comp hv)).congr_of_eventuallyEq
    filter_upwards [x.continuous.continuousAt ((D.opened a).mem_nhds hz),eq] with t ht he
    exact Prod.ext (e.proj_toFun _ (e.mem_source.mpr (l.charts.domain a _ ht))) he

variable {C} {E F : B M}

abbrev BoundaryIso (C : SymbolSpec.Model M) (D T : SmoothBundle M ℂ) :=
  ∀ p : S C, D.fiber (πs C p) ≃ₗ[ℂ] T.fiber (πs C p)

def inFrame (u : BoundaryIso C D T) (a : M) (p : S C) :
    Forget.Vec D ≃L[ℂ] Forget.Vec T :=
  (((D.coord a (πs C p)).symm.trans (u p)).trans (T.coord a (πs C p))).toContinuousLinearEquiv

def FrameContinuous (u : BoundaryIso C D T) : Prop :=
  ∀ p : S C, ∃ a, πs C p ∈ D.patch a ∧ πs C p ∈ T.patch a ∧
    ContinuousAt (fun q => (inFrame u a q).toContinuousLinearMap) p

lemma FrameContinuous.inverse {u : BoundaryIso C D T} (h : FrameContinuous u) :
    FrameContinuous (D := T) (T := D) (C := C) (fun p => (u p).symm) := by
  intro p
  obtain ⟨a,hd,ht,hc⟩ := h p
  refine ⟨a,ht,hd,?_⟩
  have hi := (contDiffAt_map_inverse (n := 1) (inFrame u a p)).continuousAt
  apply (hi.comp (f := fun q => (inFrame u a q).toContinuousLinearMap) hc).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro q
  exact (ContinuousLinearMap.inverse_equiv (inFrame u a q)).symm

lemma along_frame (l : Forget.Underlying D E) (r : Forget.Underlying T F)
    (u : BoundaryIso C D T) (h : FrameContinuous u) :
    Along (single E) (single F) (πs C) (πs C) (fun p v =>
      r.identify _ (u p ((l.identify _).symm v))) := by
  intro Z _ y v hv
  let x := (πs C).comp y
  let w := fun z => (l.identify (x z)).symm (v z)
  have hw : Continuous (fun z => E.point (x z) (l.identify (x z) (w z))) := by
    have eq (z : Z) : l.identify (x z) (w z) = v z := (l.identify (x z)).apply_symm_apply _
    simp_rw [eq]
    exact hv
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨a,hd,ht,hc⟩ := h (y z)
  have cv := (coord_iff l x w a z hd).mp hw.continuousAt
  apply (coord_iff r x (fun t => u (y t) (w t)) a z ht).mpr
  apply ((hc.comp y.continuous.continuousAt).clm_apply cv).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro t
  change T.coord a (x t) (u (y t) (w t)) = T.coord a (x t)
    (u (y t) ((D.coord a (x t)).symm (D.coord a (x t) (w t))))
  rw [LinearEquiv.symm_apply_apply]

def seamOf (l : Forget.Underlying D E) (r : Forget.Underlying T F)
    (u : BoundaryIso C D T) (h : FrameContinuous u) : Seam C E F where
  e p := ((l.identify _).symm.trans (u p)).trans (r.identify _)
  cont := along_frame l r u h
  back := along_frame r l _ h.inverse


lemma frameContinuous_symbol (hM : Closed M) {m : ℝ} {P : Psi.Action D T}
    {σ : Psi.Symbol D T} (hs : Psi.PrincipalSymbol m P σ)
    (u : BoundaryIso C D T)
    (hu : ∀ p v, u p v = σ (πs C p) (eta C p) v) : FrameContinuous u := by
  obtain ⟨R,K,b,_,_,hb,hr⟩ := hs
  intro p
  obtain ⟨i,hi⟩ := R.atlas.cover (R.base (πs C p))
  obtain ⟨⟨ha,hd⟩,ht⟩ := R.domain i _ hi
  refine ⟨R.center i,hd,ht,continuousAt_clm_apply.mpr ?_⟩
  intro v
  let x := R.base ∘ πs C
  have cx : Continuous x := R.base.continuous.comp (πs C).continuous
  let y := fun q => R.atlas.chart i (x q)
  let ξ := fun q => LocalCalculus.covector R i (πs C q) (eta C q)
  have cy : ContinuousAt y p := ((R.atlas.chart i).continuousAt hi).comp (f := x) cx.continuousAt
  have cξ : ContinuousAt ξ p := (PiLp.continuous_toLp 2 (fun _ : Fin M.dim => ℝ)).continuousAt.comp
    (continuousAt_pi.mpr (chartValue_cont C hM _ p ha))
  have cm : ∀ᶠ q in 𝓝 p, x q ∈ (R.atlas.chart i).source :=
    cx.continuousAt ((R.atlas.chart i).open_source.mem_nhds hi)
  let f := fun q => (y q,ξ q)
  have cf : ContinuousAt f p := cy.prodMk cξ
  have co (j k) : ContinuousAt (fun q => b i (f q) j k) p := by
    have h := (hb.1.1 i).2 j k
    have hmem : f p ∈ (patch R.atlas i : Set _) ×ˢ {z | z ≠ 0} :=
      ⟨(R.atlas.chart i).map_source hi,LocalCalculus.covector_ne R i (eta_ne C p)⟩
    exact (h.continuousOn.continuousAt
      (((patch R.atlas i).isOpen.prod (isClosed_singleton (x := (0 : JointExpansions.AN19.E M.dim))).isOpen_compl).mem_nhds hmem)).comp cf
  have cv : ContinuousAt (fun q => Matrix.toLin' (b i (f q)) v) p := by
    apply continuousAt_pi.mpr
    intro j
    simp only [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,ContinuousAt]
    exact tendsto_finsetSum _ fun k _ => (co j k).mul continuousAt_const
  apply cv.congr_of_eventuallyEq
  filter_upwards [cm] with q hq
  change T.coord (R.center i) (πs C q) (u q ((D.coord (R.center i) (πs C q)).symm v)) = _
  rw [hu,hr i _ hq _ (eta_ne C q),LinearEquiv.apply_symm_apply]
  rfl

theorem clutches_exists (hM : Closed M) (C : SymbolSpec.Model M)
    {m : ℝ} {P : Psi.Action D T} {σ : Psi.Symbol D T}
    (ep : Psi.Elliptic m P) (hp : Psi.PrincipalSymbol m P σ) :
    ∃ t, Clutches C σ t := by
  obtain ⟨R⟩ := LocalCalculus.frames hM D T
  obtain ⟨_,_,_,_,_,_,_,he⟩ := LocalCalculus.transport hM (EllipticRegularity.classical ep) R
  obtain ⟨τ,hτ,ht⟩ := ep
  have bij (p : S C) : Function.Bijective (σ (πs C p) (eta C p)) := by
    rw [(he σ).mp hp _ _ (eta_ne C p),← (he τ).mp hτ _ _ (eta_ne C p)]
    exact ht _ _ (eta_ne C p)
  let u : BoundaryIso C D T := fun p => LinearEquiv.ofBijective _ (bij p)
  have hc := frameContinuous_symbol hM hp u (fun _ _ => rfl)
  obtain ⟨E,⟨l⟩⟩ := Forget.Proof.existsUnderlying D
  obtain ⟨F,⟨r⟩⟩ := Forget.Proof.existsUnderlying T
  let w := seamOf l r u hc
  refine ⟨_,E,F,l,r,w,Support.SymbolTriples.realize C w,?_⟩
  intro p v
  change r.identify _ (u p ((l.identify _).symm (l.identify _ v))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

end Boundary

section SmoothIndex
open Psi Sobolev.Scale C01_04
variable {d : PositiveDensity M} {ν : Sobolev.DensityMeasure d}
    {U : Sobolev.Partition D Set.univ} {V : Sobolev.Partition T Set.univ}
    {s m : ℝ} {P : Action D T}
    {X : Sobolev.Scale.Model d U (s+m)} {Y : Sobolev.Scale.Model d V s}
    {L : X.V →L[ℂ] Y.V}

lemma extensionGraph (hl : ExtendsAction ν X Y P L) (x : X.V) :
    DistributionGraph ν U V m P (X.e.symm x).val (Y.e.symm (L x)).val := by
  have aux (r : ℝ) (Z : Sobolev.Scale.Model d V r) (K : X.V →L[ℂ] Z.V)
      (hk : ExtendsAction ν X Z P K) (e : r = s+m-m) :
      DistributionGraph ν U V m P (X.e.symm x).val (Z.e.symm (K x)).val := by
    subst r
    exact ⟨_,X,Z,K,x,hk,rfl,rfl⟩
  exact aux _ Y L hl (add_sub_cancel_right s m).symm

lemma smoothPreimage (hM : Closed M) (ep : Elliptic m P)
    (hl : ExtendsAction ν X Y P L) (x : X.V) (v : T.sections)
    (hv : Regular ν v.val (Y.e.symm (L x)).val) :
    ∃ f : D.sections, Regular ν f.val (X.e.symm x).val := by
  obtain ⟨w,hw,ha⟩ := smooth_regular hM V ν v
  rw [regular_unique hw hv] at ha
  apply ((regularity M hM ℂ D d ν U).2.1 _).mp
  intro k
  obtain ⟨_,_,he⟩ := EllipticRegularity.estimate hM ep ν U V (k-m)
  have h := (he _ _ (extensionGraph hl x) (ha _)).1
  rwa [sub_add_cancel] at h

lemma smoothCokernel (hM : Closed M) (ep : Elliptic m P)
    (hl : ExtendsAction ν X Y P L) (hf : IsFredholm L)
    {i : D.sections →ₗ[ℂ] X.V} {j : T.sections →ₗ[ℂ] Y.V}
    (hi : SmoothCoordinates ν X i) (hj : SmoothCoordinates ν Y j) :
    Nonempty ((T.sections ⧸ LinearMap.range P) ≃ₗ[ℂ] (Y.V ⧸ L.range)) := by
  let q := L.range.mkQ.comp j
  have eq (f : D.sections) : j (P f) = L (i f) :=
    (hj.2.2 _ _).mp (hl f _ ((hi.2.2 f _).mpr rfl))
  have ker : LinearMap.ker q = LinearMap.range P := by
    ext v
    change L.range.mkQ (j v) = 0 ↔ _
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨f,hr⟩ := smoothPreimage hM ep hl x v ((hj.2.2 _ _).mpr hx.symm)
      exact ⟨f,hj.1 (by rw [eq,(hi.2.2 _ _).mp hr]; exact hx)⟩
    · rintro ⟨f,rfl⟩
      exact ⟨i f,(eq f).symm⟩
  have hd : DenseRange q :=
    L.range.mkQ_surjective.denseRange.comp hj.2.1 L.range.continuous_mkQ
  haveI : IsClosed (L.range : Set Y.V) := hf.1
  haveI : FiniteDimensional ℂ (Y.V ⧸ L.range) := hf.2.2
  have sur : Function.Surjective q := by
    intro y
    change y ∈ (LinearMap.range q : Set (Y.V ⧸ L.range))
    rw [← (LinearMap.range q).closed_of_finiteDimensional.closure_eq]
    exact hd y
  rw [← ker]
  exact ⟨q.quotKerEquivOfSurjective sur⟩

theorem hasSmoothIndex (hM : Closed M) (ep : Elliptic m P) (h : D.Metric) (g : T.Metric) :
    HasIndex m P P.index := by
  intro d ν U V s X Y
  obtain ⟨_,_,_,_,_,H⟩ := (elliptic hM ep ν h g U V).2.2
  obtain ⟨Z⟩ := model_exists (d := d) hM V (-s)
  obtain ⟨i,j,_,_,L,hi,hj,_,_,hl,hf,⟨e,_⟩,_⟩ := H s X Y Z
  obtain ⟨c⟩ := smoothCokernel hM ep hl hf hi hj
  refine ⟨L,hl,hf,?_⟩
  rw [LinearMap.index_eq_finrank_sub,e.finrank_eq,c.finrank_eq]
  rfl
end SmoothIndex

section Metric
open scoped _root_.Manifold ContDiff ComplexConjugate Topology

def partitionMetric (U : Sobolev.Partition D Set.univ) : D.Metric where
  h x v w := ∑ j, (U.cut j x : ℂ) * ∑ i, D.coord (U.center j) x v i *
    conj (D.coord (U.center j) x w i)
  add := by
    intro x u v w
    simp only [map_add,Pi.add_apply,add_mul,Finset.sum_add_distrib,mul_add]
  linear := by
    intro x a v w
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  hermitian := by
    intro x v w
    simp only [Complex.star_def,map_sum,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg _ (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  positive := by
    intro x v hv
    change 0 < (∑ j, (U.cut j x : ℂ) * ∑ i, D.coord (U.center j) x v i *
      conj (D.coord (U.center j) x v i)).re
    simp only [Complex.re_sum,Complex.mul_conj,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re]
    apply Finset.sum_pos'
    · intro j _
      exact mul_nonneg (U.nonneg j x trivial) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    · have ex : ∃ j, 0 < U.cut j x := by
        by_contra! hn
        have h := Finset.sum_nonpos (s := Finset.univ) (fun j _ => hn j)
        rw [U.unity x trivial] at h
        exact one_pos.not_ge h
      obtain ⟨j,hpos⟩ := ex
      have hj := Finset.mem_univ j
      refine ⟨j,hj,mul_pos hpos (Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ?_)⟩
      by_contra! H
      apply hv
      apply (D.coord (U.center j) x).injective
      rw [map_zero]
      funext i
      exact Classical.byContradiction fun h => (H i (Finset.mem_univ _)).not_gt (Complex.normSq_pos.mpr h)
  smooth := by
    intro W ho s t hs ht
    let _ : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := {
      contMDiff_mul := ContMDiff.clm_apply (ContMDiff.clm_apply
        (contMDiff_const (c := ContinuousLinearMap.mul ℝ ℂ)) contMDiff_fst) contMDiff_snd }
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply contMDiffAt_finsetSum
    intro j _
    by_cases hm : x ∈ D.patch (U.center j)
    · have nh := (ho.inter (D.opened (U.center j))).mem_nhds ⟨hx,hm⟩
      apply ContMDiffAt.mul
      · exact (Complex.ofRealCLM.contMDiff.comp_contMDiffOn (U.smooth j)).contMDiffAt
          (Filter.univ_mem)
      apply contMDiffAt_finsetSum
      intro i _
      exact ((hs _ i).contMDiffAt nh).mul
        ((Complex.conjCLE.toContinuousLinearMap.contMDiff.comp_contMDiffOn (ht _ i)).contMDiffAt nh)
    · have h0 : x ∉ tsupport (U.cut j) := fun h => hm (U.subordinate j h).2
      apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h0] with y hy
      simp [show U.cut j y = 0 from hy]

theorem smoothIndex (hM : Closed M) {m : ℝ} {P : Psi.Action D T} (ep : Psi.Elliptic m P) :
    HasIndex m P P.index := by
  intro d ν U V
  exact hasSmoothIndex hM ep (partitionMetric U) (partitionMetric V) ν U V
end Metric

namespace Compression
open Psi
variable {d : PositiveDensity M} {ν : Sobolev.DensityMeasure d}
    {U : Sobolev.Partition D Set.univ} {V : Sobolev.Partition T Set.univ}
    {B : SmoothBundle M ℂ} {W : Sobolev.Partition B Set.univ}
    {s : ℝ} {X : Sobolev.Scale.Model d U s} {Y : Sobolev.Scale.Model d V s}
    {Z : Sobolev.Scale.Model d W s}

/-- An order-zero realization, with no invertibility required on the ambient bundle. -/
def Realization (ν : Sobolev.DensityMeasure d)
    (X : Sobolev.Scale.Model d U s) (Y : Sobolev.Scale.Model d V s)
    (σ : Psi.Symbol D T) (L : X.V →L[ℂ] Y.V) :=
  ∃ P : Action D T, PrincipalSymbol 0 P σ ∧ ExtendsAction ν X Y P L

lemma realizeAction (hM : Closed M) (ν : Sobolev.DensityMeasure d)
    (X : Sobolev.Scale.Model d U s) (Y : Sobolev.Scale.Model d V s)
    {P : Action D T} {σ : Psi.Symbol D T} (hp : PrincipalSymbol 0 P σ) :
    ∃ L, ExtendsAction ν X Y P L := by
  obtain ⟨C,K,_,ha,hk,_⟩ := hp
  have h := Quantize.mapping hM (m := 0) (P := P) ⟨C,K,ha,hk⟩ ν (B := V) X
  rw [sub_zero] at h
  exact h Y

lemma realize (hM : Closed M) (ν : Sobolev.DensityMeasure d)
    (X : Sobolev.Scale.Model d U s) (Y : Sobolev.Scale.Model d V s)
    {σ : Psi.Symbol D T} (hσ : HomogeneousSymbol 0 σ) :
    ∃ L, Realization ν X Y σ L := by
  obtain ⟨P,hp⟩ := Quantize.quantize hM hσ
  obtain ⟨L,hl⟩ := realizeAction hM ν X Y hp
  exact ⟨L,P,hp,hl⟩

lemma Realization.comp (hM : Closed M)
    {σ : Psi.Symbol D T} {τ : Psi.Symbol T B}
    {L : X.V →L[ℂ] Y.V} {K : Y.V →L[ℂ] Z.V}
    (hk : Realization ν Y Z τ K) (hl : Realization ν X Y σ L) :
    Realization ν X Z (fun x ξ => (τ x ξ).comp (σ x ξ)) (K.comp L) := by
  obtain ⟨P,hp,he⟩ := hl
  obtain ⟨Q,hq,hf⟩ := hk
  have hc := LocalCalculus.composition hM hp hq
  rw [add_zero] at hc
  exact ⟨_,hc,fun f x hx => hf _ _ (he f x hx)⟩

lemma Realization.compactSub (hM : Closed M)
    {σ τ : Psi.Symbol D T} {L K : X.V →L[ℂ] Y.V}
    (hl : Realization ν X Y σ L) (hk : Realization ν X Y τ K)
    (heq : ∀ x ξ, ξ ≠ 0 → σ x ξ = τ x ξ) : IsCompactOperator (L-K) := by
  obtain ⟨P,hp,he⟩ := hl
  obtain ⟨Q,hq,hf⟩ := hk
  have hq' : PrincipalSymbol 0 Q σ := by
    obtain ⟨C,J,a,hj,hc,ha,hr⟩ := hq
    refine ⟨C,J,a,hj,hc,ha,?_⟩
    intro i x hi ξ hn v
    rw [heq _ _ hn]
    exact hr i x hi ξ hn v
  obtain ⟨R,hr,cr⟩ := Quantize.compact hM ν X Y
    (.inr ⟨_,LocalCalculus.remainder hM hp hq',by linarith⟩)
  rwa [EllipticRegularity.uniqueExtension hM hr (Quantize.extensionSub hM ν X Y he hf)] at cr

structure Projection (ν : Sobolev.DensityMeasure d) (X : Sobolev.Scale.Model d U s) where
  symbol : Psi.Symbol D D
  op : X.V →L[ℂ] X.V
  realizes : Realization ν X X symbol op
  idem : ∀ x, op (op x) = op x

lemma project (hM : Closed M) (ν : Sobolev.DensityMeasure d)
    (X : Sobolev.Scale.Model d U s) {P : Action D D} {σ : Psi.Symbol D D}
    (hp : PrincipalSymbol 0 P σ) (hi : ∀ f, P (P f) = P f) :
    ∃ p : Projection ν X, p.symbol = σ ∧ ExtendsAction ν X X P p.op := by
  obtain ⟨L,hL⟩ := realizeAction hM ν X X hp
  have he : ExtendsAction ν X X P (L.comp L) := by
    intro f x hx
    have h := hL _ _ (hL f x hx)
    rwa [hi] at h
  have eq := EllipticRegularity.uniqueExtension hM he hL
  exact ⟨⟨σ,L,⟨_,hp,hL⟩,fun x => DFunLike.congr_fun eq x⟩,rfl,hL⟩

namespace Projection
variable (p : Projection ν X) (q : Projection ν Y)

def fixed : Submodule ℂ X.V := (p.op - ContinuousLinearMap.id ℂ X.V).ker

instance : CompleteSpace p.fixed :=
  (p.op - ContinuousLinearMap.id ℂ X.V).isClosed_ker.completeSpace_coe

def retract : X.V →L[ℂ] p.fixed :=
  p.op.codRestrict p.fixed fun x => sub_eq_zero.mpr (p.idem x)

lemma retract_val (x : p.fixed) : p.retract x.val = x := Subtype.ext (sub_eq_zero.mp x.property)

def compress (L : X.V →L[ℂ] Y.V) : p.fixed →L[ℂ] q.fixed :=
  q.retract.comp (L.comp p.fixed.subtypeL)

lemma compactSub {L K : X.V →L[ℂ] Y.V} (hc : IsCompactOperator (L-K)) :
    IsCompactOperator (p.compress q L - p.compress q K) := by
  have eq : p.compress q L - p.compress q K = p.compress q (L-K) := by
    ext x
    simp [compress]
  rw [eq]
  exact (hc.comp_clm p.fixed.subtypeL).clm_comp q.retract

lemma defect {L : X.V →L[ℂ] Y.V} {K : Y.V →L[ℂ] X.V}
    (hc : IsCompactOperator (K.comp (q.op.comp L) - p.op)) :
    IsCompactOperator ((q.compress p K).comp (p.compress q L) -
      ContinuousLinearMap.id ℂ p.fixed) := by
  have h : p.compress p p.op = ContinuousLinearMap.id ℂ p.fixed := by
    apply ContinuousLinearMap.ext
    intro x
    change p.retract (p.op x.val) = x
    rw [show p.op x.val = x.val from sub_eq_zero.mp x.property,p.retract_val]
  rw [← h]
  exact p.compactSub p hc

theorem fredholm (hM : Closed M)
    {σ : Psi.Symbol D T} {τ : Psi.Symbol T D}
    {L : X.V →L[ℂ] Y.V} {K : Y.V →L[ℂ] X.V}
    (hl : Realization ν X Y σ L) (hk : Realization ν Y X τ K)
    (left : ∀ x ξ, ξ ≠ 0 → (τ x ξ).comp ((q.symbol x ξ).comp (σ x ξ)) = p.symbol x ξ)
    (right : ∀ x ξ, ξ ≠ 0 → (σ x ξ).comp ((p.symbol x ξ).comp (τ x ξ)) = q.symbol x ξ) :
    IsFredholm (p.compress q L) := by
  apply (IndexGeometry.AN10.Fredholm.atkinson _).mpr
  refine ⟨q.compress p K,?_,?_⟩
  · apply (ExpandedFA.Compactness.compact_iff_isCompactOperator _).mpr
    exact p.defect q ((hk.comp hM (q.realizes.comp hM hl)).compactSub hM p.realizes left)
  · apply (ExpandedFA.Compactness.compact_iff_isCompactOperator _).mpr
    exact q.defect p ((hl.comp hM (p.realizes.comp hM hk)).compactSub hM q.realizes right)

def InvertibleSymbol (σ : Psi.Symbol D T) : Prop :=
  ∃ τ : Psi.Symbol T D, HomogeneousSymbol 0 τ ∧
    (∀ x ξ, ξ ≠ 0 → (τ x ξ).comp ((q.symbol x ξ).comp (σ x ξ)) = p.symbol x ξ) ∧
    (∀ x ξ, ξ ≠ 0 → (σ x ξ).comp ((p.symbol x ξ).comp (τ x ξ)) = q.symbol x ξ)

def HasValue (σ : Psi.Symbol D T) (n : ℤ) : Prop :=
  ∃ L, Realization ν X Y σ L ∧ ∃ hf : IsFredholm (p.compress q L),
    fredholmIndex (p.compress q L) hf = n

lemma fredholm_of_inverse (hM : Closed M) {σ : Psi.Symbol D T}
    (hs : p.InvertibleSymbol q σ) {L : X.V →L[ℂ] Y.V} (hl : Realization ν X Y σ L) :
    IsFredholm (p.compress q L) := by
  obtain ⟨τ,hτ,l,r⟩ := hs
  obtain ⟨K,hk⟩ := realize hM ν Y X hτ
  exact p.fredholm q hM hl hk l r

lemma hasValue (hM : Closed M) {σ : Psi.Symbol D T}
    (hs : HomogeneousSymbol 0 σ) (hi : p.InvertibleSymbol q σ) :
    ∃ n, p.HasValue q σ n := by
  obtain ⟨L,hl⟩ := realize hM ν X Y hs
  exact ⟨_,L,hl,p.fredholm_of_inverse q hM hi hl,rfl⟩

lemma uniqueValue (hM : Closed M) {σ τ : Psi.Symbol D T} {n k : ℤ}
    (hn : p.HasValue q σ n) (hk : p.HasValue q τ k)
    (he : ∀ x ξ, ξ ≠ 0 → σ x ξ = τ x ξ) : n = k := by
  obtain ⟨L,hl,fl,rfl⟩ := hn
  obtain ⟨K,hk,fk,rfl⟩ := hk
  have hc := p.compactSub q (hl.compactSub hM hk he)
  obtain ⟨_,hi⟩ := IndexGeometry.AN10.Fredholm.compactPerturbation _ fk
    (p.compress q L - p.compress q K)
    ((ExpandedFA.Compactness.compact_iff_isCompactOperator _).mpr hc)
  have e : p.compress q K + (p.compress q L - p.compress q K) = p.compress q L := by abel
  rw [fredholmIndex_eq_native,fredholmIndex_eq_native,e] at hi
  rwa [fredholmIndex_eq_native,fredholmIndex_eq_native]

lemma pathValue (hM : Closed M) {σ : ℝ → Psi.Symbol D T}
    (hs : Psi.SmoothPath 0 σ)
    (hi : ∀ t ∈ Set.Icc (0:ℝ) 1, p.InvertibleSymbol q (σ t))
    {n k : ℤ} (hn : p.HasValue q (σ 0) n) (hk : p.HasValue q (σ 1) k) : n = k := by
  obtain ⟨R,hr,hpath⟩ := Quantize.homotopy hM hs
  let family (r : ℝ) := ∀ W : Sobolev.Scale.Model d V r,
    ∃ F : ℝ → X.V →L[ℂ] W.V, ContinuousOn F (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, ExtendsAction ν X W (R t) (F t)
  have hh : family s := (congrArg family (sub_zero s)).mp (hpath ν X)
  obtain ⟨F,hc,he⟩ := hh Y
  have real (t : unitInterval) : Realization ν X Y (σ t) (F t) :=
    ⟨_,hr t t.property,he t t.property⟩
  have hf (t : unitInterval) := p.fredholm_of_inverse q hM (hi t t.property) (real t)
  have cont : Continuous (fun t : unitInterval => p.compress q (F t)) :=
    continuous_const.clm_comp ((continuousOn_iff_continuous_restrict.mp hc).clm_comp continuous_const)
  have eq := IndexGeometry.AN10.Fredholm.homotopy _ cont hf 0 1
  have val (t : unitInterval) : p.HasValue q (σ t) (fredholmIndex _ (hf t)) :=
    ⟨_,real t,hf t,rfl⟩
  exact (p.uniqueValue q hM hn (val 0) (fun _ _ _ => rfl)).trans
    (eq.trans (p.uniqueValue q hM (val 1) hk (fun _ _ _ => rfl)))

lemma isoValue {σ : Psi.Symbol D T} {L : X.V →L[ℂ] Y.V} (hl : Realization ν X Y σ L)
    (hb : Function.Bijective (p.compress q L)) : p.HasValue q σ 0 := by
  let e := ContinuousLinearEquiv.ofBijective (p.compress q L) (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  obtain ⟨hf,he⟩ := IndexGeometry.AN10.Fredholm.equivIndex e
  exact ⟨L,hl,hf,he⟩

lemma identityValue : p.HasValue p p.symbol 0 := by
  apply p.isoValue p p.realizes
  have h : p.compress p p.op = ContinuousLinearMap.id ℂ p.fixed := by
    apply ContinuousLinearMap.ext
    intro x
    change p.retract (p.op x.val) = x
    rw [show p.op x.val = x.val from sub_eq_zero.mp x.property,p.retract_val]
  rw [h]
  exact Function.bijective_id

lemma composeValue (r : Projection ν Z) (hM : Closed M)
    {σ : Psi.Symbol D T} {τ : Psi.Symbol T B} {n k : ℤ}
    (hn : p.HasValue q σ n) (hk : q.HasValue r τ k) :
    p.HasValue r (fun x ξ => (τ x ξ).comp ((q.symbol x ξ).comp (σ x ξ))) (n+k) := by
  obtain ⟨L,hl,fl,rfl⟩ := hn
  obtain ⟨K,hk,fk,rfl⟩ := hk
  have hf := isFredholm_comp _ _ fl fk
  exact ⟨_,hk.comp hM (q.realizes.comp hM hl),hf,by
    exact (fredholmIndex_comp _ _ fl fk hf).trans (add_comm _ _)⟩


/-- A commuting square of leading symbols gives a compact defect after compression. -/
lemma column {D' : SmoothBundle M ℂ} {U' : Sobolev.Partition D' Set.univ}
    {X' : Sobolev.Scale.Model d U' s} (r : Projection ν X') (t : Projection ν Z)
    (hM : Closed M)
    {σ : Psi.Symbol D T} {τ : Psi.Symbol D' B}
    {a : Psi.Symbol D D'} {b : Psi.Symbol T B}
    {L : X.V →L[ℂ] Y.V} {K : X'.V →L[ℂ] Z.V}
    {I : X.V →L[ℂ] X'.V} {J : Y.V →L[ℂ] Z.V}
    (hl : Realization ν X Y σ L) (hk : Realization ν X' Z τ K)
    (ha : Realization ν X X' a I) (hb : Realization ν Y Z b J)
    (he : ∀ x ξ, ξ ≠ 0 →
      (τ x ξ).comp ((r.symbol x ξ).comp (a x ξ)) =
      (b x ξ).comp ((q.symbol x ξ).comp (σ x ξ))) :
    IsCompactOperator ((r.compress t K).comp (p.compress r I) -
      (q.compress t J).comp (p.compress q L)) :=
  p.compactSub t ((hk.comp hM (r.realizes.comp hM ha)).compactSub hM
    (hb.comp hM (q.realizes.comp hM hl)) he)

end Projection

section Product
variable {E₁ E₂ F₁ F₂ G H : Type}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

open ContinuousLinearMap (coe_prodMap')

theorem sumOfColumns (L : E₁ →L[ℂ] F₁) (K : E₂ →L[ℂ] F₂) (R : G →L[ℂ] H)
    (fl : IsFredholm L) (fk : IsFredholm K)
    (e : (E₁ × E₂) ≃L[ℂ] G) (f : (F₁ × F₂) ≃L[ℂ] H)
    (c₁ : IsCompactOperator (fun x => R (e (x,0)) - f (L x,0)))
    (c₂ : IsCompactOperator (fun y => R (e (0,y)) - f (0,K y))) :
    ∃ fr : IsFredholm R, fredholmIndex R fr = fredholmIndex L fl + fredholmIndex K fk := by
  obtain ⟨fp,ip⟩ := IndexGeometry.AN10.Fredholm.productIndex L fl K fk
  obtain ⟨fu,iu⟩ := IndexGeometry.AN10.Fredholm.transportIndex _ fp e.symm f
  let A := f.toContinuousLinearMap.comp ((L.prodMap K).comp e.symm.toContinuousLinearMap)
  have hc : IsCompactOperator (R-A) := by
    have h := ((c₁.comp_clm (ContinuousLinearMap.fst ℂ E₁ E₂)).add
      (c₂.comp_clm (ContinuousLinearMap.snd ℂ E₁ E₂))).comp_clm e.symm.toContinuousLinearMap
    have eq : ⇑(R-A) = (fun z : E₁ × E₂ =>
        (R (e (z.1,0)) - f (L z.1,0)) + (R (e (0,z.2)) - f (0,K z.2))) ∘ e.symm := by
      funext z
      obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective z
      change R (e (x,y)) - f ((L.prodMap K) (e.symm (e (x,y)))) = _
      simp only [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,coe_prodMap',Prod.map_apply]
      rw [sub_add_sub_comm,← map_add,← map_add,← map_add]
      simp
    rw [eq]
    exact h
  obtain ⟨fw,iw⟩ := IndexGeometry.AN10.Fredholm.compactPerturbation A fu (R-A)
    ((ExpandedFA.Compactness.compact_iff_isCompactOperator _).mpr hc)
  have eq : A + (R-A) = R := by abel
  have fr : IsFredholm R := eq ▸ fw
  refine ⟨fr,?_⟩
  have hh := iw.trans (iu.trans ip)
  rw [fredholmIndex_eq_native,eq] at hh
  rwa [fredholmIndex_eq_native]
end Product
end Compression

/-- It suffices to compute the smooth index on one smooth representative
of the class of each elliptic operator, allowing stabilization and homotopy. -/
theorem analytic_of_representatives
    (build : ∀ {M : Manifold}, Closed M → ∀ C : SymbolSpec.Model M,
      ∃ f : Symbol C → ℤ, Laws f ∧
      ∀ {D T : SmoothBundle M ℂ} {m : ℝ} {P : Psi.Action D T} {σ : Psi.Symbol D T},
        Psi.Elliptic m P → Psi.PrincipalSymbol m P σ →
        ∀ t, Clutches C σ t → ∃ a w, Realizes a w ∧ Rel t w ∧ f a = P.index) :
    analytic := by
  intro M hM C
  obtain ⟨f,hf,hval⟩ := build hM C
  obtain ⟨ind,hadd,hr⟩ := descend hM f hf
  refine ⟨ind,hadd,?_⟩
  intro D T m P σ ep hp
  refine ⟨clutches_exists hM C ep hp,?_⟩
  intro t ht
  obtain ⟨a,w,hw,e,he⟩ := hval ep hp t ht
  have eq : mk t = mk w := Quotient.sound (s := tripleSetoid (A C)) e
  rw [eq,hr a w hw,he]
  intro d ν
  exact smoothIndex hM ep ν

open RadialSeams (ambient direction direction_smul extend extend_eval slice)
open SmoothSplitSymbol (Split)

namespace Multiplication
open scoped Topology _root_.Manifold ContDiff
variable (A : ∀ x, D.fiber x →ₗ[ℂ] T.fiber x)

def localMap (a x : M) : Forget.Vec D →ₗ[ℂ] Forget.Vec T :=
  (T.coord a x).toLinearMap.comp ((A x).comp (D.coord a x).symm.toLinearMap)

lemma mapsSection (ha : Forget.Regular D T A) (s : D.sections) :
    T.SectionOn Set.univ (fun x => A x (s.val x)) := by
  intro b i x hx
  let U := D.patch x ∩ T.patch b
  have nh : U ∈ 𝓝 x := ((D.opened x).inter (T.opened b)).mem_nhds ⟨D.covers x,hx.2⟩
  let p := fun y => (LinearMap.proj i).comp ((T.coord b y).toLinearMap.comp
    ((A y).comp (D.coord x y).symm.toLinearMap))
  have hf (j) : ScalarOn M U (fun y => D.coord x y (s.val y) j) :=
    ContMDiffOn.mono (s.property x j) fun _ h => ⟨trivial,h.1⟩
  have hm := Forget.Proof.smoothEval (fun y => D.coord x y (s.val y)) hf p
    (fun v => ha x b v i)
  apply ContMDiffAt.contMDiffWithinAt
  apply (hm.contMDiffAt nh).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro y
  change _ = T.coord b y (A y ((D.coord x y).symm (D.coord x y (s.val y)))) i
  rw [LinearEquiv.symm_apply_apply]

def act (ha : Forget.Regular D T A) : Psi.Action D T where
  toFun s := ⟨fun x => A x (s.val x),mapsSection A ha s⟩
  map_add' s t := Subtype.ext (funext fun x => map_add (A x) (s.val x) (t.val x))
  map_smul' c s := Subtype.ext (funext fun x => map_smul (A x) c (s.val x))

def differential (ha : Forget.Regular D T A) : DifferentialOperator D T 0 where
  act := act A ha
  coeff a x _ _ := LinearMap.toMatrix' (localMap A a x)
  smooth := by
    intro a k _ w i j
    exact ContMDiffOn.mono (ha a a (Pi.single j 1) i) (fun _ h => ⟨h.1.2,h.2⟩)
  formula := by
    intro a x hx s i
    have h := congrFun (congrArg (fun l : Forget.Vec D →ₗ[ℂ] Forget.Vec T =>
      l (D.coord a x (s.val x))) (Matrix.toLin'_toMatrix' (localMap A a x))) i
    change T.coord a x (A x (s.val x)) i = _
    simp only [Matrix.toLin'_apply] at h
    simpa [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,localMap,SymbolRules.jetZero hx.1.1]
      using h.symm

theorem principal (hM : Closed M) (ha : Forget.Regular D T A) :
    Psi.PrincipalSymbol 0 (act A ha) (fun x _ => A x) := by
  have he (x : M) (ξ : Cotangent M x) :
      (differential A ha).symbolMatrix x ξ = LinearMap.toMatrix' (localMap A x x) := by
    ext i j : 1
    simp [DifferentialOperator.symbolMatrix,differential,RCLike.re_to_complex,RCLike.im_to_complex]
  have eq : (differential A ha).symbol = fun x _ => A x := by
    funext x ξ
    apply LinearMap.ext
    intro v
    simp [DifferentialOperator.symbol,he,localMap]
  have hp := LocalCalculus.differential hM (differential A ha)
  rw [Nat.cast_zero,eq] at hp
  exact hp

variable {E : B M} (P : Summand E)

def matrixProj (x : M) : (ambient P).fiber x →ₗ[ℂ] (ambient P).fiber x :=
  (P.i x).comp (P.r x)

lemma regularProj : Forget.Regular (ambient P) (ambient P) (matrixProj P) := by
  intro a b v i
  exact ContMDiffOn.mono (P.regular v i) (Set.subset_univ _)

theorem projection (hM : Closed M) {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d)
    {U : Sobolev.Partition (ambient P) Set.univ} {s : ℝ} (X : Sobolev.Scale.Model d U s) :
    ∃ p : Compression.Projection ν X, p.symbol = (fun x _ => matrixProj P x) ∧
      Psi.ExtendsAction ν X X (act _ (regularProj P)) p.op := by
  apply Compression.project hM ν X (principal _ hM (regularProj P))
  intro f
  apply Subtype.ext
  funext x
  exact congrArg (P.i x) (P.left x (P.r x (f.val x)))
end Multiplication

namespace Radial
open Support.BundlePairs Support.SymbolTriples Multiplication
open IndexGeometry.TOP05.Thom

variable (C : SymbolSpec.Model M)

def point (x : M) (ξ : Cotangent M x) := C.V.point x ((C.dual x).symm ξ)

lemma direction_eta (p : S C) :
    direction C (πs C p) (eta C p) (eta_ne C p) = p := by
  have he : point C (πs C p) (eta C p) = p.val.val := by
    unfold point eta
    erw [LinearEquiv.symm_apply_apply]
    exact TOP05.Transport.point_vector C.V p.val.val
  apply Subtype.ext
  apply Subtype.ext
  change scale C.V (rad C (point C (πs C p) (eta C p)))⁻¹ (point C (πs C p) (eta C p)) = p.val.val
  rw [he,rad,show normSq C.V C.g p.val.val = 1 from p.property,Real.sqrt_one,inv_one]
  generalize p.val.val = z
  obtain ⟨n,y,v⟩ := z
  change (⟨n,⟨y,(1 : ℝ) • v⟩⟩ : C.V.Total) = _
  rw [one_smul]

variable {C} {E F : B M} (P : Summand E) (Q : Summand F) (u : Seam C E F)

lemma onSphere (p : S C) (v : Fin P.n → ℂ) :
    extend P Q u (πs C p) (eta C p) v = Q.i _ (u.e p (P.r _ v)) := by
  exact (extend_eval P Q u _ _ (eta_ne C p) v).trans
    (congrArg (fun q : S C => Q.i _ (u.e q (P.r _ v))) (direction_eta C p))

lemma homogeneous (x : M) (ξ : Cotangent M x) (hn : ξ ≠ 0)
    (r : ℝ) (hr : 0 < r) : extend P Q u x (r • ξ) = extend P Q u x ξ := by
  apply LinearMap.ext
  intro v
  erw [extend,dite_eq_left (smul_ne_zero hr.ne' hn),extend,dite_eq_left hn]
  exact congrArg (fun p : S C => Q.i _ (u.e p (P.r _ v))) (direction_smul C x ξ hn r hr)

lemma inverse (x : M) (ξ : Cotangent M x) (hn : ξ ≠ 0) :
    (extend Q P (RadialSeams.inverse u) x ξ).comp
      ((matrixProj Q x).comp (extend P Q u x ξ)) = matrixProj P x := by
  apply LinearMap.ext
  intro v
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  exact (congrArg (extend Q P (RadialSeams.inverse u) x ξ)
    (RadialSeams.supported P Q u x ξ hn v)).trans (RadialSeams.cancel P Q u x ξ hn v)

variable {d : PositiveDensity M} {ν : Sobolev.DensityMeasure d}
    {U : Sobolev.Partition (ambient P) Set.univ} {V : Sobolev.Partition (ambient Q) Set.univ}
    {s : ℝ} {X : Sobolev.Scale.Model d U s} {Y : Sobolev.Scale.Model d V s}
    (p : Compression.Projection ν X) (q : Compression.Projection ν Y)

theorem invertible (hp : p.symbol = fun x _ => matrixProj P x)
    (hq : q.symbol = fun x _ => matrixProj Q x)
    (hb : Psi.HomogeneousSymbol 0 (extend Q P (RadialSeams.inverse u))) :
    p.InvertibleSymbol q (extend P Q u) := by
  refine ⟨_,hb,?_,?_⟩
  · rw [hp,hq]
    exact inverse P Q u
  · rw [hp,hq]
    exact inverse Q P (RadialSeams.inverse u)

theorem value (hM : Closed M) (hp : p.symbol = fun x _ => matrixProj P x)
    (hq : q.symbol = fun x _ => matrixProj Q x)
    (hf : Psi.HomogeneousSymbol 0 (extend P Q u))
    (hb : Psi.HomogeneousSymbol 0 (extend Q P (RadialSeams.inverse u))) :
    ∃! n, p.HasValue q (extend P Q u) n := by
  obtain ⟨n,hn⟩ := p.hasValue q hM hf (invertible P Q u p q hp hq hb)
  exact ⟨n,hn,fun _ hk => p.uniqueValue q hM hk hn (fun _ _ _ => rfl)⟩

structure Space (ν : Sobolev.DensityMeasure d) (P : Summand E) where
  partition : Sobolev.Partition (ambient P) Set.univ
  model : Sobolev.Scale.Model d partition 0
  projection : Compression.Projection ν model
  symbol : projection.symbol = fun x _ => matrixProj P x
  extendsProj : Psi.ExtendsAction ν model model (act _ (regularProj P)) projection.op

theorem space_exists (hM : Closed M) (ν : Sobolev.DensityMeasure d) :
    Nonempty (Space ν P) := by
  obtain ⟨U⟩ := Sobolev.Scale.partition_exists hM (ambient P)
  obtain ⟨X⟩ := Sobolev.Scale.model_exists (d := d) hM U 0
  obtain ⟨p,hp,he⟩ := Multiplication.projection P hM ν X
  exact ⟨⟨U,X,p,hp,he⟩⟩


namespace Space
variable {P Q} (X : Space ν P) (Y : Space ν Q)
    (e : BaseIso P Q)

def baseMap (x : M) : (ambient P).fiber x →ₗ[ℂ] (ambient Q).fiber x :=
  (Q.i x).comp ((e.e x).toLinearMap.comp (P.r x))

lemma regular : Forget.Regular (ambient P) (ambient Q) (baseMap e) :=
  fun _ _ v i => ContMDiffOn.mono (e.smooth v i) (Set.subset_univ _)

def reverse : BaseIso Q P where
  e x := (e.e x).symm
  smooth := e.back
  back := e.smooth

lemma left (hM : Closed M)
    {L : X.model.V →L[ℂ] Y.model.V} {K : Y.model.V →L[ℂ] X.model.V}
    (hl : Psi.ExtendsAction ν X.model Y.model (act _ (regular e)) L)
    (hk : Psi.ExtendsAction ν Y.model X.model (act _ (regular (reverse e))) K) :
    Function.LeftInverse (Y.projection.compress X.projection K)
      (X.projection.compress Y.projection L) := by
  have ha : (act _ (regular (reverse e))).comp
      ((act _ (regularProj Q)).comp (act _ (regular e))) = act _ (regularProj P) := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change P.i x ((e.e x).symm (Q.r x (Q.i x (Q.r x (Q.i x (e.e x (P.r x (f.val x)))))))) =
      P.i x (P.r x (f.val x))
    erw [Q.left,Q.left,LinearEquiv.symm_apply_apply]
  have he : Psi.ExtendsAction ν X.model X.model (act _ (regularProj P))
      (K.comp (Y.projection.op.comp L)) := by
    rw [← ha]
    exact fun f x hx => hk _ _ (Y.extendsProj _ _ (hl f x hx))
  have eq := EllipticRegularity.uniqueExtension hM he X.extendsProj
  intro x
  change X.projection.retract ((K.comp (Y.projection.op.comp L)) x.val) = x
  rw [eq,show X.projection.op x.val = x.val from sub_eq_zero.mp x.property,
    X.projection.retract_val]

theorem baseValue (hM : Closed M) :
    X.projection.HasValue Y.projection (fun x _ => baseMap e x) 0 := by
  have hp := principal _ hM (regular e)
  obtain ⟨L,hL⟩ := Compression.realizeAction hM ν X.model Y.model hp
  obtain ⟨K,hK⟩ := Compression.realizeAction hM ν Y.model X.model
    (principal _ hM (regular (reverse e)))
  exact X.projection.isoValue Y.projection (L := L) ⟨_,hp,hL⟩
    ⟨(left X Y e hM hL hK).injective,(left Y X (reverse e) hM hK hL).surjective⟩

theorem unitValue (hM : Closed M) (u : Seam C E F)
    (hu : ∀ a, u.e a = e.e (πs C a)) {n : ℤ}
    (hn : X.projection.HasValue Y.projection (extend P Q u) n) : n = 0 := by
  apply X.projection.uniqueValue Y.projection hM hn (baseValue X Y e hM)
  intro x ξ hξ
  apply LinearMap.ext
  intro v
  erw [extend_eval P Q u x ξ hξ,hu]
  rfl

variable {G : B M} {R : Summand G} (Z : Space ν R)
abbrev Fixed (X : Space ν P) := X.projection.fixed

structure Arrow (P : Summand E) (Q : Summand F) where
  fn : ∀ x, E.Fiber x →ₗ[ℂ] F.Fiber x
  sm : RegularMap P Q (fun x => fn x)

namespace Arrow
variable (a : Arrow P Q)

def mat (x : M) : (ambient P).fiber x →ₗ[ℂ] (ambient Q).fiber x :=
  (Q.i x).comp ((a.fn x).comp (P.r x))

lemma reg : Forget.Regular (ambient P) (ambient Q) a.mat :=
  fun _ _ v i => ContMDiffOn.mono (a.sm v i) (Set.subset_univ _)

def op (hM : Closed M) :=
  (Compression.realizeAction hM ν X.model Y.model (principal _ hM a.reg)).choose

lemma extOp (hM : Closed M) :
    Psi.ExtendsAction ν X.model Y.model (act _ a.reg) (a.op X Y hM) :=
  (Compression.realizeAction hM ν X.model Y.model (principal _ hM a.reg)).choose_spec

lemma realizes (hM : Closed M) :
    Compression.Realization ν X.model Y.model (fun x _ => a.mat x) (a.op X Y hM) :=
  ⟨_,principal _ hM a.reg,a.extOp X Y hM⟩

def lift (hM : Closed M) : X.Fixed →L[ℂ] Y.Fixed :=
  X.projection.compress Y.projection (a.op X Y hM)

variable (b : Arrow Q R)

lemma compAction (hM : Closed M) :
    Psi.ExtendsAction ν X.model Z.model
      ((act _ b.reg).comp ((act _ (regularProj Q)).comp (act _ a.reg)))
      ((b.op Y Z hM).comp (Y.projection.op.comp (a.op X Y hM))) :=
  fun f x hx => b.extOp Y Z hM _ _ (Y.extendsProj _ _ (a.extOp X Y hM f x hx))

lemma comp_apply (x : M) (f : (ambient P).sections) :
    (((act _ b.reg).comp ((act _ (regularProj Q)).comp (act _ a.reg))) f).val x =
      R.i x (b.fn x (a.fn x (P.r x (f.val x)))) := by
  change R.i x (b.fn x (Q.r x (Q.i x (Q.r x (Q.i x (a.fn x (P.r x (f.val x)))))))) = _
  erw [Q.left,Q.left]

lemma lift_zero (hM : Closed M) (hz : ∀ x v, b.fn x (a.fn x v) = 0)
    (u : X.Fixed) : b.lift Y Z hM (a.lift X Y hM u) = 0 := by
  have he := compAction X Y Z a b hM
  obtain ⟨e,_,ee⟩ := Quantize.smoothMap hM ν Z.model
  have eq : (b.op Y Z hM).comp (Y.projection.op.comp (a.op X Y hM)) = 0 := by
    apply EllipticRegularity.uniqueExtension hM he
    intro f x hx
    apply (ee _ _).mpr
    have hf : ((act _ b.reg).comp ((act _ (regularProj Q)).comp (act _ a.reg))) f = 0 := by
      apply Subtype.ext
      funext y
      rw [comp_apply,hz,map_zero]
      rfl
    rw [hf,map_zero]
    rfl
  change Z.projection.retract (((b.op Y Z hM).comp
    (Y.projection.op.comp (a.op X Y hM))) u.val) = 0
  rw [eq,ContinuousLinearMap.zero_apply,map_zero]

lemma lift_id (hM : Closed M) (c : Arrow Q P) (hi : ∀ x v, c.fn x (a.fn x v) = v)
    (u : X.Fixed) : c.lift Y X hM (a.lift X Y hM u) = u := by
  have he := compAction X Y X a c hM
  have eq : (c.op Y X hM).comp (Y.projection.op.comp (a.op X Y hM)) = X.projection.op := by
    apply EllipticRegularity.uniqueExtension hM he
    have hf : (act _ c.reg).comp ((act _ (regularProj Q)).comp (act _ a.reg)) =
        act _ (regularProj P) := by
      apply LinearMap.ext
      intro f
      apply Subtype.ext
      funext y
      rw [comp_apply,hi]
      rfl
    rw [hf]
    exact X.extendsProj
  change X.projection.retract (((c.op Y X hM).comp
    (Y.projection.op.comp (a.op X Y hM))) u.val) = u
  rw [eq,show X.projection.op u.val = u.val from sub_eq_zero.mp u.property,
    X.projection.retract_val]

lemma lift_sum (hM : Closed M) (c : Arrow Q P) (l : Arrow P R) (r : Arrow R P)
    (hi : ∀ x v, c.fn x (a.fn x v) + r.fn x (l.fn x v) = v)
    (u : X.Fixed) :
    c.lift Y X hM (a.lift X Y hM u) + r.lift Z X hM (l.lift X Z hM u) = u := by
  obtain ⟨e,_,ee⟩ := Quantize.smoothMap hM ν X.model
  let A := (c.op Y X hM).comp (Y.projection.op.comp (a.op X Y hM))
  let B' := (r.op Z X hM).comp (Z.projection.op.comp (l.op X Z hM))
  have eq : A + B' = X.projection.op := by
    symm
    apply EllipticRegularity.uniqueExtension hM X.extendsProj
    intro f x hx
    apply (ee _ _).mpr
    have hf : act _ (regularProj P) f =
        ((act _ c.reg).comp ((act _ (regularProj Q)).comp (act _ a.reg))) f +
        ((act _ r.reg).comp ((act _ (regularProj R)).comp (act _ l.reg))) f := by
      apply Subtype.ext
      funext y
      simp only [Submodule.coe_add, Pi.add_apply,comp_apply]
      erw [← map_add (P.i y),hi]
      rfl
    rw [hf,map_add,(ee _ _).mp (compAction X Y X a c hM f x hx),
      (ee _ _).mp (compAction X Z X l r hM f x hx)]
    rfl
  change X.projection.retract (A u.val) + X.projection.retract (B' u.val) = u
  rw [← map_add,← ContinuousLinearMap.add_apply,eq,
    show X.projection.op u.val = u.val from sub_eq_zero.mp u.property,X.projection.retract_val]
end Arrow

variable (w : SumIso P Q R)

def inLeft : Arrow P R :=
  ⟨fun x => (w.e x).toLinearMap.comp (LinearMap.inl ℂ _ _), w.inl⟩
def inRight : Arrow Q R :=
  ⟨fun x => (w.e x).toLinearMap.comp (LinearMap.inr ℂ _ _), w.inr⟩
def outLeft : Arrow R P :=
  ⟨fun x => (LinearMap.fst ℂ _ _).comp (w.e x).symm.toLinearMap, w.fst⟩
def outRight : Arrow R Q :=
  ⟨fun x => (LinearMap.snd ℂ _ _).comp (w.e x).symm.toLinearMap, w.snd⟩

theorem split (hM : Closed M) :
    ∃ e : (X.Fixed × Y.Fixed) ≃L[ℂ] Z.Fixed,
      (∀ x, e (x,0) = (inLeft w).lift X Z hM x) ∧
      (∀ y, e (0,y) = (inRight w).lift Y Z hM y) := by
  let i := (inLeft w).lift X Z hM
  let j := (inRight w).lift Y Z hM
  let p := (outLeft w).lift Z X hM
  let q := (outRight w).lift Z Y hM
  have pi : ∀ u, p (i u) = u := Arrow.lift_id X Z (inLeft w) hM (outLeft w)
    (fun x v => congrArg Prod.fst ((w.e x).symm_apply_apply (v,0)))
  have qj : ∀ u, q (j u) = u := Arrow.lift_id Y Z (inRight w) hM (outRight w)
    (fun x v => congrArg Prod.snd ((w.e x).symm_apply_apply (0,v)))
  have pj : ∀ u, p (j u) = 0 := Arrow.lift_zero Y Z X (inRight w) (outLeft w) hM
    (fun x v => congrArg Prod.fst ((w.e x).symm_apply_apply (0,v)))
  have qi : ∀ u, q (i u) = 0 := Arrow.lift_zero X Z Y (inLeft w) (outRight w) hM
    (fun x v => congrArg Prod.snd ((w.e x).symm_apply_apply (v,0)))
  have total : ∀ u, i (p u) + j (q u) = u := by
    apply Arrow.lift_sum Z X Y (outLeft w) hM (inLeft w) (outRight w) (inRight w)
    intro x v
    change w.e x (((w.e x).symm v).1,0) + w.e x (0,((w.e x).symm v).2) = v
    rw [← map_add]
    simp
  have leftInv : Function.LeftInverse (p.prod q) (i.coprod j) := by
    rintro ⟨x,y⟩
    change (p (i x + j y),q (i x + j y)) = (x,y)
    rw [map_add,map_add,pi,pj,qi,qj,add_zero,zero_add]
  have rightInv : Function.RightInverse (p.prod q) (i.coprod j) := total
  refine ⟨ContinuousLinearEquiv.ofBijective (i.coprod j)
    (LinearMap.ker_eq_bot.mpr leftInv.injective)
    (LinearMap.range_eq_top.mpr rightInv.surjective),?_,?_⟩
  · intro x
    change i x + j 0 = i x
    rw [map_zero,add_zero]
  · intro y
    change i 0 + j y = j y
    rw [map_zero,zero_add]

lemma compactColumn {H : B M} {S' : Summand H} (W : Space ν S')
    (hM : Closed M) (a : Arrow P R) (b : Arrow Q S')
    (u : Seam C E F) (v : Seam C G H)
    (comm : ∀ p z, v.e p (a.fn _ z) = b.fn _ (u.e p z))
    {L : X.model.V →L[ℂ] Y.model.V} {K : Z.model.V →L[ℂ] W.model.V}
    (hl : Compression.Realization ν X.model Y.model (extend P Q u) L)
    (hk : Compression.Realization ν Z.model W.model (extend R S' v) K) :
    IsCompactOperator (fun x => (Z.projection.compress W.projection K) (a.lift X Z hM x) -
      b.lift Y W hM (X.projection.compress Y.projection L x)) := by
  apply X.projection.column Y.projection Z.projection W.projection hM hl hk
    (a.realizes X Z hM) (b.realizes Y W hM)
  intro x ξ hn
  rw [Z.symbol,Y.symbol]
  apply LinearMap.ext
  intro z
  simp only [LinearMap.comp_apply]
  erw [extend_eval R S' v x ξ hn,extend_eval P Q u x ξ hn]
  let p := direction C x ξ hn
  change S'.i x (v.e p (R.r x (R.i x (R.r x (R.i x (a.fn x (P.r x z))))))) =
    S'.i x (b.fn x (Q.r x (Q.i x (Q.r x (Q.i x (u.e p (P.r x z)))))))
  erw [R.left,R.left,Q.left,Q.left,comm p]
  rfl

theorem sumValue (hM : Closed M) (a b c : Symbol C)
    (A : Space ν a.P) (A' : Space ν a.Q)
    (B₁ : Space ν b.P) (B₂ : Space ν b.Q)
    (D₁ : Space ν c.P) (D₂ : Space ν c.Q)
    (hs : SymbolSpec.Sum a b c) {n m k : ℤ}
    (ha : A.projection.HasValue A'.projection (extend a.P a.Q a.u) n)
    (hb : B₁.projection.HasValue B₂.projection (extend b.P b.Q b.u) m)
    (hc : D₁.projection.HasValue D₂.projection (extend c.P c.Q c.u) k) :
    k = n + m := by
  obtain ⟨l,r,comm⟩ := hs
  obtain ⟨L,hl,fl,rfl⟩ := ha
  obtain ⟨K,hk,fk,rfl⟩ := hb
  obtain ⟨U,hu,fu,rfl⟩ := hc
  obtain ⟨e,el,er⟩ := split A B₁ D₁ l hM
  obtain ⟨f,gl,gr⟩ := split A' B₂ D₂ r hM
  have h₁ := compactColumn A A' D₁ D₂ hM (inLeft l) (inLeft r) a.u c.u
    (fun p z => by
      have h := comm p z 0
      erw [map_zero (b.u.e p)] at h
      exact h) hl hu
  have h₂ := compactColumn B₁ B₂ D₁ D₂ hM (inRight l) (inRight r) b.u c.u
    (fun p z => by
      have h := comm p 0 z
      erw [map_zero (a.u.e p)] at h
      exact h) hk hu
  exact (Compression.sumOfColumns _ _ (D₁.projection.compress D₂.projection U)
    fl fk e f (by simp only [el,gl]; exact h₁) (by simp only [er,gr]; exact h₂)).choose_spec

theorem changeBase {H : B M} {S' : Summand H} (W : Space ν S')
    (hM : Closed M) (l : BaseIso P R) (r : BaseIso Q S')
    (u : Seam C E F) (v : Seam C G H)
    (comm : ∀ p z, r.e _ (u.e p z) = v.e p (l.e _ z))
    {n k : ℤ} (hu : X.projection.HasValue Y.projection (extend P Q u) n)
    (hv : Z.projection.HasValue W.projection (extend R S' v) k) : n = k := by
  have h := X.projection.composeValue Y.projection W.projection hM hu (baseValue Y W r hM)
  have g := X.projection.composeValue Z.projection W.projection hM (baseValue X Z l hM) hv
  rw [add_zero] at h
  rw [zero_add] at g
  apply X.projection.uniqueValue W.projection hM h g
  intro x ξ hn
  rw [Y.symbol,Z.symbol]
  apply LinearMap.ext
  intro z
  simp only [LinearMap.comp_apply]
  erw [extend_eval R S' v x ξ hn,extend_eval P Q u x ξ hn]
  let p := direction C x ξ hn
  change S'.i x (r.e x (Q.r x (Q.i x (Q.r x (Q.i x (u.e p (P.r x z))))))) =
    S'.i x (v.e p (R.r x (R.i x (R.r x (R.i x (l.e x (P.r x z)))))))
  erw [R.left,R.left,Q.left,Q.left,comm p]
  rfl

theorem pathValue {H : B M} {S' : Summand H} (W : Space ν S')
    (hM : Closed M) (l : BaseIso P R) (r : BaseIso Q S')
    (u : Seam C E F) (v : Seam C G H) (J : PathIso C E F)
    (start : ∀ p, J.e (p,0) = u.e p)
    (finish : ∀ p z, r.e _ (J.e (p,1) z) = v.e p (l.e _ z))
    (σ : ℝ → Psi.Symbol (ambient P) (ambient Q)) (hs : Psi.SmoothPath 0 σ)
    (he : ∀ t : unitInterval, σ t = extend P Q (slice J t))
    (hi : ∀ t : unitInterval, Psi.HomogeneousSymbol 0 (extend Q P (RadialSeams.inverse (slice J t))))
    {n k : ℤ} (hu : X.projection.HasValue Y.projection (extend P Q u) n)
    (hv : Z.projection.HasValue W.projection (extend R S' v) k) : n = k := by
  have inv (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : X.projection.InvertibleSymbol Y.projection (σ t) := by
    rw [show σ t = _ from he ⟨t,ht⟩]
    exact invertible _ _ _ _ _ X.symbol Y.symbol (hi _)
  have hom : Psi.HomogeneousSymbol 0 (σ 1) := by
    obtain ⟨C',a,h,_⟩ := hs
    exact ⟨C',a 1,h 1 (Set.right_mem_Icc.mpr zero_le_one)⟩
  obtain ⟨m,hm⟩ := X.projection.hasValue Y.projection hM hom (inv 1 (Set.right_mem_Icc.mpr zero_le_one))
  have h0 : σ 0 = extend P Q u := by
    rw [show σ 0 = _ from he 0]
    have eq : slice J 0 = u := by
      cases u
      unfold slice
      congr 1
      exact funext start
    rw [eq]
  have eq := X.projection.pathValue Y.projection hM hs inv (n := n) (by rwa [h0]) hm
  rw [show σ 1 = _ from he 1] at hm
  exact eq.trans (changeBase X Y Z W hM l r (slice J 1) v finish hm hv)
end Space

/-- Quantize the radial matrices on the fixed projection ranges. -/
theorem values (hM : Closed M) (C : SymbolSpec.Model M)
    (spaces : ∀ {E : B M} (P : Summand E), Space ν P) :
    ∃ f : Symbol C → ℤ, Laws f ∧ ∀ a,
      (spaces a.P).projection.HasValue (spaces a.Q).projection (extend a.P a.Q a.u) (f a) := by
  have ex (a : Symbol C) := value a.P a.Q a.u (spaces a.P).projection (spaces a.Q).projection
    hM (spaces a.P).symbol (spaces a.Q).symbol
    (RadialSeams.seam hM _ _ _ a.smooth).1 (RadialSeams.seam hM _ _ _ a.smooth).2
  choose f hf using fun a => (ex a).exists
  refine ⟨f,⟨?_,?_,?_⟩,hf⟩
  · intro a b c h
    exact Space.sumValue hM a b c (spaces _) (spaces _) (spaces _) (spaces _) (spaces _)
      (spaces _) h (hf a) (hf b) (hf c)
  · rintro a ⟨e,he⟩
    exact Space.unitValue (spaces _) (spaces _) e hM _ he (hf a)
  · intro a b l r J h h0 h1
    obtain ⟨σ,hs,he,hi⟩ := RadialSeams.path hM _ _ _ h
    exact Space.pathValue (spaces _) (spaces _) (spaces _) (spaces _) hM l r a.u b.u J
      h0 h1 σ hs he hi (hf a) (hf b)

namespace Space
variable {P Q} (X : Space ν P) (Y : Space ν Q)

lemma regularInc (s : Split D P) : Forget.Regular D (ambient P) s.inc :=
  fun a _ v i => (s.hi a v i).mono Set.inter_subset_left

lemma regularRet (s : Split D P) : Forget.Regular (ambient P) D s.ret :=
  fun _ b v i => (s.hr b v i).mono Set.inter_subset_right

variable {U' : Sobolev.Partition D Set.univ} {V' : Sobolev.Partition T Set.univ}
    (A : Sobolev.Scale.Model d U' 0) (B' : Sobolev.Scale.Model d V' 0)

theorem identify (hM : Closed M) (s : Split D P) :
    ∃ (e : A.V ≃L[ℂ] X.Fixed)
      (I : A.V →L[ℂ] X.model.V) (J : X.model.V →L[ℂ] A.V),
      Compression.Realization ν A X.model (fun x _ => s.inc x) I ∧
      Compression.Realization ν X.model A (fun x _ => s.ret x) J ∧
      (∀ x, X.projection.retract (I x) = e x) ∧ ∀ y : X.Fixed, J y.val = e.symm y := by
  have hi := principal _ hM (regularInc s)
  have hr := principal _ hM (regularRet s)
  obtain ⟨I,ei⟩ := Compression.realizeAction hM ν A X.model hi
  obtain ⟨J,ej⟩ := Compression.realizeAction hM ν X.model A hr
  have left : J.comp I = ContinuousLinearMap.id ℂ A.V := by
    have he : Psi.ExtendsAction ν A A (LinearMap.id) (J.comp I) := by
      have eq : (act _ (regularRet s)).comp (act _ (regularInc s)) = LinearMap.id := by
        apply LinearMap.ext
        intro f
        exact Subtype.ext (funext fun x => s.left x (f.val x))
      rw [← eq]
      exact fun f x hx => ej _ _ (ei f x hx)
    exact EllipticRegularity.uniqueExtension hM he (fun _ _ h => h)
  have right : I.comp J = X.projection.op := by
    have he : Psi.ExtendsAction ν X.model X.model (act _ (regularProj P)) (I.comp J) := by
      have eq : (act _ (regularInc s)).comp (act _ (regularRet s)) = act _ (regularProj P) := by
        apply LinearMap.ext
        intro f
        exact Subtype.ext (funext fun x => s.right x (f.val x))
      rw [← eq]
      exact fun f x hx => ei _ _ (ej f x hx)
    exact EllipticRegularity.uniqueExtension hM he X.extendsProj
  let L := X.projection.retract.comp I
  let K := J.comp X.projection.fixed.subtypeL
  have hl : Function.LeftInverse K L := by
    intro x
    change J (X.projection.op (I x)) = x
    rw [← right,ContinuousLinearMap.comp_apply,show J (I x) = x from DFunLike.congr_fun left x]
    exact DFunLike.congr_fun left x
  have hk : Function.RightInverse K L := by
    intro y
    change X.projection.retract ((I.comp J) y.val) = y
    rw [right,show X.projection.op y.val = y.val from sub_eq_zero.mp y.property,
      X.projection.retract_val]
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hl.injective)
    (LinearMap.range_eq_top.mpr hk.surjective)
  refine ⟨e,I,J,⟨_,hi,ei⟩,⟨_,hr,ej⟩,fun _ => rfl,?_⟩
  intro y
  exact e.injective ((hk y).trans (e.apply_symm_apply y).symm)

theorem inputValue (hM : Closed M) (s : Split D P) (t : Split T Q)
    {L : A.V →L[ℂ] B'.V} {σ : Psi.Symbol D T}
    (hl : Compression.Realization ν A B' σ L) (fl : IsFredholm L) :
    X.projection.HasValue Y.projection
      (fun x ξ => (t.inc x).comp ((σ x ξ).comp (s.ret x))) (fredholmIndex L fl) := by
  obtain ⟨e,_,J,_,hj,_,ej⟩ := identify X A hM s
  obtain ⟨f,I,_,hi,_,ei,_⟩ := identify Y B' hM t
  have h := hi.comp hM (hl.comp hM hj)
  refine ⟨_,h,?_⟩
  have eq : X.projection.compress Y.projection (I.comp (L.comp J)) =
      f.toContinuousLinearMap.comp (L.comp e.symm.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro x
    change Y.projection.retract (I (L (J x.val))) = f (L (e.symm x))
    rw [ej,ei]
  rw [eq]
  exact IndexGeometry.AN10.Fredholm.transportIndex L fl e.symm f

theorem compareInput (hM : Closed M) (s : Split D P) (t : Split T Q)
    {L : Psi.Action D T} {σ : Psi.Symbol D T}
    (ep : Psi.Elliptic 0 L) (hp : Psi.PrincipalSymbol 0 L σ)
    (u : Seam C E F) {n : ℤ}
    (hn : X.projection.HasValue Y.projection (extend P Q u) n)
    (he : ∀ x ξ, ξ ≠ 0 →
      extend P Q u x ξ = (t.inc x).comp ((σ x ξ).comp (s.ret x))) : n = L.index := by
  obtain ⟨U⟩ := Sobolev.Scale.partition_exists hM D
  obtain ⟨V⟩ := Sobolev.Scale.partition_exists hM T
  obtain ⟨A⟩ := Sobolev.Scale.model_exists (d := d) hM U 0
  obtain ⟨B'⟩ := Sobolev.Scale.model_exists (d := d) hM V 0
  have h := smoothIndex hM ep ν U V 0
  rw [add_zero] at h
  obtain ⟨K,hk,fk,ik⟩ := h A B'
  exact (X.projection.uniqueValue Y.projection hM hn
    (inputValue X Y A B' hM s t (L := K) (σ := σ) ⟨L,hp,hk⟩ fk) he).trans ik
end Space

lemma principal_zero {L : Psi.Action D T} {σ : Psi.Symbol D T}
    (hp : Psi.PrincipalSymbol 0 L σ) (x : M) (ξ : Cotangent M x) (hn : ξ ≠ 0)
    (r : ℝ) (hr : 0 < r) : σ x (r • ξ) = σ x ξ := by
  obtain ⟨R,K,b,_,_,hb,he⟩ := hp
  obtain ⟨i,hi⟩ := R.atlas.cover (R.base x)
  let z := R.atlas.chart i (R.base x)
  have eq : b i (z,LocalCalculus.covector R i x (r • ξ)) =
      b i (z,LocalCalculus.covector R i x ξ) := by
    ext j k : 1
    have h := (hb.1.1 i).1 j k z ((R.atlas.chart i).map_source hi) _
      (LocalCalculus.covector_ne R i hn) r hr
    rw [Real.rpow_zero,one_smul] at h
    exact h
  apply LinearMap.ext
  intro v
  apply (T.coord (R.center i) x).injective
  rw [he i x hi _ (smul_ne_zero hr.ne' hn),he i x hi _ hn]
  exact congrArg (fun A => Matrix.toLin' A (D.coord (R.center i) x v)) eq

lemma fromSphere {L : Psi.Action D T} {σ : Psi.Symbol D T}
    (hp : Psi.PrincipalSymbol 0 L σ)
    (s : Split D P) (t : Split T Q)
    (hs : ∀ p : S C, extend P Q u (πs C p) (eta C p) =
      (t.inc _).comp ((σ _ (eta C p)).comp (s.ret _))) :
    ∀ x ξ, ξ ≠ 0 → extend P Q u x ξ = (t.inc x).comp ((σ x ξ).comp (s.ret x)) := by
  intro x ξ hn
  let r := (rad C (point C x ξ))⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (RadialSeams.positive C x ξ hn))
  have e : eta C (direction C x ξ hn) = r • ξ := by
    change C.dual x (r • (C.dual x).symm ξ) = _
    rw [map_smul,LinearEquiv.apply_symm_apply]
  have h := hs (direction C x ξ hn)
  change extend P Q u x (eta C (direction C x ξ hn)) =
    (t.inc x).comp ((σ x (eta C (direction C x ξ hn))).comp (s.ret x)) at h
  rwa [e,homogeneous _ _ _ _ _ hn _ hr,principal_zero hp _ _ hn _ hr] at h

/-- The order correction preserves the smooth index and the relative class,
even when the metric defining the disk differs from the correction metric. -/
theorem reduceClass (hM : Closed M) (ν : Sobolev.DensityMeasure d)
    {m : ℝ} {L : Psi.Action D T} {σ : Psi.Symbol D T}
    (ep : Psi.Elliptic m L) (hp : Psi.PrincipalSymbol m L σ)
    {t : Triple (A C)} (ht : Clutches C σ t) :
    ∃ (K : Psi.Action D T) (τ : Psi.Symbol D T) (w : Triple (A C)),
      Psi.Elliptic 0 K ∧ Psi.PrincipalSymbol 0 K τ ∧ K.index = L.index ∧
      Clutches C τ w ∧ Rel t w := by
  obtain ⟨g,hg⟩ := OrderSymbolClass.prove_comparison hM
  obtain ⟨w,hw,hw'⟩ := hg C (-m) σ t ht
  obtain ⟨U⟩ := Sobolev.Scale.partition_exists hM D
  obtain ⟨V⟩ := Sobolev.Scale.partition_exists hM T
  obtain ⟨R,hr,_,_,ek,_,hc⟩ := prove_reduction hM ep hp g ν (partitionMetric U) U V
  let τ : Psi.Symbol D T := fun x ξ => (σ x ξ).comp (OrderChange.radial g D (-m) x ξ)
  have hk : Psi.PrincipalSymbol 0 (L.comp R) τ := by
    have h := LocalCalculus.composition hM hr hp
    rw [add_neg_cancel] at h
    exact h
  refine ⟨_,τ,w,ek,hk,?_,hw',hw⟩
  obtain ⟨X⟩ := Sobolev.Scale.model_exists (d := d) hM U 0
  obtain ⟨Y⟩ := Sobolev.Scale.model_exists (d := d) hM U (0+m)
  obtain ⟨Z⟩ := Sobolev.Scale.model_exists (d := d) hM V 0
  obtain ⟨I,J,_,hj,hij,_,fj,fij,eq⟩ := hc 0 X Y Z
  obtain ⟨B,hb,fb,ib⟩ := smoothIndex hM ep ν U V 0 Y Z
  have h := smoothIndex hM ek ν U V 0
  rw [add_zero] at h
  obtain ⟨A,ha,fa,ia⟩ := h X Z
  have eb := EllipticRegularity.uniqueExtension hM hb hj
  subst B
  have ea := EllipticRegularity.uniqueExtension hM ha hij
  subst A
  exact ia.symm.trans (eq.trans ib)

end Radial

open Radial

/-- The index descends to stable triples and agrees with every Sobolev realization. -/
theorem prove_analytic : analytic := by
  intro M hM C
  by_cases hd : ∃ d : PositiveDensity M, Nonempty (Sobolev.DensityMeasure d)
  · obtain ⟨d,⟨ν⟩⟩ := hd
    let spaces : ∀ {E : B M} (P : Summand E), Space ν P :=
      fun {E} P => Classical.choice (space_exists P hM ν)
    obtain ⟨f,hf,hv⟩ := values hM C spaces
    obtain ⟨ind,ha,hr⟩ := descend hM f hf
    refine ⟨ind,ha,?_⟩
    intro D T m L σ ep hp
    refine ⟨clutches_exists hM C ep hp,?_⟩
    intro t ht
    obtain ⟨K,τ,w,ek,hk,ei,hw,rel⟩ := reduceClass hM ν ep hp ht
    obtain ⟨a,z,hz,hrel,s,b,hs⟩ := SmoothSplitSymbol.exists_split hM C ek hk w hw
    have he (p : S C) : extend a.P a.Q a.u (πs C p) (eta C p) =
        (b.inc _).comp ((τ _ (eta C p)).comp (s.ret _)) := by
      apply LinearMap.ext
      intro v
      exact (onSphere a.P a.Q a.u p v).trans (hs p v)
    have val := Space.compareInput (spaces a.P) (spaces a.Q) hM s b ek hk a.u (hv a)
      (fromSphere a.P a.Q a.u hk s b he)
    have eq : mk t = mk z := Quotient.sound (s := tripleSetoid (A C)) (rel.trans hrel)
    rw [eq,hr a z hz,val,ei]
    intro d' ν'
    exact smoothIndex hM ep ν'
  · refine ⟨fun _ => 0,fun _ _ => (add_zero _).symm,?_⟩
    intro D T m L σ ep hp
    refine ⟨clutches_exists hM C ep hp,?_⟩
    intro t ht d ν
    exact (hd ⟨d,⟨ν⟩⟩).elim

/-- Transport the triple index to the compactly supported group on the
cotangent bundle, with the same value on each clutched principal symbol. -/
theorem analyticOnCompactSupport (hM : Closed M) (C : SymbolSpec.Model M) :
    ∃ (_ : T2Space C.V.Total) (_ : LocallyCompactSpace C.V.Total)
      (e : Classes (A C) ≃ BundleKSpec.compactSupport 0 C.V.Total)
      (I : BundleKSpec.compactSupport 0 C.V.Total →+ ℤ),
      (∀ a b, e (add a b) = e a + e b) ∧
      ∀ {D T : SmoothBundle M ℂ} {m : ℝ} {P : Psi.Action D T} {σ : Psi.Symbol D T},
        Psi.Elliptic m P → Psi.PrincipalSymbol m P σ →
        (∃ t, Clutches C σ t) ∧ ∀ t, Clutches C σ t → HasIndex m P (I (e (mk t))) := by
  obtain ⟨ind,ha,hv⟩ := prove_analytic hM C
  obtain ⟨ht,hl,e,I,he,hi⟩ := compactSupportIndex hM (C := C) ind ha
  refine ⟨ht,hl,e,I,he,?_⟩
  intro D T m P σ ep hp
  obtain ⟨h,hval⟩ := hv ep hp
  refine ⟨h,?_⟩
  intro t hσ
  rw [hi]
  intro d ν
  exact hval t hσ ν
end IndexGeometry.GEO12.D01_01
