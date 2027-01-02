import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EnergyMetric
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftBundleGeometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CornerMetric
import Mathlib.Analysis.Matrix.Order

noncomputable section
namespace IndexGeometry.GEO12.EnergyMetric
open CompactProduct LiftBundleGeometry ProductCorners Sobolev.Scale Set
open scoped _root_.Manifold ContDiff Topology ComplexOrder Kronecker
open private smoothMul from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolRules
set_option maxHeartbeats 1200000

variable {K : CompactGroup} {F X M : Manifold} {P : Principal K X}
  {r : BaseAction K F} {Z : Associated P r M}
  {E : SmoothBundle X ℂ} {V : SmoothBundle F ℂ} {L : LinearAction r V}

abbrev TensorMetric : Spec.tensorMetricSignature := @Spec.TensorMetric

def gram (g : E.Metric) (a x : X) : Matrix (Fin E.rank) (Fin E.rank) ℂ :=
  fun j i => g.h x (basisField E a i x) (basisField E a j x)

lemma expand (g : E.Metric) (a x : X) (u v : E.fiber x) :
    g.h x u v = ∑ j, ∑ i, star (E.coord a x v j) * (gram g a x j i * E.coord a x u i) := by
  rw [g.hermitian x v u, CornerMetric.expandFirst g a x v u, star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul, ← g.hermitian, CornerMetric.expandFirst g a x u, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by unfold gram; ring

lemma gram_pos (g : E.Metric) (a x : X) : (gram g a x).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    exact (g.hermitian _ _ _).symm
  intro z hz
  let u := (E.coord a x).symm z
  have hu : u ≠ 0 := (map_ne_zero_iff _ (E.coord a x).symm.injective).mpr hz
  have he := expand g a x u u
  simp only [u, LinearEquiv.apply_symm_apply] at he
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum]
  rw [← he, Complex.pos_iff]
  refine ⟨g.positive x u hu,?_⟩
  have hi := congrArg Complex.im (g.hermitian x u u)
  rw [Complex.star_def, Complex.conj_im] at hi
  linarith

variable (C : Coeff Z E L) (g : E.Metric) (l : V.Metric)

def localPair (a : X) (q : P.Q) (y : F) (w t : C.total.fiber (Z.pair q y)) :=
  ∑ j, ∑ i, gram g a (P.π q) j i * l.h y (C.rows a q y w i) (C.rows a q y t j)

lemma byCols (a : X) (b : F) (q : P.Q) (y : F) (w t : C.total.fiber (Z.pair q y)) :
    localPair C g l a q y w t =
    ∑ k, ∑ m, gram l b y k m * g.h _ (C.cols b q y w m) (C.cols b q y t k) := by
  unfold localPair
  simp_rw [expand l b y, expand g a (P.π q), C.rectangle, Finset.mul_sum]
  conv_lhs => rw [← Fintype.sum_prod_type']; enter [2,p]; rw [← Fintype.sum_prod_type']
  conv_rhs => rw [← Fintype.sum_prod_type']; enter [2,p]; rw [← Fintype.sum_prod_type']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma pos (a : X) (q : P.Q) (y : F) (w : C.total.fiber (Z.pair q y)) (hw : w ≠ 0) :
    0 < RCLike.re (localPair C g l a q y w w) := by
  let z := fun p : Fin E.rank × Fin V.rank => C.frame a y q y w p.1 p.2
  have hz : z ≠ 0 := by
    intro e
    apply hw
    apply (C.frame a y q y).injective
    rw [map_zero]
    exact funext fun i => funext fun j => congrFun e (i,j)
  have hp := ((gram_pos g a (P.π q)).kronecker (gram_pos l y y)).dotProduct_mulVec_pos hz
  suffices localPair C g l a q y w w =
      star z ⬝ᵥ ((gram g a (P.π q) ⊗ₖ gram l y y).mulVec z) by
    rw [this]
    exact (Complex.pos_iff.mp hp).1
  unfold localPair
  simp only [expand l y y, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Pi.star_apply, Matrix.kronecker_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun m _ => ?_
  simp only [z, Coeff.frame, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply]
  ring

def pair (m : M) (w t : C.total.fiber m) : ℂ :=
  localPair C g l (Z.base m) (Z.rep m).1 (Z.rep m).2
    ((Z.onto m).symm ▸ w) ((Z.onto m).symm ▸ t)

lemma changeRep (hl : MetricInvariant L l) (a : X) (q : P.Q) (y : F)
    (s t : ∀ m, C.total.fiber m) (i : Fin P.n) (hi : P.π q ∈ P.U i) :
    localPair C g l a q y (s _) (t _) =
    localPair C g l a (P.sec i (Z.base (Z.pair q y))) (Z.read i (Z.pair q y)) (s _) (t _) := by
  rw [Z.proj, Results.read_pair Z i q hi]
  unfold localPair
  unfold MetricInvariant at hl
  simp only [C.covariance a _ _ _ s, C.covariance a _ _ _ t, hl,
    P.proj i _ hi]
  rw [P.trivial i q hi]

lemma depCast {D : M → Type} (s : ∀ m, D m) {a b : M} (e : a = b) : e.symm ▸ s b = s a := by cases e; rfl

lemma pair_section (hl : MetricInvariant L l) (a : X) (q : P.Q) (y : F)
    (s t : ∀ m, C.total.fiber m) :
    pair C g l (Z.pair q y) (s _) (t _) = localPair C g l a q y (s _) (t _) := by
  obtain ⟨i,hi⟩ := Results.covers P (P.π q)
  have hu := P.supp i hi
  let m := Z.pair q y
  have he : P.π (Z.rep m).1 = P.π q :=
    (Z.proj _ _).symm.trans ((congrArg Z.base (Z.onto m)).trans (Z.proj q y))
  have cast (s : ∀ m, C.total.fiber m) :
      (Z.onto m).symm ▸ s m = s (Z.pair (Z.rep m).1 (Z.rep m).2) :=
    depCast s (Z.onto m)
  change pair C g l m (s m) (t m) = _
  unfold pair
  rw [cast s, cast t, byCols C g l _ (Z.rep m).2, ← byCols C g l a,
    changeRep C g l hl a _ _ s t i (he.symm ▸ hu), Z.onto m]
  exact (changeRep C g l hl a q y s t i hu).symm

lemma pair_eq (hl : MetricInvariant L l) (a : X) (q : P.Q) (y : F)
    (w t : C.total.fiber (Z.pair q y)) :
    pair C g l _ w t = localPair C g l a q y w t := by
  let m := Z.pair q y
  let s (v : C.total.fiber m) (n : M) := (C.total.coord m n).symm (C.total.coord m m v)
  simpa only [s,m,LinearEquiv.symm_apply_apply] using pair_section C g l hl a q y (s w) (s t)

lemma pure_eq (hl : MetricInvariant L l) (i : Fin P.n) (x : X) (hx : x ∈ P.U i) (y : F)
    (w t : C.total.fiber (Z.enter i (x,y))) (u : E.fiber x) (v : V.fiber y)
    (u' : E.fiber x) (v' : V.fiber y)
    (hw : Pure C i x hx y w u v) (ht : Pure C i x hx y t u' v') :
    pair C g l _ w t = g.h x u u' * l.h y v v' := by
  have col (k m) : g.h _ (C.cols y (P.sec i x) y w m) (C.cols y (P.sec i x) y t k) =
      g.h x (V.coord y y v m • u) (V.coord y y v' k • u') := by
    rw [← hw y m, ← ht y k]
    apply CornerMetric.pair_eq g (P.proj i x hx)
    · exact (eqRec_heq _ _).symm
    · exact (eqRec_heq _ _).symm
  refine (pair_eq C g l hl x (P.sec i x) y w t).trans ?_
  refine (byCols C g l x y (P.sec i x) y w t).trans ?_
  rw [expand l y y]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  erw [col, g.linear, g.hermitian x _ u, g.linear, star_mul, ← g.hermitian]
  ring

lemma gramSmooth (g : E.Metric) (a : X) (j i : Fin E.rank) :
    ContMDiffAt X.model 𝓘(ℝ,ℂ) ∞ (fun x => gram g a x j i) a := by
  have hs (k) : E.SectionOn (E.patch a) (basisField E a k) :=
    fun b n => ContMDiffOn.mono (E.transition b a _ n) fun _ hy => ⟨hy.2,hy.1⟩
  exact (g.smooth _ (E.opened a) _ _ (hs i) (hs j)).contMDiffAt
    ((E.opened a).mem_nhds (E.covers a))

variable {U : Set M} (ho : IsOpen U) {s t : ∀ m, C.total.fiber m}
include ho in
lemma rowSmooth (hs : C.total.SectionOn U s) (q : P.Q) (y : F) (hu : Z.pair q y ∈ U)
    (i : Fin E.rank) (k : Fin V.rank) :
    ContMDiffAt (P.Q.model.prod F.model) 𝓘(ℝ,ℂ) ∞
      (fun p : P.Q × F => V.coord y p.2 (C.rows (P.π q) p.1 p.2 (s _) i) k) (q,y) := by
  let _ := smoothMul ℂ
  let c := Z.pair q y
  have he (p : P.Q × F) :
      V.coord y p.2 (C.rows (P.π q) p.1 p.2 (s _) i) k =
      ∑ n, C.total.coord c (Z.pair p.1 p.2) (s _) n *
        V.coord y p.2 (C.rows (P.π q) p.1 p.2 (basisField C.total c n _) i) k := by
    let m := Z.pair p.1 p.2
    have e : s m = ∑ n, C.total.coord c m (s m) n • basisField C.total c n m := by
      apply (C.total.coord c m).injective
      rw [map_sum]
      funext j
      simp [Finset.sum_apply,Pi.single_apply,basisField]
    change V.coord y p.2 (C.rows (P.π q) p.1 p.2 (s m) i) k = _
    conv_lhs => rw [e]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,m]
  simp_rw [he]
  apply ContMDiffAt.sum
  intro n _
  apply (((hs c n).contMDiffAt ((ho.inter (C.total.opened c)).mem_nhds
    ⟨hu,C.total.covers c⟩)).comp (q,y) Z.smooth.contMDiffAt).mul
  apply (C.forward (P.π q) y c (Pi.single n 1) i k).contMDiffAt
  exact Filter.inter_mem
    ((P.smooth.continuous.comp continuous_fst).continuousAt.preimage_mem_nhds
      ((E.opened _).mem_nhds (E.covers _)))
    (Filter.inter_mem (continuous_snd.continuousAt.preimage_mem_nhds
      ((V.opened _).mem_nhds (V.covers _))) (Z.smooth.continuous.continuousAt.preimage_mem_nhds
      ((C.total.opened c).mem_nhds (C.total.covers c))))

include ho in
lemma pullSmooth (hl : MetricInvariant L l) (hs : C.total.SectionOn U s)
    (ht : C.total.SectionOn U t) (q : P.Q) (y : F) (hu : Z.pair q y ∈ U) :
    ContMDiffAt (P.Q.model.prod F.model) 𝓘(ℝ,ℂ) ∞
      (fun p : P.Q × F => pair C g l (Z.pair p.1 p.2) (s _) (t _)) (q,y) := by
  let _ := smoothMul ℂ
  simp_rw [pair_section C g l hl (P.π q) _ _ s t, localPair, expand l y]
  apply ContMDiffAt.sum
  intro j _
  apply ContMDiffAt.sum
  intro i _
  apply ((gramSmooth g (P.π q) j i).comp (f := fun p : P.Q × F => P.π p.1)
    (q,y) (P.smooth.contMDiffAt.comp _ contMDiffAt_fst)).mul
  apply ContMDiffAt.sum
  intro k _
  apply ContMDiffAt.sum
  intro m _
  apply ContMDiffAt.mul
  · exact Complex.conjCLE.toContinuousLinearMap.contMDiff.contMDiffAt.comp (q,y)
      (rowSmooth C ho ht q y hu j k)
  exact ((gramSmooth l y k m).comp (q,y) contMDiffAt_snd).mul (rowSmooth C ho hs q y hu i m)

include ho in
lemma smooth (hl : MetricInvariant L l) (hs : C.total.SectionOn U s)
    (ht : C.total.SectionOn U t) :
    ScalarOn M U (fun m => pair C g l m (s m) (t m)) := by
  intro m hm
  obtain ⟨i,hi⟩ := Results.covers P (Z.base m)
  have hr : m ∈ Z.region i := P.supp i hi
  let f := fun n => (P.sec i (Z.base n), Z.read i n)
  have hf : ContMDiffAt M.model (P.Q.model.prod F.model) ∞ f m :=
    (((P.secSmooth i).contMDiffAt ((P.opened i).mem_nhds hr)).comp m
      Z.baseSmooth.contMDiffAt).prodMk
      (contMDiffAt_snd.comp m ((Results.leave_smooth Z i).contMDiffAt
        ((Results.region_open Z i).mem_nhds hr)))
  have he (n) (hn : n ∈ Z.region i) : Z.pair (f n).1 (f n).2 = n :=
    Results.enter_leave Z i n hn
  have hu : Z.pair (f m).1 (f m).2 ∈ U := by rwa [he m hr]
  apply ContMDiffAt.contMDiffWithinAt
  apply ((pullSmooth C g l ho hl hs ht _ _ hu).comp m hf).congr_of_eventuallyEq
  filter_upwards [(Results.region_open Z i).mem_nhds hr] with n hn
  change _ = pair C g l (Z.pair (f n).1 (f n).2) (s _) (t _)
  rw [he n hn]

def productMetric (hl : MetricInvariant L l) : C.total.Metric where
  h := pair C g l
  add := by
    intro m
    rw [← Z.onto m]
    intro u v w
    simp only [pair_eq C g l hl (Z.base m), localPair, map_add, Pi.add_apply,
      l.add, mul_add, Finset.sum_add_distrib]
  linear := by
    intro m
    rw [← Z.onto m]
    intro a v w
    simp only [pair_eq C g l hl (Z.base m), localPair, map_smul, Pi.smul_apply,
      l.linear, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  hermitian := by
    intro m
    rw [← Z.onto m]
    intro v w
    simp only [pair_eq C g l hl (Z.base m), localPair, star_sum, star_mul, gram]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [← l.hermitian, ← g.hermitian, mul_comm]
  positive := by
    intro m
    rw [← Z.onto m]
    intro v hv
    rw [pair_eq C g l hl (Z.base m)]
    exact pos C g l _ _ _ v hv
  smooth _ hU _ _ hs ht := smooth C g l hU hl hs ht

theorem tensor (hl : MetricInvariant L l) :
    TensorMetric C g l (productMetric C g l hl) :=
  pure_eq C g l hl

theorem metrics (d : BundleData) (c : Corners d) (hc : ProductCorners.Compatible c) :
    ∃ (u : d.D.total.Metric) (v : c.fourth.total.Metric)
      (h : d.H.total.Metric) (k : d.W.total.Metric),
      TensorMetric d.D c.a.h c.b.h u ∧ TensorMetric c.fourth c.a.k c.b.k v ∧
      TensorMetric d.H c.a.k c.b.h h ∧ TensorMetric d.W c.a.h c.b.k k :=
  ⟨_, _, _, _, tensor d.D c.a.h c.b.h hc.2.1, tensor c.fourth c.a.k c.b.k hc.2.2,
    tensor d.H c.a.k c.b.h hc.2.1, tensor d.W c.a.h c.b.k hc.2.2⟩

example : Spec.metrics := metrics

end IndexGeometry.GEO12.EnergyMetric
