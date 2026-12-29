import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.D01_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.IncidenceEmbedding
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.CosetAverages

open MeasureTheory AN06.Groups.Haar Specs.JointExpansions.AN16
open scoped ComplexConjugate ContDiff Manifold

namespace JointExpansions.AN16

private theorem pullPairing {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {m : Measure U} {n : Measure V} {p : U → V} (hp : MeasurePreserving p m n)
    {F : V → ℂ} (hf : Integrable F n) :
    (∫ x, F x ∂n) = ∫ y, F (p y) ∂m := by
  rw [← hp.map_eq] at hf ⊢
  exact integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable

section
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {H K : Subgroup G} [CompactSpace K] [T2Space G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    [MeasurableSpace (G ⧸ H)] [MeasurableSpace (G ⧸ K)]
    {X : CosetModel E H} {Y : CosetModel E K}
    {μ : Measure (G ⧸ H)} {ν : Measure (G ⧸ K)}
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν}

private theorem fiberPair [SecondCountableTopology G] (ht : FiberOperator X Y T)
    (hr : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (compactHaar G) μ)
    (hq : MeasurePreserving (QuotientGroup.mk : G → G ⧸ K) (compactHaar G) ν)
    (f : Lp ℂ 2 μ) (b : Lp ℂ 2 ν) :
    Integrable (fun g : G => f (g : G ⧸ H) * conj (b (g : G ⧸ K))) (compactHaar G) ∧
    inner ℂ b (T f) = ∫ g : G, f (g : G ⧸ H) * conj (b (g : G ⧸ K)) ∂compactHaar G := by
  let m := compactHaar G
  let d := compactHaar K
  let r : G → G ⧸ H := QuotientGroup.mk
  let q : G → G ⧸ K := QuotientGroup.mk
  let F (g : G) := f (r g) * conj (b (q g))
  have hi : Integrable F m :=
    ((Lp.memLp f).comp_measurePreserving hr).integrable_mul
      ((Lp.memLp b).comp_measurePreserving hq).star
  refine ⟨hi, ?_⟩
  let P (z : G × K) := z.1 * (z.2 : G)
  have hp : MeasurePreserving P (m.prod d) m := by
    have hs : MeasurePreserving (fun z : K × G => (z.1, z.2 * (z.1 : G)))
        (d.prod m) (d.prod m) :=
      (MeasurePreserving.id d).skew_product (g := fun k g => g * (k : G))
        (measurable_snd.mul (measurable_subtype_coe.comp measurable_fst))
        (Filter.Eventually.of_forall fun k => ((groupProbability G).2.2.2.2.2.1 (k : G)).map_eq)
    exact (show MeasurePreserving Prod.snd (d.prod m) m from measurePreserving_snd).comp
      (hs.comp Measure.measurePreserving_swap)
  obtain ⟨A,_,ha,_,ht',_⟩ := ht
  have he := (ht' f (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).2
  rw [Lp.toLp_coeFn] at he
  rw [L2.inner_def, pullPairing hq (L2.integrable_inner (𝕜 := ℂ) b (T f)),
    pullPairing hp hi, integral_prod (fun z => F (P z)) (hp.integrable_comp_of_integrable hi)]
  apply integral_congr_ae
  filter_upwards [hq.quasiMeasurePreserving.ae_eq_comp he] with g hg
  change T f (q g) = A f (q g) at hg
  change inner ℂ (b (q g)) (T f (q g)) = _
  rw [RCLike.inner_apply, hg, ha, ← integral_mul_const]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun k => by
    simp only [F, P, q, r, QuotientGroup.mk_mul_of_mem g k.property]

private theorem fiberTranslate (ht : FiberOperator X Y T) (a : G)
    (hx : MeasurePreserving (fun x : G ⧸ H => a • x) μ μ)
    (hy : MeasurePreserving (fun y : G ⧸ K => a • y) ν ν)
    (f : Lp ℂ 2 μ) :
    T (Lp.compMeasurePreserving _ hx f) = Lp.compMeasurePreserving _ hy (T f) := by
  obtain ⟨A,_,ha,_,rep,_⟩ := ht
  have hf := (Lp.stronglyMeasurable f).measurable
  have he := (rep f hf (Lp.memLp f)).2
  rw [Lp.toLp_coeFn] at he
  have he' := (rep _ (hf.comp hx.measurable) ((Lp.memLp f).comp_measurePreserving hx)).2
  rw [← Lp.toLp_compMeasurePreserving (Lp.memLp f) hx, Lp.toLp_coeFn] at he'
  apply Lp.ext
  refine he'.trans (Filter.EventuallyEq.trans ?_
    ((Lp.coeFn_compMeasurePreserving (T f) hy).trans
      (hy.quasiMeasurePreserving.ae_eq_comp he)).symm)
  refine Filter.Eventually.of_forall fun y => ?_
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
  change A _ (g : G ⧸ K) = A f ((a * g : G) : G ⧸ K)
  rw [ha, ha]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun k => ?_
  change f ((a * (g * (k : G)) : G) : G ⧸ H) = f ((a * g * (k : G) : G) : G ⧸ H)
  rw [mul_assoc]

end

theorem doubleFibration : Specs.JointExpansions.AN16.doubleFibration := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ _ H K _ _ _ _ hH hK
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  letI : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  obtain ⟨_,_,_,_,_,hr,hμ,hx⟩ := compactCosetProbability G H hH
  obtain ⟨_,_,_,_,_,hq,hν,hy⟩ := compactCosetProbability G K hK
  obtain ⟨X,Y,Z,p,q,emb⟩ := incidenceEmbedding (E := E) H K hH hK
  obtain ⟨A,T,ht⟩ := cosetAverages H K hK X Y
  obtain ⟨B,S,hs⟩ := cosetAverages K H hH Y X
  have t : FiberOperator X Y T := ⟨A,ht⟩
  have s : FiberOperator Y X S := ⟨B,hs⟩
  refine ⟨hμ,hν,X,Y,Z,p,q,emb,T,S,t,s,?_,?_⟩
  · intro f b
    obtain ⟨hi,he⟩ := fiberPair t hr hq f b
    refine ⟨hi,he,?_⟩
    rw [← inner_conj_symm, (fiberPair s hq hr b f).2, he, ← integral_conj]
    simp only [map_mul, starRingEnd_self_apply, mul_comm]
  · intro a
    exact ⟨hx _, hy _, fiberTranslate t _ (hx _) (hy _), fiberTranslate s _ (hy _) (hx _)⟩

end JointExpansions.AN16
