import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SKernelLimit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SPlanes
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransversePreimage
import Batteries.Tactic.OpenPrivate

namespace JointTopology.Whitney
open SmoothManifolds hiding ModelChart Euclidean
open SmoothManifolds.ModelData SmoothManifolds.FiniteRegularityData
open Filter Topology Module KernelContracts
open private rankLimit evalLimit from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SPlanes
noncomputable section
universe u v
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N] {S : Manifold n k M} {T : Manifold m l N}

theorem flattenTarget : flattenTargetType.{v} := by
  intro m l N _ T P p e d he hd hp hq
  exact TransversePreimage.immersion_coordinate_retraction P.smooth T Subtype.val
    P.embedded.1 p (P.embedded.2.2.1 p) e d he hd hp hq

private theorem continuousD (g : M → N) (hg : IsSmooth S T g)
    {c : ModelChart n k M} {d : ModelChart m l N}
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    {a : M} (ha : a ∈ c.source) (hb : g a ∈ d.source) :
    ContinuousAt (chartDerivative c d g) a := by
  obtain ⟨U,hU,hu,F,hF,he⟩ := (hg a).2 c hc d hd ha hb
  have h : ContinuousAt (fun x => (c x).val) a :=
    continuous_subtype_val.continuousAt.comp (c.continuousAt ha)
  apply ((hF.fderiv_of_isOpen (m := (⊤ : ℕ∞)) hU (by simp)).continuousOn.continuousAt
    (hU.mem_nhds hu) |>.comp (f := fun x => (c x).val) h).congr
  filter_upwards [c.open_source.mem_nhds ha, h.preimage_mem_nhds (hU.mem_nhds hu),
    he.eventuallyEq_nhds] with x hx hxU heq
  exact (FiniteRegularity.coordinateDerivative_eq c _ x hx _
    ⟨F, ((hF.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt, heq⟩).symm

private def D (c : ModelChart n k M) (d : ModelChart m l N) (g : M → N) (x : M) :=
  (chartDerivative c d g x).comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

private theorem rankFormula (U : Plane n) (L : E n →ₗ[ℝ] Euclidean m) :
    finrank ℝ (U.map L) + finrank ℝ (U ⊓ LinearMap.ker L : Plane n) = finrank ℝ U := by
  have h := (L.comp U.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype] at h
  have he : (LinearMap.ker (L.comp U.subtype)).map U.subtype = U ⊓ LinearMap.ker L := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · intro hx
      exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩
  rw [← he, ← (Submodule.equivMapOfInjective U.subtype U.subtype_injective _).finrank_eq]
  exact h

private theorem atPoint (A : Stratum S) (P : Stratum T) (g : M → N)
    (r : A.carrier → P.carrier) (hg : IsSmooth S T g)
    (heq : ∀ x, (r x).val = g x.val) (hr : IsSmooth A.smooth P.smooth r)
    (hs : MapClassData.IsSubmersion A.smooth P.smooth r)
    {c : ModelChart n k M} {d : ModelChart m l N}
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (a : A.carrier) (ha : a.val ∈ c.source) (hb : g a.val ∈ d.source) :
    fiberPlane c A P r a = tangentPlane c A a ⊓ LinearMap.ker (D c d g a.val).toLinearMap ∧
    finrank ℝ ((tangentPlane c A a).map (D c d g a.val).toLinearMap) = P.dim := by
  let e := Classical.choose (A.smooth.smoothStructure.property.1.1 a)
  let f := Classical.choose (P.smooth.smoothStructure.property.1.1 (r a))
  obtain ⟨he,hae⟩ : e ∈ A.smooth.smoothStructure.val ∧ a ∈ e.source :=
    Classical.choose_spec (A.smooth.smoothStructure.property.1.1 a)
  obtain ⟨hf,haf⟩ : f ∈ P.smooth.smoothStructure.val ∧ r a ∈ f.source :=
    Classical.choose_spec (P.smooth.smoothStructure.property.1.1 (r a))
  have hbd : (r a).val ∈ d.source := heq a ▸ hb
  let J := chartDerivative f d Subtype.val (r a)
  let R := chartDerivative e f r a
  let I := chartDerivative e c Subtype.val a
  have hj : Function.Injective J := (MapClasses.chart_invariants P.smooth T Subtype.val
    (manifoldContDiff_of_le ⊤ 1 _ _ _ le_top P.embedded.1) (r a) f d hf hd haf hbd).2.1.mp
      (P.embedded.2.2.1 _)
  have hr' : Function.Surjective R := (MapClasses.chart_invariants A.smooth P.smooth r
    (manifoldContDiff_of_le ⊤ 1 _ _ _ le_top hr) a e f he hf hae haf).2.2.mp (hs a)
  have comm : (chartDerivative c d g a.val).comp I = J.comp R := by
    have h₁ := FiniteRegularity.chartDerivative_comp ⊤ le_top e c d Subtype.val g a hae
      (A.embedded.1 a).1 ((A.embedded.1 a).2 e he c hc hae ha) ((hg a.val).2 c hc d hd ha hb)
    have h₂ := FiniteRegularity.chartDerivative_comp ⊤ le_top e f d r Subtype.val a hae
      (hr a).1 ((hr a).2 e he f hf hae haf) ((P.embedded.1 (r a)).2 f hf d hd haf hbd)
    rw [show Subtype.val ∘ r = g ∘ Subtype.val from funext heq] at h₂
    exact h₁.symm.trans h₂
  let W := (WithLp.linearEquiv 2 ℝ (Euclidean n)).symm.toLinearMap
  have h (x : Euclidean A.dim) : D c d g a.val (W (I x)) = J (R x) :=
    congrArg (fun L : Euclidean A.dim →L[ℝ] Euclidean m => L x) comm
  constructor
  · ext y
    constructor
    · rintro ⟨_, ⟨x,hx,rfl⟩,rfl⟩
      refine ⟨⟨_,⟨x,rfl⟩,rfl⟩, ?_⟩
      change D c d g a.val (W (I x)) = 0
      rw [h, show R x = 0 from hx, map_zero]
    · rintro ⟨⟨_,⟨x,rfl⟩,rfl⟩,hx⟩
      refine ⟨_,⟨x,?_,rfl⟩,rfl⟩
      change R x = 0
      apply hj
      rw [map_zero, ← h]
      exact hx
  · have heq' : (tangentPlane c A a).map (D c d g a.val).toLinearMap =
        LinearMap.range J.toLinearMap := by
      ext y
      constructor
      · rintro ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,rfl⟩
        exact ⟨R x,(h x).symm⟩
      · rintro ⟨z,rfl⟩
        obtain ⟨x,rfl⟩ := hr' z
        exact ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,h x⟩
    rw [heq', LinearMap.finrank_range_of_inj (f := J.toLinearMap) hj]
    simp [ModelData.Euclidean]

theorem kernelLimit : kernelLimitType.{u,v} := by
  intro n m k l M N _ _ S T A B P g r s hg er es hr hs sr ss a c d hc hd ha hb hA b τ K ht hk
  obtain ⟨h₀, hdim⟩ := atPoint A P g r hg er hr sr hc hd a ha hb
  have hle := hA b τ ht
  let L := fun x => (D c d g x).toLinearMap
  have hu : ∀ᶠ i in atTop,
      fiberPlane c B P s (b i) = tangentPlane c B (b i) ⊓ LinearMap.ker (L (b i).val) ∧
      finrank ℝ ((tangentPlane c B (b i)).map (L (b i).val)) = P.dim := by
    filter_upwards [ht.1 (c.open_source.mem_nhds ha),
      ht.1 ((hg a.val).1.preimage_mem_nhds (d.open_source.mem_nhds hb))] with i hi hj
    exact atPoint B P g s hg es hs ss hc hd _ hi hj
  have hD : ContinuousAt (D c d g) a.val :=
    (continuousD g hg hc hd ha hb).clm_comp continuousAt_const
  have hsub : K ≤ τ ⊓ LinearMap.ker (L a.val) := by
    intro x hx
    have hv := projectLimit hk hx
    have hm (i : ℕ) := (fiberPlane c B P s (b i)).starProjection_apply_mem x
    constructor
    · apply memOfLimit ht.2 hv
      filter_upwards [hu] with i hi
      exact (show _ ∈ tangentPlane c B (b i) ⊓ LinearMap.ker (L (b i).val) from
        hi.1 ▸ hm i).1
    · change D c d g a.val x = 0
      apply tendsto_nhds_unique (evalLimit (hD.tendsto.comp ht.1) hv)
      apply tendsto_const_nhds.congr'
      filter_upwards [hu] with i hi
      have hmem := hi.1.le (hm i)
      exact (LinearMap.mem_ker.mp hmem.2).symm
  have hrank : P.dim + finrank ℝ K = finrank ℝ τ := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_add]
    apply tendsto_nhds_unique (tendsto_const_nhds.add (rankLimit hk))
    apply (rankLimit ht.2).congr'
    filter_upwards [hu] with i hi
    have h := rankFormula (tangentPlane c B (b i)) (L (b i).val)
    rw [hi.2, ← hi.1] at h
    exact_mod_cast h.symm
  have hdim' : P.dim ≤ finrank ℝ (τ.map (L a.val)) :=
    hdim.ge.trans (Submodule.finrank_mono (Submodule.map_mono hle))
  have he : K = τ ⊓ LinearMap.ker (L a.val) := by
    apply Submodule.eq_of_le_of_finrank_le hsub
    have h := rankFormula τ (L a.val)
    omega
  refine ⟨he, ?_⟩
  rw [he,h₀]
  exact inf_le_inf hle le_rfl

private def changeD (c d : ModelChart n k M) (x : M) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp (D c d id x)

private theorem inverseD {c d : ModelChart n k M}
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ S.smoothStructure.val)
    {x : M} (hx : x ∈ c.source) (hy : x ∈ d.source) :
    Function.LeftInverse (changeD d c x) (changeD c d x) := by
  have h := FiniteRegularity.derivative_cocycle ⊤ le_top _ S.smoothStructure.property.1
    c d c hc hd hc x hx hy hx
  rw [FiniteRegularity.chartDerivative_id c x hx] at h
  intro v
  exact congrArg (fun L : Euclidean n →L[ℝ] Euclidean n =>
    (EuclideanSpace.equiv (Fin n) ℝ).symm (L ((EuclideanSpace.equiv (Fin n) ℝ) v))) h.symm

private theorem changeFiber (A : Stratum S) (P : Stratum T) (r : A.carrier → P.carrier)
    {c d : ModelChart n k M} (hc : c ∈ S.smoothStructure.val) (hd : d ∈ S.smoothStructure.val)
    (a : A.carrier) (hx : a.val ∈ c.source) (hy : a.val ∈ d.source) :
    (fiberPlane c A P r a).map (changeD c d a.val).toLinearMap = fiberPlane d A P r a := by
  let e := Classical.choose (A.smooth.smoothStructure.property.1.1 a)
  obtain ⟨he,hae⟩ : e ∈ A.smooth.smoothStructure.val ∧ a ∈ e.source :=
    Classical.choose_spec (A.smooth.smoothStructure.property.1.1 a)
  have hid := manifoldContDiff_id ⊤ _ S.smoothStructure.property.1
  have h := FiniteRegularity.chartDerivative_comp ⊤ le_top e c d Subtype.val id a hae
    (A.embedded.1 a).1 ((A.embedded.1 a).2 e he c hc hae hx) ((hid a.val).2 c hc d hd hx hy)
  have h' : chartDerivative e d Subtype.val a =
      (chartDerivative c d id a.val).comp (chartDerivative e c Subtype.val a) := h
  unfold fiberPlane
  dsimp only
  rw [show Classical.choose (A.smooth.smoothStructure.property.1.1 a) = e from rfl, h']
  ext y
  constructor
  · rintro ⟨_,⟨_,⟨x,hx',rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx',rfl⟩,rfl⟩
  · rintro ⟨_,⟨x,hx',rfl⟩,rfl⟩
    exact ⟨_,⟨_,⟨x,hx',rfl⟩,rfl⟩,rfl⟩

private theorem transport (A B : Stratum S) (P Q : Stratum T)
    (r : A.carrier → P.carrier) (s : B.carrier → Q.carrier)
    (a : A.carrier) {c d : ModelChart n k M}
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ S.smoothStructure.val)
    (hx : a.val ∈ c.source) (hy : a.val ∈ d.source)
    (h : ConditionAf d A B P Q r s a) : ConditionAf c A B P Q r s a := by
  intro b K hb hk
  have hid : IsSmooth S S id := manifoldContDiff_id ⊤ _ S.smoothStructure.property.1
  have hD : ContinuousAt (changeD c d) a.val :=
    continuousAt_const.clm_comp ((continuousD id hid hc hd hx hy).clm_comp continuousAt_const)
  have hbij : Function.Bijective (changeD c d a.val) :=
    ⟨(inverseD hc hd hx hy).injective, (inverseD hd hc hy hx).surjective⟩
  have hlim : PlaneLimit (fun i => fiberPlane d B Q s (b i))
      (K.map (changeD c d a.val).toLinearMap) := by
    apply (mapLimit hk (hD.tendsto.comp hb) hbij).congr'
    filter_upwards [hb (c.open_source.mem_nhds hx), hb (d.open_source.mem_nhds hy)]
      with i hi hj
    exact congrArg (fun U : Plane n => U.starProjection) (changeFiber B Q s hc hd (b i) hi hj)
  have hle := h b _ hb hlim
  rw [← changeFiber A P r hc hd a hx hy] at hle
  intro x hmem
  obtain ⟨y,hy',he⟩ := hle (Submodule.mem_map_of_mem hmem)
  exact hbij.1 he ▸ hy'

theorem fiberChart : fiberChartType.{u,v} := by
  intro n m k l M N _ _ S T A B P Q r s a c d hc hd hx hy
  exact ⟨transport A B P Q r s a hd hc hy hx, transport A B P Q r s a hc hd hx hy⟩

end
end JointTopology.Whitney
