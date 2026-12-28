import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DImmOpen
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMapTopology
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.MapClasses
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology
import Mathlib.Analysis.Calculus.MeanValue

namespace JointTopology.DImmOpen
open SmoothManifolds  SmoothManifolds.MapClassData
  Filter Topology Set Metric
noncomputable section
universe u v
variable {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N] [CompactSpace M]
  {S : Manifold m a M} {T : Manifold n b N}
  {c : ModelChart m a M} {d : ModelChart n b N} {p : M}
local instance maps (S : Manifold m a M) (T : Manifold n b N) :
    TopologicalSpace (SmoothMaps S T) := mapTopology S T 1

private abbrev D := @FiniteRegularityData.chartDerivative

omit [CompactSpace M] in
private lemma deriv_eq {f : M → N} {F : Euclidean m → Euclidean n}
    (hp : p ∈ c.source) (h : ChartExtension c d f p F) :
    D c d f p = fderiv ℝ F (c p).val := by
  obtain ⟨U,ho,hu,hF,he⟩ := h
  exact FiniteRegularity.coordinateDerivative_eq c (fun x => (d (f x)).val) p hp _
    ⟨F, ((hF.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt, he⟩

/-- A compact chart test controls values and full derivatives uniformly near p. -/
private lemma control (f : SmoothMaps S T) (hc : c ∈ S.smoothStructure.val)
    (hd : d ∈ T.smoothStructure.val) (hp : p ∈ c.source) (hq : f.val p ∈ d.source)
    {ε : ℝ} (he : 0 < ε) :
    ∃ K ∈ 𝓝 p, K ⊆ c.source ∧ ∀ᶠ g in 𝓝 f, ∀ x ∈ K,
      g.val x ∈ d.source ∧ ‖(d (g.val x)).val - (d (f.val p)).val‖ < ε ∧
      ‖D c d g.val x - D c d f.val p‖ < ε := by
  have := S.topologicalManifold.hausdorff
  obtain ⟨F,hF⟩ := (DMapTopology.chartDerivative_eq S T f c d p hc hd hp hq).1
  rw [deriv_eq hp hF]
  obtain ⟨U,ho,hu,hF,hg⟩ := hF
  have hcf := hF.contDiffAt (ho.mem_nhds hu)
  have ht := (continuous_subtype_val.continuousAt.comp (c.continuousAt hp)).tendsto
  have h1 := (hcf.continuousAt.tendsto.comp ht)
  have h2 := ((hcf.fderiv_right (m := 0) (by simp)).continuousAt.tendsto.comp ht)
  have hh := half_pos he
  have hev : ∀ᶠ x in 𝓝 p, x ∈ c.source ∧ f.val x ∈ d.source ∧
      ChartExtension c d f.val x F ∧ ‖F (c x).val - F (c p).val‖ < ε/2 ∧
      ‖fderiv ℝ F (c x).val - fderiv ℝ F (c p).val‖ < ε/2 := by
    filter_upwards [c.open_source.mem_nhds hp, (f.property p).1 (d.open_source.mem_nhds hq),
      ht (ho.mem_nhds hu), eventually_eventually_nhds.mpr hg,
      h1 (ball_mem_nhds _ hh), h2 (ball_mem_nhds _ hh)] with x hx hy hz hw hv hb
    exact ⟨hx,hy,⟨U,ho,hz,hF,hw⟩,by simpa [mem_ball,dist_eq_norm] using hv,
      by simpa [mem_ball,dist_eq_norm] using hb⟩
  obtain ⟨K,⟨hk,hkc⟩,hs⟩ := (compact_basis_nhds p).mem_iff.mp hev
  have hsub : K ⊆ c.source := fun x hx => (hs hx).1
  have hm : MapsTo f.val K d.source := fun x hx => (hs hx).2.1
  refine ⟨K,hk,hsub,?_⟩
  have hb : IsOpen (chartBall S T c d K f 1 (ε/2)) :=
    TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨c,hc,d,hd,K,hkc,hsub,f,hm,1,by simp,ε/2,hh,rfl⟩
  filter_upwards [hb.mem_nhds (show f ∈ chartBall S T c d K f 1 (ε/2) from
    ⟨hm,fun x hx j hj => by simpa using hh⟩)] with g h
  intro x hx
  obtain ⟨hx',hy,hfx,hv,hl⟩ := hs hx
  have hgy := h.1 hx
  obtain ⟨G,hG⟩ := (DMapTopology.chartDerivative_eq S T g c d x hc hd hx' hgy).1
  have hb' := h.2 x hx
  simp_rw [(DMapTopology.chartDerivative_eq S T g c d x hc hd hx' hgy).2 G hG,
    (DMapTopology.chartDerivative_eq S T f c d x hc hd hx' hy).2 F hfx] at hb'
  have h0 := hb' 0 (by decide)
  have hder := hb' (0+1) le_rfl
  simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,← map_sub,
    LinearIsometryEquiv.norm_map] at h0
  rw [iteratedFDeriv_succ_eq_comp_right,
    iteratedFDeriv_succ_eq_comp_right] at hder
  simp only [Function.comp_apply] at hder
  rw [← dist_eq_norm, (continuousMultilinearCurryRightEquiv' ℝ 0 (ModelData.Euclidean m) (ModelData.Euclidean n)).symm.isometry.dist_eq, dist_eq_norm] at hder
  simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,← map_sub, LinearIsometryEquiv.norm_map] at hder
  refine ⟨hgy,?_,?_⟩
  · rw [← show G (c x).val = (d (g.val x)).val from
        (by obtain ⟨_,_,_,_,e⟩ := hG; exact e.eq_of_nhds),
        ← show F (c p).val = (d (f.val p)).val from hg.eq_of_nhds]
    exact lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (F (c x).val) _)
      (by simpa using add_lt_add h0 hv)
  · rw [deriv_eq hx' hG]
    exact lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ F (c x).val) _)
      (by simpa using add_lt_add hder hl)

private lemma evaluation (f : SmoothMaps S T) (p : M) :
    Tendsto (fun z : SmoothMaps S T × M => z.1.val z.2) (𝓝 (f,p)) (𝓝 (f.val p)) := by
  obtain ⟨c,hc,hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨d,hd,hq⟩ := T.smoothStructure.property.1.1 (f.val p)
  have H : Tendsto (fun z : SmoothMaps S T × M => d (z.1.val z.2))
      (𝓝 (f,p)) (𝓝 (d (f.val p))) := by
    rw [tendsto_subtype_rng, Metric.tendsto_nhds]
    intro ε he
    obtain ⟨K,hk,_,h⟩ := control f hc hd hp hq he
    rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod h hk] with z hz
    rw [dist_eq_norm]
    exact (hz.1 z.2 hz.2).2.1
  have H' := (d.symm.continuousAt (d.map_source hq)).tendsto.comp H
  rw [d.left_inv hq] at H'
  apply H'.congr'
  obtain ⟨K,hk,_,h⟩ := control f hc hd hp hq zero_lt_one
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod h hk] with z hz
  exact d.left_inv (hz.1 z.2 hz.2).1

/-- The finite-dimensional lower bound replaces projection onto the tangent image. -/
private lemma lower {A : Euclidean m →L[ℝ] Euclidean n} (ha : Function.Injective A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z, ‖A z‖ ≤ ε * ‖z‖ → z = 0 := by
  obtain ⟨k,hk,h⟩ := A.toLinearMap.injective_iff_antilipschitz.mp ha
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨(k : ℝ)⁻¹ / 2, by positivity, fun z hz => ?_⟩
  by_contra hn
  have hh : ‖z‖ ≤ (k : ℝ) * ‖A z‖ := by simpa using h.le_mul_dist z 0
  exact (not_lt_of_ge ((inv_mul_le_iff₀ hk').mpr hh))
    (hz.trans_lt (mul_lt_mul_of_pos_right (half_lt_self (inv_pos.mpr hk')) (norm_pos_iff.mpr hn)))


/-- Integrate the derivative estimate on a ball intersected with the model.
The auxiliary R only supplies total functions for differentiation within that set. -/
private lemma patch (f : SmoothMaps S T) (hi : IsImmersionAt S T f.val p) :
    ∃ U ∈ 𝓝 p, ∀ᶠ g in 𝓝 f, (∀ x ∈ U, IsImmersionAt S T g.val x) ∧ InjOn g.val U := by
  classical
  obtain ⟨c,hc,hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨d,hd,hq⟩ := T.smoothStructure.property.1.1 (f.val p)
  let A := D c d f.val p
  have hinj : Function.Injective A := (MapClasses.chart_invariants S T f.val
    (manifoldContDiff_of_le ⊤ 1 _ _ _ le_top f.property) p c d hc hd hp hq).2.1.mp hi
  obtain ⟨ε,he,hl⟩ := lower hinj
  obtain ⟨K,hk,hsub,hg⟩ := control f hc hd hp hq he
  let R : Euclidean m → ModelSpace m a := fun z => if h : z ∈ modelSet m a then ⟨z,h⟩ else c p
  have hr (z : ModelSpace m a) : R z.val = z := dite_eq_left z.property
  have ht (z : ModelSpace m a) : Tendsto R (𝓝[modelSet m a] z.val) (𝓝 z) := by
    rw [tendsto_subtype_rng]
    apply (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (congrArg Subtype.val (hr ⟨w,hw⟩)).symm
  let P := c.symm ∘ R
  have ht' (z : Euclidean m) (hz : z ∈ modelSet m a) (hz' : R z ∈ c.target) :
      Tendsto P (𝓝[modelSet m a] z) (𝓝 (P z)) := by
    have h := ht ⟨z,hz⟩
    have hR : R z = ⟨z,hz⟩ := hr ⟨z,hz⟩
    change Tendsto R (𝓝[modelSet m a] z) (𝓝 (⟨z,hz⟩ : ModelSpace m a)) at h
    rw [← hR] at h
    exact (c.symm.continuousAt hz').tendsto.comp h
  have hpc : P (c p).val = p := by simp [P,hr,c.left_inv hp]
  have hpre : ∀ᶠ z in 𝓝[modelSet m a] (c p).val, R z ∈ c.target ∧ P z ∈ K := by
    have h := ht' _ (c p).property (by rw [hr]; exact c.map_source hp)
    rw [hpc] at h
    exact ((ht (c p)).eventually (c.open_target.mem_nhds (c.map_source hp))).and (h.eventually hk)
  obtain ⟨r,hpos,hs⟩ := Metric.mem_nhdsWithin_iff.mp hpre
  let B := ball (c p).val r ∩ modelSet m a
  let U := K ∩ (fun x => (c x).val) ⁻¹' ball (c p).val r
  have hu : U ∈ 𝓝 p := inter_mem hk
    ((continuous_subtype_val.continuousAt.comp (c.continuousAt hp)) (ball_mem_nhds _ hpos))
  refine ⟨U,hu,?_⟩
  filter_upwards [hg] with g h
  constructor
  · intro x hx
    apply (MapClasses.chart_invariants S T g.val
      (manifoldContDiff_of_le ⊤ 1 _ _ _ le_top g.property) x c d hc hd
        (hsub hx.1) (h x hx.1).1).2.1.mpr
    intro v w hv
    apply sub_eq_zero.mp
    apply hl
    have hB := (D c d g.val x - A).le_of_opNorm_le (h x hx.1).2.2.le (v-w)
    simpa [map_sub,hv,norm_sub_rev (A w) (A v)] using hB
  · let F := fun z => (d (g.val (P z))).val
    let L := fun z => D c d g.val (P z)
    have hdiff : ∀ z ∈ B, HasFDerivWithinAt F (L z) B z := by
      intro z hz
      obtain ⟨hz',hzK⟩ := hs hz
      obtain ⟨G,hG⟩ := (DMapTopology.chartDerivative_eq S T g c d (P z)
        hc hd (hsub hzK) (h _ hzK).1).1
      have heq (w) (hw : w ∈ B) : (c (P w)).val = w := by
        change (c (c.symm (R w))).val = w
        rw [c.right_inv (hs hw).1]
        exact congrArg Subtype.val (hr ⟨w,hw.2⟩)
      unfold L
      rw [deriv_eq (hsub hzK) hG,heq z hz]
      obtain ⟨V,ho,hv,hG,heg⟩ := hG
      rw [heq z hz] at hv
      have hegg : F =ᶠ[𝓝[B] z] G := by
        filter_upwards [self_mem_nhdsWithin,
          ((ht' z hz.2 hz').mono_left (nhdsWithin_mono _ inter_subset_right)).eventually heg]
          with w hw hw'
        change G (c (P w)).val = F w at hw'
        rwa [heq w hw,eq_comm] at hw'
      exact ((hG.contDiffAt (ho.mem_nhds hv)).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hegg (hegg.eq_of_nhdsWithin hz)
    have hb : ∀ z ∈ B, ‖L z - A‖ ≤ ε := fun z hz => (h _ (hs hz).2).2.2.le
    intro x hx y hy hxy
    have H := ((convex_ball (c p).val r).inter (convex_modelSet m a)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      hdiff hb (show (c y).val ∈ B from ⟨hy.2,(c y).property⟩)
        (show (c x).val ∈ B from ⟨hx.2,(c x).property⟩)
    have H' : F (c x).val = F (c y).val := by
      simp only [F,P,Function.comp_apply,hr,c.left_inv (hsub hx.1),c.left_inv (hsub hy.1),hxy]
    rw [H',sub_self,zero_sub,norm_neg] at H
    exact c.injOn (hsub hx.1) (hsub hy.1) (Subtype.ext (sub_eq_zero.mp (hl _ H)))


/-- Compactness first gives a common open neighborhood of the diagonal.
For embeddings, joint continuity of evaluation separates the remaining pairs. -/
theorem stability : ImmOpenContracts.stability.{u,v} := by
  intro m n a b M N tM tN comp S T f hf
  have := T.topologicalManifold.hausdorff
  let good : Set (SmoothMaps S T × M × M) :=
    {z | IsImmersionAt S T z.1.val z.2.1 ∧
      (z.1.val z.2.1 = z.1.val z.2.2 → z.2.1 = z.2.2)}
  have tube : good ∈ 𝓝 f ×ˢ 𝓝ˢ (diagonal M) := by
    apply isCompact_diagonal.mem_prod_nhdsSet_of_forall
    rintro ⟨x,y⟩ hxy
    change x = y at hxy
    subst y
    obtain ⟨U,hu,hg⟩ := patch f (hf.2 x)
    rw [nhds_prod_eq]
    exact mem_of_superset (prod_mem_prod hg (prod_mem_prod hu hu))
      (fun z hz => ⟨hz.1.1 _ hz.2.1,hz.1.2 hz.2.1 hz.2.2⟩)
  obtain ⟨W,hw,V,hv,hsub⟩ := mem_prod_iff.mp tube
  have hdiag := subset_interior_iff_mem_nhdsSet.mpr hv
  refine ⟨interior V,isOpen_interior,fun x => hdiag (mem_diagonal x),?_⟩
  have far : ∀ᶠ g in 𝓝 f, IsSmoothEmbedding S T f.val →
      ∀ z ∈ (interior V)ᶜ, g.val z.1 ≠ g.val z.2 := by
    by_cases he : IsSmoothEmbedding S T f.val
    · suffices H : ∀ᶠ g in 𝓝 f, ∀ z ∈ (interior V)ᶜ, g.val z.1 ≠ g.val z.2 from
        H.mono fun _ h _ => h
      apply isOpen_interior.isClosed_compl.isCompact.eventually_forall_of_forall_eventually
      intro z hz
      have hn : f.val z.1 ≠ f.val z.2 := fun h => hz (hdiag (he.2.1 h))
      have h₁ : Tendsto (fun w : SmoothMaps S T × M × M => w.1.val w.2.1)
          (𝓝 (f,z)) (𝓝 (f.val z.1)) :=
        (evaluation f z.1).comp ((continuous_fst.prodMk continuous_snd.fst).continuousAt (x := (f,z))).tendsto
      have h₂ : Tendsto (fun w : SmoothMaps S T × M × M => w.1.val w.2.2)
          (𝓝 (f,z)) (𝓝 (f.val z.2)) :=
        (evaluation f z.2).comp ((continuous_fst.prodMk continuous_snd.snd).continuousAt (x := (f,z))).tendsto
      exact (h₁.prodMk_nhds h₂).eventually
        (isClosed_diagonal.isOpen_compl.mem_nhds hn)
    · exact Eventually.of_forall fun _ h => (he h).elim
  filter_upwards [hw,far] with g hg hfar
  have hi : IsImmersion S T g.val := fun x =>
    (hsub (show (g,x,x) ∈ W ×ˢ V from ⟨hg,interior_subset (hdiag (mem_diagonal x))⟩)).1
  have hj : ∀ x y, (x,y) ∈ interior V → g.val x = g.val y → x = y :=
    fun x y h => (hsub (show (g,x,y) ∈ W ×ˢ V from ⟨hg,interior_subset h⟩)).2
  refine ⟨⟨g.property,hi⟩,hj,fun he => ?_⟩
  have hinj : Function.Injective g.val := by
    intro x y h
    by_cases hz : (x,y) ∈ interior V
    · exact hj x y hz h
    · exact (hfar he (x,y) hz h).elim
  have hcont : Continuous g.val := continuous_iff_continuousAt.mpr fun x => (g.property x).1
  exact ⟨g.property,hinj,hi,(hcont.isClosedEmbedding hinj).isEmbedding.toHomeomorph,fun x => rfl⟩

end
end JointTopology.DImmOpen

