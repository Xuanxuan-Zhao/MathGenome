import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDifferentRank
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SPlanes
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STube
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.DomainDefiningFunctions
import Batteries.Tactic.OpenPrivate

namespace JointTopology.DifferentRank
open Whitney Control SmoothManifolds FiniteRegularityData Filter Topology
  Module
open FiniteRegularity (chartDerivative_comp chartDerivative_id coordinateDerivative_eq)
open private allCompact from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SPlanes
noncomputable section
universe u v w z b t
variable {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold n k M} {R : Manifold m l N}
  {A B : Stratum S} {P Q : Stratum R}

private theorem valid (A : Stratum S) (x : A.carrier) :
    chart A x ∈ A.smooth.smoothStructure.val ∧ x ∈ (chart A x).source :=
  Classical.choose_spec (A.smooth.smoothStructure.property.1.1 x)

private theorem onto {f : M → N} (h : MapClassData.IsSubmersion S R f) (x : M)
    {e : ModelChart n k M} (he : e ∈ S.smoothStructure.val) (hx : x ∈ e.source)
    {d : ModelChart m l N} (hd : d ∈ R.smoothStructure.val) (hy : f x ∈ d.source) :
    Function.Surjective (chartDerivative e d f x) := by
  obtain ⟨_, F, G, L, eq, sur⟩ := h x
  let := F.group
  let := F.module
  let := G.group
  let := G.module
  intro w
  obtain ⟨v, hv⟩ := sur ((G.coordinates d hd hy).symm w)
  refine ⟨F.coordinates e he hx v, ?_⟩
  rw [← eq e d he hd hx hy v, hv, LinearEquiv.apply_symm_apply]

private theorem onTube (U : StratumTube.{u,w,z} A) {x : M} (hx : x ∈ U.tube.domain) :
    retract U x = U.tube.pi ⟨x,hx⟩ := by simp [retract,hx]

private theorem smooth (U : StratumTube.{u,w,z} A) {x : M} (hx : x ∈ U.tube.domain) :
    ManifoldContDiffAt ⊤ S.smoothStructure.val A.smooth.smoothStructure.val (retract U) x := by
  obtain ⟨F,hF,he⟩ := U.tube.backward ⟨x,hx⟩
  apply manifoldContDiffAt_congr (manifoldContDiffAt_comp
    U.bundle.totalManifold.smoothStructure.property.1.1 hF (U.bundle.projection_smooth _))
  filter_upwards [U.tube.open_domain.mem_nhds hx] with y hy
  rw [Function.comp_apply, he ⟨y,hy⟩, onTube U hy]
  rfl

local notation "E" n:max => EuclideanSpace ℝ (Fin n)

private theorem bound {p : M} [FirstCountableTopology M] {Y : Type u}
    (i : Y → M) (W : Y → Plane n) (T : Plane n)
    (lim : ∀ (s : ℕ → Y) K, Tendsto (i ∘ s) atTop (𝓝 p) →
      PlaneLimit (W ∘ s) K → T ≤ K)
    (D : M → E n →L[ℝ] Euclidean m) (hd : ContinuousAt D p)
    {j : ℕ} (v : Fin j → E n) (hv : ∀ a, v a ∈ T)
    (hi : LinearIndependent ℝ (fun a => D p (v a))) :
    ∀ᶠ q in 𝓝 p, ∀ x, i x = q → j ≤ finrank ℝ ((W x).map (D q).toLinearMap) := by
  by_contra h
  obtain ⟨q,hq,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp h)
  simp only [not_forall] at hbad
  choose x hex hx using hbad
  have he : i ∘ x = q := funext fun a => hex a
  obtain ⟨L,hL,s,hs,ht⟩ := (allCompact n).tendsto_subseq
    (x := fun a => (W (x a)).starProjection) (fun _ => isStarProjection_starProjection)
  obtain ⟨K,_,rfl⟩ := isStarProjection_iff_eq_starProjection.mp hL
  have hp : PlaneLimit (W ∘ (x ∘ s)) K := ht
  have inc := lim (x ∘ s) K (by rw [← Function.comp_assoc, he]; exact hq.comp hs.tendsto_atTop) hp
  have hD : Tendsto (fun a => D (q (s a))) atTop (𝓝 (D p)) :=
    hd.tendsto.comp (hq.comp hs.tendsto_atTop)
  obtain ⟨a,ha⟩ := (projectedIndependent hp hD v (fun b => inc (hv b)) hi).exists
  apply hx (s a)
  have hh := finrank_span_eq_card ha
  rw [Fintype.card_fin] at hh
  rw [← hh]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨b,rfl⟩
  exact ⟨_, (W (x (s a))).starProjection_apply_mem (v b), rfl⟩

private theorem continuousD {f : M → N} {x : M} {e : ModelChart n k M}
    {d : ModelChart m l N} (hx : x ∈ e.source)
    (h : MapData.ChartContDiffAt ⊤ e d f x) :
    ContinuousAt (chartDerivative e d f) x := by
  obtain ⟨U,hU,hxU,F,hF,heq⟩ := h
  obtain ⟨V,sub,hV,hxV⟩ := mem_nhds_iff.mp heq
  have hc := continuous_subtype_val.continuousAt.comp (e.continuousAt hx)
  have hF' : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by simp)
  have hh : ContinuousAt (fun y => fderiv ℝ F (e y).val) x :=
    (hF'.continuousOn.continuousAt (hU.mem_nhds hxU)).tendsto.comp hc
  apply hh.congr
  filter_upwards [e.open_source.mem_nhds hx,hV.mem_nhds hxV,
    hc.preimage_mem_nhds (hU.mem_nhds hxU)] with y hy hyV hyU
  exact (coordinateDerivative_eq e _ y hy _
    ⟨F, ((hF.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)).hasFDerivAt,
      Filter.mem_of_superset (hV.mem_nhds hyV) sub⟩).symm

private theorem adjust {a b : ℕ} (L : Euclidean n →L[ℝ] Euclidean m)
    (H : Euclidean n →L[ℝ] Euclidean a) (J : Euclidean a →L[ℝ] Euclidean b)
    (K : Euclidean m →L[ℝ] Euclidean b)
    (sur : Function.Surjective L) (comm : ∀ u, K (L u) = J (H u))
    (dim : finrank ℝ (LinearMap.ker J.toLinearMap) ≤
      finrank ℝ ((LinearMap.ker L.toLinearMap).map H.toLinearMap)) :
    (LinearMap.ker L.toLinearMap).map H.toLinearMap = LinearMap.ker J.toLinearMap ∧
    ∀ w v, (∃ u, L u = w ∧ H u = v) ↔ K w = J v := by
  have eq : (LinearMap.ker L.toLinearMap).map H.toLinearMap = LinearMap.ker J.toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_le _ dim
    rintro _ ⟨u,hu,rfl⟩
    change L u = 0 at hu
    change J (H u) = 0
    rw [← comm, hu, map_zero]
  refine ⟨eq, fun w v => ⟨?_,?_⟩⟩
  · rintro ⟨u,rfl,rfl⟩
    exact comm u
  · intro h
    obtain ⟨u,rfl⟩ := sur w
    have hm : v - H u ∈ LinearMap.ker J.toLinearMap := by
      change J (v - H u) = 0
      rw [map_sub, ← comm, h, sub_self]
    rw [← eq] at hm
    obtain ⟨z,hz,he⟩ := hm
    change L z = 0 at hz
    change H z = _ at he
    exact ⟨z + u, by rw [map_add,hz,zero_add], by rw [map_add,he,sub_add_cancel]⟩

private theorem center (U : StratumTube.{u,w,z} A) (a : A.carrier) :
    a.val ∈ U.tube.domain ∧ retract U a.val = a := by
  have h := STube.containsCenter U.tube
  have ha := h.1 (Set.mem_range_self a)
  exact ⟨ha, (onTube U ha).trans (h.2 a ha).1⟩

private theorem chain (U : StratumTube.{u,w,z} A) (x : B.carrier)
    {c : ModelChart n k M} (hc : c ∈ S.smoothStructure.val) (hx : x.val ∈ c.source)
    {d : ModelChart A.dim A.kind A.carrier} (hd : d ∈ A.smooth.smoothStructure.val)
    (ha : retract U x.val ∈ d.source) (hu : x.val ∈ U.tube.domain) :
    chartDerivative (chart B x) d (retract U ∘ Subtype.val) x =
      (chartDerivative c d (retract U) x.val).comp
        (chartDerivative (chart B x) c Subtype.val x) :=
  chartDerivative_comp ⊤ le_top _ c _ Subtype.val (retract U) x (valid B x).2
    continuousAt_subtype_val
    ((B.embedded.1 x).2 _ (valid B x).1 c hc (valid B x).2 hx)
    ((smooth U hu).2 c hc d hd hx ha)

private theorem constDim (L J : Euclidean n →L[ℝ] Euclidean m)
    (hl : Function.Surjective L) (hj : Function.Surjective J) :
    finrank ℝ (LinearMap.ker L.toLinearMap) = finrank ℝ (LinearMap.ker J.toLinearMap) := by
  have h := L.toLinearMap.finrank_range_add_finrank_ker
  have g := J.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hl] at h
  rw [LinearMap.range_eq_top.mpr hj] at g
  exact Nat.add_left_cancel (h.trans g.symm)

set_option maxHeartbeats 1200000 in
private theorem lowerBound (r : A.carrier → P.carrier) (s : B.carrier → Q.carrier)
    (U : StratumTube.{u,w,z} A) (a : A.carrier)
    (af : ∀ c ∈ S.smoothStructure.val, a.val ∈ c.source → ConditionAf c A B P Q r s a) :
    ∀ᶠ p in 𝓝 a.val, ∀ x : B.carrier, x.val = p →
      finrank ℝ (LinearMap.ker (chartDerivative (chart A a) (chart P (r a)) r a).toLinearMap) ≤
      finrank ℝ ((LinearMap.ker (chartDerivative (chart B x) (chart Q (s x)) s x).toLinearMap).map
        (chartDerivative (chart B x) (chart A a) (retract U ∘ Subtype.val) x).toLinearMap) := by
  let := S.topologicalManifold.secondCountable
  obtain ⟨c,hc,hac⟩ := S.smoothStructure.property.1.1 a.val
  let d := chart A a
  have hd : d ∈ A.smooth.smoothStructure.val := (valid A a).1
  have had : a ∈ d.source := (valid A a).2
  obtain ⟨hu,ha⟩ := center U a
  have hda : retract U a.val ∈ d.source := ha.symm ▸ had
  have sm := smooth U hu
  let D : M → E n →L[ℝ] Euclidean A.dim := fun p =>
    (chartDerivative c d (retract U) p).comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  have hD : ContinuousAt D a.val := by
    have h := continuousD hac (sm.2 c hc d hd hac hda)
    unfold D
    fun_prop
  let J := chartDerivative d (chart P (r a)) r a
  let W := LinearMap.ker J.toLinearMap
  let b := finBasis ℝ W
  let L := chartDerivative d c Subtype.val a
  let v : Fin (finrank ℝ W) → E n := fun i => WithLp.toLp 2 (L (b i).val)
  have hv (i) : v i ∈ fiberPlane c A P r a :=
    ⟨_, ⟨_, (b i).property, rfl⟩, rfl⟩
  have hid := chain U a hc hac hd hda hu
  have he : (retract U ∘ Subtype.val : A.carrier → A.carrier) = id :=
    funext fun z => (center U z).2
  rw [he, chartDerivative_id _ _ had] at hid
  have hlin : LinearIndependent ℝ (fun i => D a.val (v i)) := by
    have eq : (fun i => D a.val (v i)) = W.subtype ∘ b := by
      funext i
      exact DFunLike.congr_fun hid.symm (b i).val
    rw [eq]
    exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  have hb := bound (p := a.val) (Subtype.val : B.carrier → M) (fiberPlane c B Q s)
    (fiberPlane c A P r a) (af c hc hac) D hD v hv hlin
  filter_upwards [hb, c.open_source.mem_nhds hac, U.tube.open_domain.mem_nhds hu,
    sm.1.preimage_mem_nhds (d.open_source.mem_nhds hda)] with p hp hpc hpu hpd
  rintro x rfl
  apply (hp x rfl).trans
  apply Submodule.finrank_mono
  rintro _ ⟨_, ⟨_, ⟨u,hu',rfl⟩,rfl⟩,rfl⟩
  refine ⟨u,hu',?_⟩
  rw [chain U x hc hpc hd hpd hpu]
  rfl

set_option maxHeartbeats 1200000 in
theorem near : statement.{u,v,w,z,b,t} := by
  intro n m k l M N _ _ S R A B P Q g r s hg hr hs sr ss subr subs af U V compat a
  obtain ⟨hu,ha⟩ := center U a
  have hv : g a.val ∈ V.tube.domain := by
    rw [← hr a]
    exact (center V (r a)).1
  let d := chart A a
  have hd : d ∈ A.smooth.smoothStructure.val := (valid A a).1
  have had : retract U a.val ∈ d.source := by rw [ha]; exact (valid A a).2
  let F : B.carrier → A.carrier := retract U ∘ Subtype.val
  let G : Q.carrier → P.carrier := retract V ∘ Subtype.val
  have eq (x : B.carrier) (h : x.val ∈ U.tube.domain) (q : g x.val ∈ V.tube.domain) :
      r (F x) = G (s x) := by
    apply Subtype.ext
    rw [hr]
    unfold F G
    simp only [Function.comp_apply, hs, onTube U h, onTube V q]
    exact compat x h q
  filter_upwards [U.tube.open_domain.mem_nhds hu,
    hg.continuousAt.preimage_mem_nhds (V.tube.open_domain.mem_nhds hv),
    (smooth U hu).1.preimage_mem_nhds (d.open_source.mem_nhds had),
    lowerBound r s U a (af a)] with p hp hq hpd hb
  rintro x rfl
  have hy : (s x).val ∈ V.tube.domain := by rw [hs]; exact hq
  have he := eq x hp hq
  have hx : F x ∈ d.source := hpd
  refine ⟨hp,hy,he,d,hd,hx,?_⟩
  apply adjust
  · exact onto subs x (valid B x).1 (valid B x).2 (valid Q (s x)).1 (valid Q (s x)).2
  · have germ : G ∘ s =ᶠ[𝓝 x] r ∘ F := by
      filter_upwards [continuousAt_subtype_val.preimage_mem_nhds (U.tube.open_domain.mem_nhds hp),
        (hg.comp (show Continuous (Subtype.val : B.carrier → M) from continuous_subtype_val)).continuousAt.preimage_mem_nhds
          (V.tube.open_domain.mem_nhds hq)] with y h1 h2
      exact (eq y h1 h2).symm
    have hF := manifoldContDiffAt_comp S.smoothStructure.property.1.1
      (B.embedded.1 x) (smooth U hp)
    have hG := manifoldContDiffAt_comp R.smoothStructure.property.1.1
      (Q.embedded.1 (s x)) (smooth V hy)
    let e := chart B x
    let f := chart Q (s x)
    let j := chart P (r (F x))
    obtain ⟨ae,xe⟩ := valid B x
    obtain ⟨aj,xj⟩ := valid P (r (F x))
    obtain ⟨af',yf⟩ := valid Q (s x)
    have yj : G (s x) ∈ j.source := by rw [← he]; exact xj
    have h1 := chartDerivative_comp ⊤ le_top e f j s G x xe (ss x).1
      ((ss x).2 e ae f af' xe yf) (hG.2 f af' j aj yf yj)
    have h2 := chartDerivative_comp ⊤ le_top e d j F r x xe hF.1
      (hF.2 e ae d hd xe hx) ((sr (F x)).2 d hd j aj hx xj)
    have heq := h1.symm.trans ((DomainDefiningFunctions.chartDerivative_congr e j germ).trans h2)
    exact fun u => DFunLike.congr_fun heq u
  · have s1 := onto subr (F x) hd hx (valid P (r (F x))).1 (valid P (r (F x))).2
    have s2 := onto subr a hd (valid A a).2 (valid P (r a)).1 (valid P (r a)).2
    exact (constDim _ _ s1 s2).le.trans (hb x rfl)

end
end JointTopology.DifferentRank
