import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STubeVector
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAffineLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DTransversality
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

namespace JointTopology.TubeVector
open SmoothManifolds TubeData
  FrameData PartitionData Set Filter
open scoped Topology
noncomputable section
universe u v w z t k l
variable {n m : ℕ} {a b : ModelKind} {A : Type u} {M : Type v}
  [TopologicalSpace A] [TopologicalSpace M] {S : Manifold n a A} {T : Manifold m b M}
  {i : A → M} {J : Type k}
open FiniteRegularity ConstantRankBundles
set_option maxHeartbeats 800000

private theorem jac {f : A → M} {p : A}
    (hf : ManifoldContDiffAt ⊤ S.smoothStructure.val T.smoothStructure.val f p)
    {e : ModelChart n a A} {d : ModelChart m b M}
    (he : AtChart S p e) (hd : AtChart T (f p) d) :
    VectorSmoothAt S.smoothStructure.val (fun x => chartDerivative e d f x) p := by
  obtain ⟨U,hU,hp,F,hF,hEq⟩ := hf.2 e he.1 d hd.1 he.2 hd.2
  obtain ⟨V,hs,hV,hv⟩ := mem_nhds_iff.mp hEq
  have hc : VectorSmoothAt S.smoothStructure.val (fun y => (e y).val) p :=
    ⟨continuous_subtype_val.continuousAt.comp (e.continuousAt he.2), fun c h h' =>
      chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 c h e he.1) h' he.2⟩
  apply (hc.postcompOn hU hp (hF.fderiv_of_isOpen hU (by simp))).congr
  filter_upwards [e.open_source.mem_nhds he.2, hV.mem_nhds hv,
    hc.1.preimage_mem_nhds (hU.mem_nhds hp)] with y hy hvy huy
  exact (coordinateDerivative_eq e _ y hy _
    ⟨F, ((hF.contDiffAt (hU.mem_nhds huy)).differentiableAt (by simp)).hasFDerivAt,
      mem_of_superset (hV.mem_nhds hvy) hs⟩).symm

/-- Correct the original coordinates by a right inverse of the central derivative.
The correction has zero derivative at the center, so the inverse function theorem applies. -/
private theorem straightening {r : ℕ} (F : Euclidean m → Euclidean r)
    {U : Set (Euclidean m)} (ho : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    {p : Euclidean m} (hp : p ∈ U) (hs : Function.Surjective (fderiv ℝ F p)) :
    ∃ (G : Euclidean m → Euclidean m) (V : Set (Euclidean m)),
      IsOpen V ∧ p ∈ V ∧ ContDiffOn ℝ (⊤ : ℕ∞) G V ∧ InjOn G V ∧
      (∀ y ∈ V, (fderiv ℝ G y).IsInvertible) ∧
      fderiv ℝ G p = ContinuousLinearMap.id ℝ _ ∧ ∀ y, fderiv ℝ F p (G y) = F y := by
  let T := fderiv ℝ F p
  obtain ⟨R,hR⟩ := exists_generalized_inverse T.toLinearMap
  let B := R.toContinuousLinearMap
  have hb (v) : T (B v) = v := by obtain ⟨u,rfl⟩ := hs v; exact hR u
  let G := fun y => y + B (F y - T y)
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) G U :=
    contDiffOn_id.add (B.contDiff.comp_contDiffOn (hF.sub T.contDiff.contDiffOn))
  have hd : fderiv ℝ G p = ContinuousLinearMap.id ℝ _ := by
    have h : HasFDerivAt F T p :=
      ((hF.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hh := ((hasFDerivAt_id p).add (B.hasFDerivAt.comp p (h.sub T.hasFDerivAt))).fderiv
    simp only [sub_self, ContinuousLinearMap.comp_zero, add_zero] at hh
    exact hh
  have hi : (fderiv ℝ G p).IsInvertible := hd ▸ ContinuousLinearMap.isInvertible_equiv
    (f := ContinuousLinearEquiv.refl ℝ _)
  have hstrict : HasStrictFDerivAt G
      (ContinuousLinearEquiv.refl ℝ (Euclidean m) : Op m) p := by
    rw [show (ContinuousLinearEquiv.refl ℝ (Euclidean m) : Op m) = fderiv ℝ G p from hd.symm]
    exact (hg.contDiffAt (ho.mem_nhds hp)).hasStrictFDerivAt (by simp)
  let E := hstrict.toOpenPartialHomeomorph G
  have hev := ((hg.fderiv_of_isOpen ho (m := (⊤ : ℕ∞)) (by simp)).continuousOn.continuousAt
    (ho.mem_nhds hp)).tendsto.eventually hi.eventually_nhds
  obtain ⟨V,hv,hov,hpv⟩ := mem_nhds_iff.mp hev
  refine ⟨G,U ∩ E.source ∩ V,(ho.inter E.open_source).inter hov,
    ⟨⟨hp,hstrict.mem_toOpenPartialHomeomorph_source⟩,hpv⟩,
    hg.mono (fun _ h => h.1.1),E.injOn.mono (fun _ h => h.1.2),fun _ h => hv h.2,hd,?_⟩
  intro y
  change T (y + B (F y - T y)) = _
  rw [map_add,hb,add_sub_cancel]

private theorem mulSmooth {r d h : ℕ} {q : A}
    {f : A → Euclidean r →L[ℝ] Euclidean d} {g : A → Euclidean h →L[ℝ] Euclidean r}
    (hf : VectorSmoothAt S.smoothStructure.val f q)
    (hg : VectorSmoothAt S.smoothStructure.val g q) :
    VectorSmoothAt S.smoothStructure.val (fun y => (f y).comp (g y)) q :=
  (hf.prod hg).postcomp (contDiff_fst.clm_comp contDiff_snd)

/-- P removes the tangent component by a smooth left inverse of I. Then Q
subtracts a tangent vector solving the horizontal equation. Both corrections
are tangent, and Q P vanishes on the image of I. -/
private theorem lifts {r : ℕ} (S : Manifold n a A)
    (I : A → Euclidean n →L[ℝ] Euclidean m) (D : A → Op m)
    (π : Euclidean m →L[ℝ] Euclidean r) {O : Set A} (ho : IsOpen O)
    {p : A} (hp : p ∈ O)
    (hi : ∀ q ∈ O, VectorSmoothAt S.smoothStructure.val I q)
    (hd : ∀ q ∈ O, VectorSmoothAt S.smoothStructure.val D q)
    (hinv : ∀ q ∈ O, (D q).IsInvertible)
    (hj : Function.Injective (I p))
    (hs : Function.Surjective (π.comp ((D p).comp (I p)))) :
    ∃ (V : Set A) (K : A → Op m), IsOpen V ∧ p ∈ V ∧ V ⊆ O ∧
    ∀ q ∈ V, VectorSmoothAt S.smoothStructure.val K q ∧
      (∀ v, π (K q v) = 0) ∧ (∀ u, K q (I q u) = 0) ∧
      ∀ v, (D q).inverse (K q v) - v ∈ LinearMap.range (I q).toLinearMap := by
  obtain ⟨B,hB⟩ := exists_generalized_inverse (I p).toLinearMap
  let L := B.toContinuousLinearMap
  let H := fun q => L.comp (I q)
  have he : H p = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext (fun v => hj (hB v))
  have hin : (H p).IsInvertible := he ▸ ContinuousLinearMap.isInvertible_equiv
    (f := ContinuousLinearEquiv.refl ℝ _)
  have hh (q) (hq : q ∈ O) : VectorSmoothAt S.smoothStructure.val H q :=
    (hi q hq).postcomp (contDiff_const.clm_comp contDiff_id)
  obtain ⟨U,hu,hou,hpu⟩ := mem_nhds_iff.mp
    ((hh p hp).1.tendsto.eventually hin.eventually_nhds)
  let T := fun q => π.comp (D q)
  have ht (q) (hq : q ∈ O) : VectorSmoothAt S.smoothStructure.val T q :=
    (hd q hq).postcomp (contDiff_const.clm_comp contDiff_id)
  obtain ⟨V,hv,hpv,hvo,R,hr,hr'⟩ := AffineLift.localInverse S O
    (fun q => (T q).comp (I q)) p ho hp (fun q h => mulSmooth (ht q h) (hi q h)) hs
  let P := fun q => ContinuousLinearMap.id ℝ _ - (I q).comp ((H q).inverse.comp L)
  let Q := fun q => ContinuousLinearMap.id ℝ _ - (I q).comp ((R q).comp (T q))
  refine ⟨V ∩ U,fun q => (D q).comp ((Q q).comp (P q)),hv.inter hou,
    ⟨hpv,hpu⟩,fun _ h => hvo h.1,?_⟩
  intro q hq
  have h := hvo hq.1
  have hH : (H q).IsInvertible := hu hq.2
  have hR : VectorSmoothAt S.smoothStructure.val R q := hr q hq.1
  refine ⟨mulSmooth (hd q h) (mulSmooth ?_ ?_),?_,?_,?_⟩
  · exact (mulSmooth (hi q h) (mulSmooth hR (ht q h))).postcomp (contDiff_const.sub contDiff_id)
  · exact (mulSmooth (hi q h) (((hh q h).inverse hH).postcomp
      (contDiff_id.clm_comp contDiff_const))).postcomp (contDiff_const.sub contDiff_id)
  · intro v
    change T q (P q v - I q (R q (T q (P q v)))) = 0
    rw [map_sub,show T q (I q (R q (T q (P q v)))) = T q (P q v) from hr' q hq.1 _,sub_self]
  · intro u
    have hy : P q (I q u) = 0 := by
      change I q u - I q ((H q).inverse (H q u)) = 0
      rw [hH.inverse_apply_eq.mpr rfl,sub_self]
    simp only [ContinuousLinearMap.comp_apply,hy,map_zero]
  · intro v
    change (D q).inverse (D q (Q q (P q v))) - v ∈ _
    rw [(hinv q h).inverse_apply_eq.mpr rfl]
    refine ⟨-((H q).inverse (L v)) - R q (T q (P q v)),?_⟩
    change I q _ = (v - I q ((H q).inverse (L v)) - I q (R q (T q (P q v)))) - v
    rw [map_sub,map_neg]
    abel

private theorem coord {x : M} {e : ModelChart m b M} (h : AtChart T x e) :
    VectorSmoothAt T.smoothStructure.val (fun y => (e y).val) x :=
  ⟨continuous_subtype_val.continuousAt.comp (e.continuousAt h.2), fun c hc hx =>
    chartContDiffAt_of_compatible (T.smoothStructure.property.1.2 c hc e h.1) hx h.2⟩

variable (P : TubeProblem.{u,v,w,z,t,k} S T i J)

private theorem patchExists (s : A) : Nonempty (Patch P s) := by
  classical
  obtain ⟨F,hsub,hH,hj⟩ := P.factorization s
  obtain ⟨hp,f,hf,hs⟩ := hsub
  obtain ⟨c,hc,hsc⟩ := S.smoothStructure.property.1.1 s
  obtain ⟨e,he,hse⟩ := T.smoothStructure.property.1.1 (i s)
  obtain ⟨r,hr,hsr⟩ := F.manifold.smoothStructure.property.1.1 (f s)
  obtain ⟨g,hg,hge⟩ := F.smooth ⟨i s,hp⟩
  have hgs : g (i s) = f s := (hge ⟨_,hp⟩).trans (hf s hp).symm
  have hgr : g (i s) ∈ r.source := hgs.symm ▸ hsr
  obtain ⟨U,ho,hu,B,hB,hbe⟩ := hg.2 e he r hr hse hgr
  let π := fderiv ℝ B (e (i s)).val
  let I := chartDerivative c e i
  have hi := P.embedded.1
  have hcI : Continuous i := continuous_iff_continuousAt.mpr (fun q => (hi q).1)
  have hchain : chartDerivative c r f s = π.comp (I s) := by
    obtain ⟨L,hL,hl⟩ := chartDerivative_exists ⊤ (by simp) c e i s
      ((hi s).2 c hc e he hsc hse)
    have hb : HasFDerivAt B π (L (c s).val) := by
      rw [hl.eq_of_nhds]
      exact ((hB.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
    apply coordinateDerivative_eq c _ s hsc
    refine ⟨B ∘ L,hb.comp _ hL,?_⟩
    filter_upwards [hl, (hi s).1.tendsto.eventually hbe,
      (hi s).1.preimage_mem_nhds (F.isOpen.mem_nhds hp)] with y hy hby hfy
    change B (L (c y).val) = _
    rw [hy,hby,hf y hfy,show g (i y) = _ from hge ⟨_,hfy⟩]
  have hsur : Function.Surjective (π.comp (I s)) := by
    rw [← hchain]
    obtain ⟨_,X,Y,L,hL,hsL⟩ := hs
    exact (MapClasses.differential_chart_invariants S F.manifold f s X Y c r hc hr
      hsc hsr L hL).2.2.mp hsL
  have hinj : Function.Injective (I s) := by
    obtain ⟨_,X,Y,L,hL,hsL⟩ := P.embedded.2.2.1 s
    exact (MapClasses.differential_chart_invariants S T i s X Y c e hc he hsc hse L hL).2.1.mp hsL
  have hπ : Function.Surjective π := fun y => by
    obtain ⟨v,hv⟩ := hsur y
    exact ⟨I s v,hv⟩
  obtain ⟨G,V,hv,hpv,hG,hin,hreg,hid,hproj⟩ := straightening B ho hB hu hπ
  let := P.finite
  have avoid : ∀ᶠ x in 𝓝 (i s), ∀ j, x ∈ P.C j → i s ∈ P.C j := by
    apply eventually_all.mpr
    intro j
    by_cases h : i s ∈ P.C j
    · exact Eventually.of_forall (fun _ _ => h)
    have h' : i s ∉ closure (P.C j) := by
      intro hcl
      have hh : i s ∈ closure (P.C j) ∩ range i := ⟨hcl,s,rfl⟩
      rw [P.trace] at hh
      exact h hh.1
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h'] with x hx hcx
    exact False.elim (hx (subset_closure hcx))
  have hloc : ∀ᶠ x in 𝓝 (i s), x ∈ F.domain ∧ x ∈ e.source ∧ (e x).val ∈ V ∧
      g x ∈ r.source ∧ B (e x).val = (r (g x)).val ∧ ∀ j, x ∈ P.C j → i s ∈ P.C j :=
    Eventually.and (F.isOpen.mem_nhds hp)
      (Eventually.and (e.open_source.mem_nhds hse) (Eventually.and
        ((coord (T := T) ⟨he,hse⟩).1.preimage_mem_nhds (hv.mem_nhds hpv))
        (Eventually.and (hg.1.preimage_mem_nhds (r.open_source.mem_nhds hgr)) (hbe.and avoid))))
  obtain ⟨W,hw,how,hsw⟩ := mem_nhds_iff.mp hloc
  let O := c.source ∩ i ⁻¹' W
  let D := fun q => fderiv ℝ G (e (i q)).val
  have hD : D s = ContinuousLinearMap.id ℝ _ := hid
  obtain ⟨N,K,hn,hsn,hno,hK⟩ := lifts S I D π
    (c.open_source.inter (how.preimage hcI)) (p := s) ⟨hsc,hsw⟩
    (fun q h => jac (S := S) (T := T) (hi q) ⟨hc,h.1⟩ ⟨he,(hw h.2).2.1⟩)
    (fun q h => ((coord (T := T) ⟨he,(hw h.2).2.1⟩).postcompOn hv
      (hw h.2).2.2.1 (hG.fderiv_of_isOpen hv (by simp))).comp (g := i)
        T.smoothStructure.property.1.1 (hi q))
    (fun _ h => hreg _ (hw h.2).2.2.1) hinj (by rw [hD]; exact hsur)
  obtain ⟨E,heq⟩ := P.embedded.2.2.2
  have hem : Topology.IsEmbedding i := by
    rw [show i = Subtype.val ∘ E from funext fun q => (heq q).symm]
    exact Topology.IsEmbedding.subtypeVal.comp E.isEmbedding
  obtain ⟨Z,hZ,hpre⟩ := hem.isInducing.isOpen_iff.mp hn
  have hmem (q) (h : i q ∈ W ∩ Z) : q ∈ N := hpre ▸ (show q ∈ i ⁻¹' Z from h.2)
  refine ⟨⟨F,⟨hp,f,hf,hs⟩,hH,W ∩ Z,how.inter hZ,⟨hsw,show s ∈ i ⁻¹' Z by rwa [hpre]⟩,
    fun _ h => (hw h.1).1,?_,e,fun _ h => ⟨he,(hw h.1).2.1⟩,r,?_,G,V,hv,
    fun _ h => (hw h.1).2.2.1,hG,hin,hreg,π,hπ,?_,c,
    fun q h => ⟨hc,(hno (hmem q h)).1⟩,K,fun q h => (hK q (hmem q h)).1,
    fun q h => (hK q (hmem q h)).2.1,fun q h => (hK q (hmem q h)).2.2.1,
    fun q h => (hK q (hmem q h)).2.2.2⟩⟩
  · rintro j ⟨x,hx,hcx⟩
    have ha := (hw hx.1).2.2.2.2.2 j hcx
    exact ⟨ha,hj j ha⟩
  · intro x
    refine ⟨hr,?_⟩
    rw [← hge]
    exact (hw x.property.1).2.2.2.1
  · intro x
    rw [← hge]
    exact (hproj _).trans (hw x.property.1).2.2.2.2.1

variable {P} {s q : A} {x : M} {e d e' d' : ModelChart m b M}

private theorem transD (he : AtChart T x e) (hd : AtChart T x d)
    (he' : AtChart T x e') (v : Euclidean m) :
    chartDerivative d e' id x (chartDerivative e d id x v) = chartDerivative e e' id x v :=
  DFunLike.congr_fun (derivative_cocycle ⊤ (by simp) _ T.smoothStructure.property.1
    e d e' he.1 hd.1 he'.1 x he.2 hd.2 he'.2).symm v

private theorem transI (hi : IsSmooth S T i) {c c' : ModelChart n a A}
    (hc : AtChart S q c) (hc' : AtChart S q c')
    (he : AtChart T (i q) e) (hd : AtChart T (i q) d) (u : Euclidean n) :
    chartDerivative e d id (i q) (chartDerivative c e i q u) =
      chartDerivative c' d i q (chartDerivative c c' id q u) := by
  have h₁ := chartDerivative_comp ⊤ (by simp) c e d i id q hc.2 (hi q).1
    ((hi q).2 c hc.1 e he.1 hc.2 he.2)
    (chartContDiffAt_of_compatible (T.smoothStructure.property.1.2 e he.1 d hd.1) he.2 hd.2)
  have h₂ := chartDerivative_comp ⊤ (by simp) c c' d id i q hc.2 continuousAt_id
    (chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 c hc.1 c' hc'.1) hc.2 hc'.2)
    ((hi q).2 c' hc'.1 d hd.1 hc'.2 hd.2)
  exact DFunLike.congr_fun (h₁.symm.trans h₂) u

/-- Differentiate the factor in straight coordinates and then change the evaluation chart. -/
private theorem termKills (D : Patch P s) (hq : i q ∈ D.W) (hx : x ∈ D.W)
    (hd : AtChart T x d) (v : Euclidean m) {H : LocalMap.{v,l} T}
    (hf : FactorsThrough H D.F) : Kills H x d (D.term e d q x v) := by
  obtain ⟨hsub,V,_,g,hg,heq⟩ := hf
  refine ⟨hsub (D.inside hx),?_⟩
  intro h hh hr k hk
  let y : D.F.domain := ⟨x,D.inside hx⟩
  obtain ⟨hy,hgy⟩ := heq y
  obtain ⟨a,ha,hae⟩ := hg ⟨_,hy⟩
  have hay : a (D.F.map y) = h x :=
    (hae ⟨_,hy⟩).trans (hgy.symm.trans (hr ⟨_,hsub y.property⟩).symm)
  have he := D.he x hx
  have hF := D.hr ⟨_,hx⟩
  obtain ⟨B,hB,hbe⟩ := chartDerivative_exists ⊤ (by simp) D.r k a (D.F.map y)
    (ha.2 D.r hF.1 k hk.1 hF.2 (by rw [hay]; exact hk.2))
  let L := chartDerivative D.r k a (D.F.map y)
  let A := fderiv ℝ D.G (D.e x).val
  have hA : HasFDerivAt D.G A (D.e x).val :=
    ((D.smooth.contDiffAt (D.openU.mem_nhds (D.memU x hx))).differentiableAt (by simp)).hasFDerivAt
  have hb : HasFDerivAt B L (D.π (D.G (D.e x).val)) := by
    rw [show D.π (D.G (D.e x).val) = (D.r (D.F.map y)).val from D.straight ⟨x,hx⟩]
    exact hB
  have hder : chartDerivative D.e k h x = L.comp (D.π.comp A) := by
    apply coordinateDerivative_eq D.e _ x he.2
    refine ⟨B ∘ D.π ∘ D.G,hb.comp (D.e x).val (D.π.hasFDerivAt.comp (D.e x).val hA),?_⟩
    obtain ⟨f,hf,hfe⟩ := D.F.smooth y
    have ht : Tendsto f (𝓝 x) (𝓝 (D.F.map y)) := by rw [← hfe]; exact hf.1
    filter_upwards [D.opened.mem_nhds hx,ht.eventually hbe] with z hz hbz
    let w : D.F.domain := ⟨z,D.inside hz⟩
    obtain ⟨hw,hwg⟩ := heq w
    change B (D.π (D.G (D.e z).val)) = (k (h z)).val
    rw [show D.π (D.G (D.e z).val) = (D.r (f z)).val from
      (D.straight ⟨_,hz⟩).trans (congrArg (fun u => (D.r u).val) (hfe w).symm), hbz]
    have he' : a (f z) = h z := by
      rw [show f z = _ from hfe w]
      exact (hae ⟨_,hw⟩).trans (hwg.symm.trans (hr ⟨_,hsub w.property⟩).symm)
    rw [he']
  have hcomp := chartDerivative_comp ⊤ (by simp) D.e d k id h x he.2 continuousAt_id
    (chartContDiffAt_of_compatible (T.smoothStructure.property.1.2 D.e he.1 d hd.1) he.2 hd.2)
    (hh.2 d hd.1 k hk.1 hd.2 hk.2)
  let u := D.K q (chartDerivative e D.e id (i q) v)
  change (chartDerivative d k h (id x)).comp (chartDerivative D.e d id x) (A.inverse u) = 0
  rw [← hcomp]
  change chartDerivative D.e k h x (A.inverse u) = 0
  have hi : A.IsInvertible := D.regular _ (D.memU _ hx)
  rw [hder,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    (hi.inverse_apply_eq.mp (rfl : A.inverse u = A.inverse u)).symm,
    show D.π u = 0 from D.vertical q hq _,map_zero]

private theorem smoothTerm (D : Patch P s) {α : A → ℝ}
    (hα : PartitionData.ScalarSmooth S.smoothStructure.val α)
    (hq : i q ∈ D.W) (hx : x ∈ D.W) (he : AtChart T (i q) e) (hd : AtChart T x d) :
    SmoothMatrix S T (fun b y => α b • D.term e d b y) q x := by
  have hi := manifoldContDiff_id ⊤ _ T.smoothStructure.property.1
  have h1 := jac (S := T) (T := T) (hi x) (D.he x hx) hd
  have h2 := jac (S := T) (T := T) (hi (i q)) he (D.he _ hq)
  have h3 := (coord (D.he x hx)).postcompOn D.openU (D.memU x hx)
    (D.smooth.fderiv_of_isOpen D.openU (m := (⊤ : ℕ∞)) (by simp))
  have h4 := h3.inverse (D.regular _ (D.memU x hx))
  have h5 := h2.comp (g := i) T.smoothStructure.property.1.1 (P.embedded.1 q)
  have h6 : VectorSmoothAt S.smoothStructure.val α q :=
    (scalarContDiffAt_iff _ _ _ _).mp (hα q)
  intro c r hc hr
  obtain ⟨U,hu,hqu,F,hF,hfe⟩ := (h6.prod (mulSmooth (D.smoothK q hq) h5)).2 c hc.1 hc.2
  obtain ⟨V,hv,hxv,G,hG,hge⟩ := (mulSmooth h1 h4).2 r hr.1 hr.2
  refine ⟨U ×ˢ V,hu.prod hv,⟨hqu,hxv⟩,
    fun z => (F z.1).1 • (G z.2).comp (F z.1).2,?_,?_⟩
  · have hf := hF.comp (contDiffOn_fst (s := U ×ˢ V)) (fun _ h => h.1)
    have hg := hG.comp (contDiffOn_snd (s := U ×ˢ V)) (fun _ h => h.2)
    exact hf.fst.smul (hg.clm_comp hf.snd)
  rw [nhds_prod_eq]
  filter_upwards [tendsto_fst.eventually hfe, tendsto_snd.eventually hge] with y hy hy'
  rw [hy,hy']
  rfl

private theorem smoothSum {ι : Type*} (Z : ι → A → M → Op m) (B : Finset ι)
    (hZ : ∀ j ∈ B, SmoothMatrix S T (Z j) q x) :
    SmoothMatrix S T (fun p y => ∑ j ∈ B, Z j p y) q x := by
  classical
  intro c r hc hr
  induction B using Finset.induction_on with
  | empty =>
    exact ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,by simp⟩
  | @insert j B hj ih =>
    obtain ⟨U,hu,hqu,F,hF,hfe⟩ := hZ j (Finset.mem_insert_self _ _) c r hc hr
    obtain ⟨V,hv,hxv,G,hG,hge⟩ := ih (fun l hl => hZ l (Finset.mem_insert_of_mem hl))
    refine ⟨U ∩ V,hu.inter hv,⟨hqu,hxv⟩,fun z => F z + G z,
      (hF.mono inter_subset_left).add (hG.mono inter_subset_right),?_⟩
    filter_upwards [hfe,hge] with y hy hy'
    rw [hy,hy',Finset.sum_insert hj]

private theorem termNormal (D : Patch P s) (hq : i q ∈ D.W)
    {c : ModelChart n a A} (hc : AtChart S q c) (he : AtChart T (i q) e)
    (v : Euclidean m) :
    D.term e e q (i q) v - v ∈ LinearMap.range (chartDerivative c e i q).toLinearMap := by
  obtain ⟨u,hu⟩ := D.lifts q hq (chartDerivative e D.e id (i q) v)
  refine ⟨chartDerivative D.c c id q u,?_⟩
  change chartDerivative c e i q _ = _
  rw [← transI P.embedded.1 (D.hc q hq) hc (D.he _ hq) he]
  change chartDerivative D.c D.e i q u = _ at hu
  rw [hu,map_sub,transD he (D.he _ hq) he,show chartDerivative e e id (i q) = ContinuousLinearMap.id ℝ _ from chartDerivative_id e _ he.2]
  rfl

private theorem termChange (D : Patch P s) (hq : i q ∈ D.W) (hx : x ∈ D.W)
    (he : AtChart T (i q) e) (hd : AtChart T x d)
    (he' : AtChart T (i q) e') (hd' : AtChart T x d') (v : Euclidean m) :
    D.term e' d' q x (chartDerivative e e' id (i q) v) =
      chartDerivative d d' id x (D.term e d q x v) := by
  simp only [Patch.term,ContinuousLinearMap.comp_apply,
    transD he he' (D.he _ hq),transD (D.he _ hx) hd hd']

private theorem termDescends (D : Patch P s) (hq : i q ∈ D.W)
    {c : ModelChart n a A} (hc : AtChart S q c) (he : AtChart T (i q) e)
    (u : Euclidean n) : D.term e d q x (chartDerivative c e i q u) = 0 := by
  simp only [Patch.term,ContinuousLinearMap.comp_apply,
    transI P.embedded.1 hc (D.hc q hq) he (D.he _ hq),D.descends q hq,map_zero]

variable (D : ∀ s, Patch P s) (ρ : A → A → ℝ)
private theorem trunc (B : Finset A) (hB : ∀ s, ρ s q ≠ 0 → s ∈ B) :
    field D ρ e d q x = ∑ s ∈ B, ρ s q • (D s).term e d q x := by
  apply finsum_eq_sum_of_support_subset
  intro s hs
  apply hB
  intro hz
  exact hs (by dsimp only; rw [hz,zero_smul])

private theorem evalSum (B : Finset A) (hB : ∀ s, ρ s q ≠ 0 → s ∈ B)
    (v : Euclidean m) :
    field D ρ e d q x v = ∑ s ∈ B, ρ s q • (D s).term e d q x v := by
  classical
  rw [trunc D ρ B hB]
  clear hB
  induction B using Finset.induction_on with
  | empty => simp
  | @insert s B h ih => rw [Finset.sum_insert h,Finset.sum_insert h,
      add_apply,smul_apply,ih]

/-- Closed local finiteness makes the sum near q equal to the finite sum indexed
by supports containing q. This works even at zeros of the individual weights. -/
private theorem smoothField (hρ : ∀ s, PartitionData.ScalarSmooth S.smoothStructure.val (ρ s))
    (hf : LocallyFinite (fun s => tsupport (ρ s)))
    (hsub : ∀ s, tsupport (ρ s) ⊆ i ⁻¹' (D s).W)
    (hx : ∀ s, q ∈ tsupport (ρ s) → x ∈ (D s).W)
    (he : AtChart T (i q) e) (hd : AtChart T x d) :
    SmoothMatrix S T (field D ρ e d) q x := by
  classical
  have fin := hf.point_finite q
  let Z := fun s p y => ρ s p • (D s).term e d p y
  have hz : ∀ s ∈ fin.toFinset, SmoothMatrix S T (Z s) q x := by
    intro s hs
    have h := fin.mem_toFinset.mp hs
    exact smoothTerm (D s) (hρ s) (hsub s h) (hx s h) he hd
  intro c r hc hr
  obtain ⟨U,hu,hqu,F,hF,hfe⟩ := smoothSum Z fin.toFinset hz c r hc hr
  refine ⟨U,hu,hqu,F,hF,?_⟩
  have ev := hf.eventually_subset (fun _ => isClosed_tsupport _) q
  rw [nhds_prod_eq] at hfe ⊢
  filter_upwards [hfe,tendsto_fst.eventually ev] with y hy hy'
  exact hy.trans (trunc D ρ fin.toFinset
    (fun s hs => fin.mem_toFinset.mpr (hy' (show y.1 ∈ tsupport (ρ s) from subset_closure hs)))).symm

private theorem killsSum (B : Finset A) (hB : ∀ s, ρ s q ≠ 0 → s ∈ B)
    (hsum : ∑ s ∈ B, ρ s q = 1)
    (hq : ∀ s ∈ B, i q ∈ (D s).W) (hx : ∀ s ∈ B, x ∈ (D s).W)
    (hd : AtChart T x d) {H : LocalMap.{v,l} T}
    (h : ∀ s ∈ B, ρ s q ≠ 0 → FactorsThrough H (D s).F)
    (v : Euclidean m) : Kills H x d (field D ρ e d q x v) := by
  have hn : ∃ s ∈ B, ρ s q ≠ 0 := by
    by_contra! hn
    exact zero_ne_one ((Finset.sum_eq_zero hn).symm.trans hsum)
  obtain ⟨s,hs,hne⟩ := hn
  refine ⟨(h s hs hne).choose ((D s).inside (hx s hs)),?_⟩
  intro g hg hg' r hr
  rw [evalSum D ρ B hB,map_sum]
  apply Finset.sum_eq_zero
  intro t ht
  rw [map_smul]
  by_cases hz : ρ t q = 0
  · rw [hz,zero_smul]
  rw [(termKills (e := e) (D t) (hq t ht) (hx t ht) hd v (h t ht hz)).2 g hg hg' r hr,smul_zero]

theorem vector : vectorType.{u,v,w,z,t,k} := by
  classical
  intro n m a b A M _ _ S T i J P
  let D := fun s => Classical.choice (patchExists P s)
  have hi : Continuous i := continuous_iff_continuousAt.mpr (fun q => (P.embedded.1 q).1)
  obtain ⟨ρ,hs,hb,hf,ht,hsub⟩ := Partition.smoothPartition S (fun s => i ⁻¹' (D s).W)
    (fun s => (D s).opened.preimage hi) (fun q => ⟨q,(D q).center⟩)
  let O := (⋃ s, tsupport (ρ s) ×ˢ (D s).Wᶜ)ᶜ
  have ho : IsOpen O := ((hf.prod_right (fun s => (D s).Wᶜ)).isClosed_iUnion
    (fun s => (isClosed_tsupport _).prod (D s).opened.isClosed_compl)).isOpen_compl
  have hx (q x) (h : (q,x) ∈ O) (s) (hs : q ∈ tsupport (ρ s)) : x ∈ (D s).W := by
    by_contra hh
    exact h (mem_iUnion.mpr ⟨s,hs,hh⟩)
  have hB (q : A) : ∀ s, ρ s q ≠ 0 → s ∈ (hf.point_finite q).toFinset :=
    fun _ h => (hf.point_finite q).mem_toFinset.mpr (subset_closure h)
  have hsum (q : A) : ∑ s ∈ (hf.point_finite q).toFinset, ρ s q = 1 :=
    (finsum_eq_sum_of_support_subset _ (fun s h => hB q s h)).symm.trans (ht q)
  have hq (q : A) (s) (h : s ∈ (hf.point_finite q).toFinset) : i q ∈ (D s).W :=
    hsub s ((hf.point_finite q).mem_toFinset.mp h)
  refine ⟨D,ρ,O,⟨hs,fun s q => (hb s q).1,hf,ht⟩,hsub,ho,?_,hx,?_,?_⟩
  · intro q h
    obtain ⟨s,hs',hn⟩ := mem_iUnion.mp h
    exact hn (hsub s hs')
  · intro q x h e d he hd
    let B := (hf.point_finite q).toFinset
    have hw (s) (h' : s ∈ B) := hx q x h s ((hf.point_finite q).mem_toFinset.mp h')
    refine ⟨smoothField D ρ hs hf hsub (hx q x h) he hd,map_zero _,?_,?_,?_,?_⟩
    · intro e' d' he' hd' v
      rw [evalSum D ρ B (hB q),evalSum D ρ B (hB q),map_sum]
      apply Finset.sum_congr rfl
      intro s h'
      rw [map_smul,termChange (D s) (hq q s h') (hw s h') he hd he' hd']
    · intro c hc u
      rw [evalSum D ρ B (hB q)]
      apply Finset.sum_eq_zero
      intro s h'
      rw [termDescends (D s) (hq q s h') hc he,smul_zero]
    · exact killsSum D ρ B (hB q) (hsum q) (hq q) hw hd (fun s _ _ => (D s).factors)
    · intro j hj
      exact killsSum D ρ B (hB q) (hsum q) (hq q) hw hd (fun s _ hn =>
        ((D s).active j (hj s (lt_of_le_of_ne (hb s q).1 hn.symm))).2)
  intro q c e hc he v
  let B := (hf.point_finite q).toFinset
  let K := LinearMap.range (chartDerivative c e i q).toLinearMap
  have hm : (∑ s ∈ B, ρ s q • ((D s).term e e q (i q) v - v)) ∈ K :=
    K.sum_mem (fun s h => K.smul_mem _ (termNormal (D s) (hq q s h) hc he v))
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,show ∑ s ∈ B, ρ s q = 1 from hsum q,
    one_smul] at hm
  rw [evalSum D ρ B (hB q)]
  exact hm

end
end JointTopology.TubeVector
