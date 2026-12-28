import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BTubeTransition
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Tubular

namespace JointTopology.TubeTransition
open SmoothManifolds hiding Euclidean ModelChart SmoothVectorBundle ManifoldSmoothOn
open ModelData AtlasData MapData BundleData BundleOperationsData
  TangentData AbstractTubularData BundleMetricData TubularLocalGeometry
  TubeContracts Set Filter Topology
open scoped unitInterval
universe u
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] normalTopology
noncomputable section

private theorem square {X : Type u} [TopologicalSpace X] (Q : I × I → X)
    (hQ : Continuous Q) {x y z : X} (a : Path x z) (b : Path y z) (c : Path x y)
    (h0 : ∀ t, Q (t,0) = x) (ha : ∀ t, Q (1,t) = a t)
    (hb : ∀ t, Q (t,1) = b t) (hc : ∀ t, Q (0,t) = c t) :
    Path.Homotopic.Quotient.mk a = Path.Homotopic.Quotient.mk (c.trans b) := by
  let f : C(I,X) := ⟨c,c.continuous⟩
  let g : C(I,X) := ⟨a,a.continuous⟩
  let H : f.Homotopy g := ⟨⟨Q,hQ⟩,hc,ha⟩
  have h := Path.Homotopic.map_trans_evalAt H Path.id
  apply Quotient.sound
  apply (Path.Homotopic.refl_trans a).symm.trans
  obtain ⟨J⟩ := h
  refine ⟨(J.symm.pathCast c.source.symm a.target.symm).cast ?_ ?_⟩
  · ext t
    simp [Path.trans_apply,H,f,g,ContinuousMap.Homotopy.evalAt]
    split <;> first | rfl | exact h0 _
  · ext t
    simp [Path.trans_apply,H,f,g,ContinuousMap.Homotopy.evalAt]
    split <;> first | rfl | exact hb _

variable {m n : ℕ} {P M : Type u} [TopologicalSpace P] [TopologicalSpace M]
    {T : Manifold m .euclidean P} {S : Manifold n .euclidean M} {i : P → M}
    {N : NormalBundle T S i}

private theorem extCont {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} (hs : IsOpen s) {f : X → Y} (h : Continuous fun z : s => f z.val)
    (x : X) (hx : x ∈ s) : ContinuousAt f x :=
  (continuousOn_iff_continuous_domRestrict.mpr h).continuousAt (hs.mem_nhds hx)

private def deform (N : NormalBundle T S i) (D : NormalTotal N → NormalTotal N)
    (q : I × NormalTotal N) : NormalTotal N := by
  classical
  exact if q.1 = 0 then q.2 else normalScale N q.1.val⁻¹ (D (normalScale N q.1.val q.2))

private theorem scaleCont (N : NormalBundle T S i) :
    Continuous (fun z : ℝ × NormalTotal N => normalScale N z.1 z.2) :=
  BundleTubularGlobalization.bundle_scale_continuous (normalBundle N)

open Asymptotics
private theorem strictLimit {α : Type u} {l : Filter α} {r s : ℕ}
    {f : Euclidean r → Euclidean s} {L : Euclidean r →L[ℝ] Euclidean s}
    {x v : Euclidean r} (hf : HasStrictFDerivAt f L x)
    {a b w : α → Euclidean r} {t : α → ℝ} (ha : Tendsto a l (𝓝 x))
    (hb : Tendsto b l (𝓝 x)) (hw : Tendsto w l (𝓝 v))
    (he : ∀ᶠ q in l, a q - b q = t q • w q) :
    Tendsto (fun q => (t q)⁻¹ • (f (a q) - f (b q) - L (a q - b q))) l (𝓝 0) := by
  have h : (fun q => a q - b q) =O[l] t := by
    have h' := (isBigO_refl t l).smul (hw.isBigO_one ℝ)
    simp only [smul_eq_mul,mul_one] at h'
    exact h'.congr' (he.mono fun _ h => h.symm) (EventuallyEq.rfl)
  exact ((hf.isLittleO.comp_tendsto (ha.prodMk_nhds hb)).trans_isBigO h).tendsto_inv_smul_nhds_zero

private theorem extendSmooth {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set (ModelChart m .euclidean X)} {B : Set (ModelChart n .euclidean Y)}
    {U : Set X} {V : Set Y} {hu : IsOpen U} {hv : IsOpen V}
    (f : U → V) (F : X → Y) (eq : ∀ x : U, (f x).val = F x.val)
    (hs : MapData.ManifoldSmooth (MapData.openSubsetAtlas A U hu) (MapData.openSubsetAtlas B V hv) f) :
    ManifoldSmoothOn A B F U := by
  apply (manifoldContDiff_restrict_open _ A B F U hu).mpr
  intro x
  have e : (fun x : U => F x.val) = fun x => (f x).val := funext fun x => (eq x).symm
  rw [e]
  refine ⟨continuousAt_subtype_val.comp (hs x).1,?_⟩
  intro c hc d hd hx hy
  exact (hs x).2 c hc (d.subtypeRestr (s := ⟨V,hv⟩) ⟨f x⟩)
    ⟨⟨f x⟩,d,hd,rfl⟩ hx (by simpa only [OpenPartialHomeomorph.subtypeRestr_source,
      Set.mem_preimage] using hy)

private def vert (N : NormalBundle T S i) (p k : P) (hk : p ∈ (normalBundle N).baseSet k)
    (v : Euclidean (n-m)) : NormalTotal N :=
  ⟨p,((normalBundle N).fiberCoordinates k p hk).symm v⟩

private theorem vertLim (N : NormalBundle T S i) (p k : P)
    (hk : p ∈ (normalBundle N).baseSet k) :
    Tendsto (vert N p k hk) (𝓝 0) (𝓝 (normalZero N p)) := by
  have h : Continuous (vert N p k hk) :=
    ((normalBundle N).trivialization k).continuousOn_symm.comp_continuous
      (show Continuous (fun v : Euclidean (n-m) => (p,v)) from continuous_const.prodMk continuous_id)
      (fun _ => ⟨((normalBundle N).trivialization_baseSet k).symm ▸ hk,mem_univ _⟩)
  simpa only [vert,map_zero,normalZero] using h.tendsto 0

private theorem quotientDiff {X Y : Type u} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (d : X →ₗ[ℝ] Y) (x y : Y)
    (h : d.range.mkQ x = d.range.mkQ y) : x - y ∈ d.range := by
  rw [← d.range.ker_mkQ,LinearMap.mem_ker,map_sub,sub_eq_zero]
  exact h

private theorem changeTest (A : TubularNeighborhood N) (G : NormalTotal N → M)
    (hG : ∀ x : A.domain, (A.homeomorph x).val = G x.val)
    (p k : P) (hk : p ∈ (normalBundle N).baseSet k)
    (d e : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val)
    (he : e ∈ S.smoothStructure.val) (hp : i p ∈ d.source) (hq : i p ∈ e.source)
    (K : Euclidean (n-m) →L[ℝ] Euclidean n)
    (hK : HasFDerivAt (fun v => (d (G (vert N p k hk v))).val) K 0)
    (hn : ∀ v, (LinearMap.range (N.differential p)).mkQ
        ((N.ambientTangent.fiberCoordinates.equiv d hd (i p) hp).symm (K v)) =
        ((normalBundle N).fiberCoordinates k p hk).symm v) :
    ∃ L : Euclidean (n-m) →L[ℝ] Euclidean n,
      HasFDerivAt (fun v => (e (G (vert N p k hk v))).val) L 0 ∧
      ∀ v, (LinearMap.range (N.differential p)).mkQ
        ((N.ambientTangent.fiberCoordinates.equiv e he (i p) hq).symm (L v)) =
        ((normalBundle N).fiberCoordinates k p hk).symm v := by
  have hs : MapData.IsSmoothMap S S id :=
    manifoldContDiff_id (⊤ : ℕ∞) S.smoothStructure.val S.smoothStructure.property.1
  obtain ⟨J,hJ,ej⟩ := FiniteRegularity.chartDerivative_exists (⊤ : ℕ∞) (by simp)
    d e id (i p) ((hs _).2 d hd e he hp hq)
  refine ⟨(FiniteRegularityData.chartDerivative d e id (i p)).comp K,?_,?_⟩
  · have gz : G (normalZero N p) = i p := (hG _).symm.trans (A.zero_eq p)
    have gc := (extendSmooth _ G hG A.smooth _ (A.zero_mem p)).1.tendsto
    rw [gz] at gc
    have h := ej.comp_tendsto (gc.comp (vertLim N p k hk))
    have h' : (d (G (vert N p k hk 0))).val = (d (i p)).val := by
      simp only [vert,map_zero]; rw [show G ⟨p,0⟩ = i p from gz]
    rw [← h'] at hJ
    exact (hJ.comp 0 hK).congr_of_eventuallyEq h.symm
  · intro v
    let C := N.ambientTangent.fiberCoordinates
    have eq := FiniteRegularity.smooth_jacobian_coordinateDerivative S S id hs (i p)
      LinearMap.id (differential_id S _) d e hd he hp hq _ _
      (C.isCoordinates d hd _ hp) (C.isCoordinates e he _ hq)
      ((C.equiv d hd _ hp).symm (K v))
    rw [LinearEquiv.apply_symm_apply] at eq
    let E := C.equiv e he (i p) hq
    let w := (C.equiv d hd (i p) hp).symm (K v)
    have eq2 : E w = FiniteRegularityData.chartDerivative d e id (i p) (K v) := eq
    have eq3 := (congrArg E.symm eq2.symm).trans (E.symm_apply_apply w)
    rw [ContinuousLinearMap.comp_apply]
    erw [eq3]
    exact hn v

private theorem inverseDerivative (hi : IsSmoothEmbedding T S i)
    (B : TubularNeighborhood N) (F : NormalTotal N → M)
    (hF : ∀ x : B.domain, (B.homeomorph x).val = F x.val)
    (p k : P) (hk : p ∈ (normalBundle N).baseSet k)
    (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val) (hp : i p ∈ d.source)
    (K : Euclidean (n-m) →L[ℝ] Euclidean n)
    (hK : HasFDerivAt (fun v => (d (F (vert N p k hk v))).val) K 0)
    (hn : ∀ v, (LinearMap.range (N.differential p)).mkQ
        ((N.ambientTangent.fiberCoordinates.equiv d hd (i p) hp).symm (K v)) =
        ((normalBundle N).fiberCoordinates k p hk).symm v)
    (W : Euclidean n → Euclidean (n-m)) (L : Euclidean n →L[ℝ] Euclidean (n-m))
    (hW : HasFDerivAt W L (d (i p)).val)
    (hw : ∀ᶠ z in 𝓝 (normalZero N p),
      W (d (F z)).val = ((normalBundle N).trivialization k z).2) :
    ∀ x v, (LinearMap.range (N.differential p)).mkQ
      ((N.ambientTangent.fiberCoordinates.equiv d hd (i p) hp).symm x) =
        ((normalBundle N).fiberCoordinates k p hk).symm v → L x = v := by
  let E := normalBundle N
  let Q := E.fiberCoordinates k p hk
  let J := N.ambientTangent.fiberCoordinates.equiv d hd (i p) hp
  have f0 (q) : F (normalZero N q) = i q := (hF _).symm.trans (B.zero_eq q)
  have lk : L.comp K = ContinuousLinearMap.id ℝ _ := by
    have h0 : (d (F (vert N p k hk 0))).val = (d (i p)).val := by
      simp only [vert,map_zero]; rw [show F ⟨p,0⟩ = i p from f0 p]
    have hw' := hW
    rw [← h0] at hw'
    apply HasFDerivAt.unique _ (hasFDerivAt_id 0)
    apply (hw'.comp 0 hK).congr_of_eventuallyEq
    filter_upwards [(vertLim N p k hk).eventually hw] with v hv
    exact (hv.trans (Q.apply_symm_apply v)).symm
  obtain ⟨c,hc,hpc⟩ := T.smoothStructure.property.1.1 p
  obtain ⟨G,hG,eg⟩ := FiniteRegularity.chartDerivative_exists (⊤ : ℕ∞) (by simp)
    c d i p ((hi.1 p).2 c hc d hd hpc hp)
  have l0 : L.comp (FiniteRegularityData.chartDerivative c d i p) = 0 := by
    have e : G (c p).val = (d (i p)).val := eg.eq_of_nhds
    rw [← e] at hW
    apply FiniteRegularity.extension_independence c (fun _ => (0 : Euclidean (n-m))) p hpc
    · refine ⟨W ∘ G,hW.comp _ hG,?_⟩
      have op := (E.trivialization k).open_baseSet
      rw [E.trivialization_baseSet k] at op
      filter_upwards [eg,(E.zero_smooth p).1.tendsto.eventually hw,op.mem_nhds hk] with q eq ew hq
      change W (G (c q).val) = 0
      change W (d (F (normalZero N q))).val = _ at ew
      rw [f0] at ew
      rw [show G (c q).val = (d (i q)).val from eq,ew]
      exact map_zero (E.fiberCoordinates k q hq)
    · exact ⟨fun _ => 0,hasFDerivAt_const _ _,EventuallyEq.rfl⟩
  intro x v hv
  have hmem : J.symm x - J.symm (K v) ∈ (N.differential p).range := by
    have heq := hv.trans (hn v).symm
    have aux := @quotientDiff (TangentData.TangentSpace T p) (TangentData.TangentSpace S (i p))
      inferInstance inferInstance inferInstance inferInstance (N.differential p) (J.symm x) (J.symm (K v))
    exact aux heq
  obtain ⟨y,hy⟩ := hmem
  have he := FiniteRegularity.smooth_jacobian_coordinateDerivative T S i hi.1 p _
    (N.isDifferential p) c d hc hd hpc hp _ _ (N.sourceTangent.fiberCoordinates.isCoordinates c hc _ hpc)
    (N.ambientTangent.fiberCoordinates.isCoordinates d hd _ hp) y
  have hxy : x - K v = J (N.differential p y) := by
    rw [hy]
    exact ((map_sub J (J.symm x) (J.symm (K v))).trans
      (congrArg₂ (· - ·) (J.apply_symm_apply x) (J.apply_symm_apply (K v)))).symm
  have lkv : L (K v) = v := DFunLike.congr_fun lk v
  change L x = v
  apply sub_eq_zero.mp
  rw [← lkv,← map_sub,hxy]
  dsimp only [J]
  rw [he]
  exact DFunLike.congr_fun l0 _

private theorem fiberGerm (hi : IsSmoothEmbedding T S i)
    (A B : TubularNeighborhood N) (ha : NormalCompatible N A) (hb : NormalCompatible N B)
    (D : NormalTotal N → NormalTotal N)
    (hd : ∀ p, ∀ᶠ z in 𝓝 (normalZero N p), ∃ (a : z ∈ A.domain) (b : D z ∈ B.domain),
      (B.homeomorph ⟨D z,b⟩).val = (A.homeomorph ⟨z,a⟩).val)
    (p : P) (cd : Tendsto D (𝓝 (normalZero N p)) (𝓝 (normalZero N p)))
    (c : ModelChart m .euclidean P) (hc : c ∈ T.smoothStructure.val) (hpc : p ∈ c.source) :
    let E := normalBundle N
    ∃ (j k : P) (hj : p ∈ E.baseSet j) (hk : p ∈ E.baseSet k)
      (f : Euclidean (m+(n-m)) → Euclidean (n-m))
      (L : Euclidean (m+(n-m)) →L[ℝ] Euclidean (n-m)),
      let b := bundleChart E.coordinates (E.trivialization j) c
      HasStrictFDerivAt f L (b (normalZero N p)).val ∧
      (∀ᶠ z in 𝓝 (normalZero N p), f (b z).val = (E.trivialization k (D z)).2) ∧
      ∀ v, L (E.coordinates.linearEquiv (0,E.fiberCoordinates j p hj v)) =
        E.fiberCoordinates k p hk v := by
  classical
  intro E
  obtain ⟨G,hG,ga⟩ := ha
  obtain ⟨F,hF,fb⟩ := hb
  obtain ⟨j,hj,d',hd',hp',K',hK',hn'⟩ := ga p
  obtain ⟨k,hk,d,hdm,hp,K,hK,hn⟩ := fb p
  obtain ⟨R,hR,hr⟩ := changeTest A G hG p j hj d' d hd' hdm hp' hp K' hK' hn'
  let Y := fun y => if h : y ∈ B.target then (B.homeomorph.symm ⟨y,h⟩).val else normalZero N p
  have hy (y : B.target) : (B.homeomorph.symm y).val = Y y.val :=
    by simp [Y,y.property]
  have yf (z) (hz : z ∈ B.domain) : Y (F z) = z := by
    rw [← hF ⟨z,hz⟩,← hy,B.homeomorph.symm_apply_apply]
  have gz : G (normalZero N p) = i p := (hG _).symm.trans (A.zero_eq p)
  have fz : F (normalZero N p) = i p := (hF _).symm.trans (B.zero_eq p)
  have yz : Y (i p) = normalZero N p := fz ▸ yf _ (B.zero_mem p)
  let b := bundleChart E.coordinates (E.trivialization j) c
  let a := bundleChart E.coordinates (E.trivialization k) c
  have ma : Y (i p) ∈ a.source := by
    rw [yz]
    exact (mem_bundleChart_source _ _ _ _).mpr ⟨(E.trivialization_baseSet k).symm ▸ hk,hpc⟩
  have mb : normalZero N p ∈ b.source :=
    (mem_bundleChart_source _ _ _ _).mpr ⟨(E.trivialization_baseSet j).symm ▸ hj,hpc⟩
  obtain ⟨U,uo,um,Z,hZ,ez⟩ := (extendSmooth _ Y hy B.inverse_smooth _
    (B.inclusion_mem (mem_range_self p))).2 d hdm a (E.chart_mem k c hc) hp ma
  let snd := (ContinuousLinearMap.snd ℝ (Euclidean m) (Euclidean (n-m))).comp
    E.coordinates.linearEquiv.symm.toContinuousLinearMap
  let W := snd ∘ Z
  have sw : ContDiffAt ℝ (⊤ : ℕ∞) W (d (i p)).val :=
    snd.contDiff.contDiffAt.comp _ (hZ.contDiffAt (uo.mem_nhds um))
  have wk : ∀ᶠ z in 𝓝 (normalZero N p), W (d (F z)).val = (E.trivialization k z).2 := by
    have fc := (extendSmooth _ F hF B.smooth _ (B.zero_mem p)).1.tendsto
    rw [fz] at fc
    filter_upwards [ez.comp_tendsto fc,B.isOpen_domain.mem_nhds (B.zero_mem p),
      a.open_source.mem_nhds (show normalZero N p ∈ a.source by rwa [← yz])] with z e hz hza
    change Z (d (F z)).val = (a (Y (F z))).val at e
    change snd (Z (d (F z)).val) = _
    rw [e,yf _ hz,bundleChart_val _ _ _ _ ((mem_bundleChart_source _ _ _ _).mp hza).1]
    exact congrArg Prod.snd (E.coordinates.linearEquiv.symm_apply_apply _)
  have dw := (sw.differentiableAt (by simp)).hasFDerivAt
  have formula := inverseDerivative hi B F hF p k hk d hdm hp K hK hn W _ dw wk
  have gs := extendSmooth _ G hG A.smooth _ (A.zero_mem p)
  obtain ⟨V,vo,vm,X,hX,ex⟩ := gs.2 b (E.chart_mem j c hc) d hdm mb (gz.symm ▸ hp)
  have xe : X (b (normalZero N p)).val = (d (i p)).val :=
    ex.eq_of_nhds.trans (by rw [gz])
  have sx := hX.contDiffAt (vo.mem_nhds vm)
  have dx := sx.hasStrictFDerivAt (by simp)
  have dw' := sw.hasStrictFDerivAt (by simp)
  rw [← xe] at dw'
  refine ⟨j,k,hj,hk,W ∘ X,_,dw'.comp _ dx,?_,?_⟩
  · filter_upwards [hd p,cd.eventually wk,ex] with z h w e
    obtain ⟨ha,hb,eq⟩ := h
    have ef : G z = F (D z) := (hG ⟨z,ha⟩).symm.trans (eq.symm.trans (hF ⟨_,hb⟩))
    change W (X (b z).val) = _
    rw [show X (b z).val = (d (G z)).val from e,ef]
    exact w
  · intro v
    obtain ⟨L,hL,blocks⟩ := bundle_derivative_at_zero E (fun z => (d (G z)).val)
      (fun x => (d (i x)).val) p j hj c hc hpc
      (smoothAt_target_chart _ _ G _ gs d hdm (gz.symm ▸ hp))
      (fun x => congrArg (fun y => (d y).val) ((hG _).symm.trans (A.zero_eq x))) R hR
    have eq := FiniteRegularity.extension_independence b (fun z => (d (G z)).val)
      (normalZero N p) mb _ L ⟨X,dx.hasFDerivAt,ex⟩ hL
    rw [ContinuousLinearMap.comp_apply,xe,eq]
    let u := E.fiberCoordinates j p hj v
    have eu : L (E.coordinates.linearEquiv (0,u)) = R u := by
      have ee := DFunLike.congr_fun blocks (0,u)
      simpa using ee
    rw [eu]; apply formula; rw [hr]
    exact ((E.fiberCoordinates j p hj).symm_apply_apply v).trans ((E.fiberCoordinates k p hk).symm_apply_apply v).symm
private theorem atZero (hi : IsSmoothEmbedding T S i)
    (A B : TubularNeighborhood N) (ha : NormalCompatible N A) (hb : NormalCompatible N B)
    (D : NormalTotal N → NormalTotal N)
    (hd : ∀ p, ∀ᶠ z in 𝓝 (normalZero N p), ∃ (a : z ∈ A.domain) (b : D z ∈ B.domain),
      (B.homeomorph ⟨D z,b⟩).val = (A.homeomorph ⟨z,a⟩).val)
    (dc : ∀ p, Tendsto D (𝓝 (normalZero N p)) (𝓝 (normalZero N p)))
    (d0 : ∀ p, D (normalZero N p) = normalZero N p)
    (z : NormalTotal N) : ContinuousAt (deform N D) (0,z) := by
  classical
  let E := normalBundle N
  let p := z.proj
  obtain ⟨c,hc,hpc⟩ := T.smoothStructure.property.1.1 p
  obtain ⟨j,k,hj,hk,f,L,hs,ef,el⟩ := fiberGerm hi A B ha hb D hd p (dc p) c hc hpc
  let b := bundleChart E.coordinates (E.trivialization j) c
  let e := E.trivialization k
  let a := E.trivialization j
  let C := E.coordinates.linearEquiv
  let l := 𝓝 ((0 : I),z)
  let s := fun q : I × NormalTotal N => normalScale N q.1.val q.2
  let r := fun q : I × NormalTotal N => normalZero N q.2.proj
  have ss : Tendsto s l (𝓝 (normalZero N p)) := by
    have cs : Continuous s :=
      (scaleCont N).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    have se : s (0,z) = normalZero N p := by simp [s,normalScale,normalZero,p]
    exact se ▸ cs.tendsto (0,z)
  have tz : Tendsto Prod.snd l (𝓝 z) := continuous_snd.tendsto _
  have tp : Tendsto (fun q : I × NormalTotal N => q.2.proj) l (𝓝 p) :=
    (E.projection_smooth z).1.tendsto.comp tz
  have tr : Tendsto r l (𝓝 (normalZero N p)) := (E.zero_smooth p).1.tendsto.comp tp
  have hja : p ∈ a.baseSet := (E.trivialization_baseSet j).symm ▸ hj
  have hke : p ∈ e.baseSet := (E.trivialization_baseSet k).symm ▸ hk
  have mb : normalZero N p ∈ b.source :=
    (mem_bundleChart_source _ _ _ _).mpr ⟨hja,hpc⟩
  have cb := (continuous_subtype_val.continuousAt.comp (b.continuousAt mb)).tendsto
  let w := fun q : I × NormalTotal N => C (0,(a q.2).2)
  have tw : Tendsto w l (𝓝 (C (0,(a z).2))) :=
    C.continuous.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (((a.tendsto_nhds_iff (a.mem_source.mpr hja)).mp tz).2))
  have diff : ∀ᶠ q in l, (b (s q)).val - (b (r q)).val = q.1.val • w q := by
    filter_upwards [tp.eventually (a.open_baseSet.eventually_mem hja)] with q hq
    have hq' : q.2.proj ∈ E.baseSet j := (E.trivialization_baseSet j) ▸ hq
    let J := E.fiberCoordinates j q.2.proj hq'
    rw [bundleChart_val E.coordinates a c (s q) hq,bundleChart_val E.coordinates a c (r q) hq]
    change C ((c q.2.proj).val,J (q.1.val • q.2.snd)) - C ((c q.2.proj).val,J 0) =
      q.1.val • C (0,J q.2.snd)
    rw [← map_sub,← map_smul,map_smul,map_zero]
    congr 1
    ext <;> simp
  have terr := strictLimit hs (cb.comp ss) (cb.comp tr) tw diff
  have tl := L.continuous.continuousAt.tendsto.comp tw
  have leq : L (C (0,(a z).2)) = (e z).2 := el z.snd
  rw [leq] at tl
  have tdz := (dc p).comp ss
  have tdp : Tendsto (fun q => (D (s q)).proj) l (𝓝 p) :=
    (E.projection_smooth (normalZero N p)).1.tendsto.comp tdz
  have me : z ∈ e.source := e.mem_source.mpr hke
  change Tendsto _ l (𝓝 (deform N D (0,z)))
  rw [show deform N D (0,z) = z by simp [deform],e.tendsto_nhds_iff me]
  constructor
  · apply (tp.if' (p := fun q => q.1 = 0) tdp).congr'
    filter_upwards with q
    unfold deform
    simp only [Function.comp_apply]
    split <;> rfl
  · have te := (e.tendsto_nhds_iff me).mp tz
    have ts := terr.add tl
    rw [zero_add] at ts
    apply (te.2.if' (p := fun q => q.1 = 0) ts).congr'
    filter_upwards [ss.eventually ef,tr.eventually ef,diff,
      tdp.eventually (e.open_baseSet.eventually_mem hke),
      tp.eventually (e.open_baseSet.eventually_mem hke)] with q es er eq h1 h2
    change f (b (s q)).val = (e (D (s q))).2 at es
    change f (b (r q)).val = (e (D (normalZero N q.2.proj))).2 at er
    rw [d0] at er
    rw [show (e (normalZero N q.2.proj)).2 = 0 from
      map_zero (E.fiberCoordinates k q.2.proj ((E.trivialization_baseSet k) ▸ h2))] at er
    unfold deform
    by_cases h : q.1 = 0
    · rw [ite_eq_left h,ite_eq_left h]
    rw [ite_eq_right h,ite_eq_right h]
    change q.1.val⁻¹ • (f (b (s q)).val - f (b (r q)).val -
      L ((b (s q)).val - (b (r q)).val)) + L (w q) =
      E.fiberCoordinates k (D (s q)).proj ((E.trivialization_baseSet k) ▸ h1) (q.1.val⁻¹ • (D (s q)).snd)
    have nz : q.1.val ≠ 0 := fun h' => h (Subtype.ext h')
    rw [es,er,sub_zero,eq,map_smul,smul_sub,inv_smul_smul₀ nz,sub_add_cancel,map_smul]
    rfl
theorem comparison : comparisonType.{u} := by
  classical
  intro m n P M _ _ T S i hi _ N A B ha hb g
  obtain ⟨G,hG,_⟩ := (show NormalCompatible N A from ha)
  obtain ⟨F,hF,_⟩ := (show NormalCompatible N B from hb)
  let D := fun z => if h : G z ∈ B.target then (B.homeomorph.symm ⟨G z,h⟩).val else z
  have dprop (z) (h : G z ∈ B.target) :
      D z ∈ B.domain ∧ F (D z) = G z := by
    simp only [D,dite_eq_left h]
    exact ⟨Subtype.property _, (hF _).symm.trans
      (congrArg Subtype.val (B.homeomorph.apply_symm_apply _))⟩
  have inj (x y) (hx : x ∈ B.domain) (hy : y ∈ B.domain) (h : F x = F y) : x = y :=
    congrArg Subtype.val (B.homeomorph.injective (Subtype.ext
      ((hF ⟨x,hx⟩).trans (h.trans (hF ⟨y,hy⟩).symm))))
  have f0 (p) : F (normalZero N p) = i p := (hF _).symm.trans (B.zero_eq p)
  have g0 (p) : G (normalZero N p) = i p := (hG _).symm.trans (A.zero_eq p)
  have d0 (p) : D (normalZero N p) = normalZero N p := by
    obtain ⟨hd,he⟩ := dprop (normalZero N p) (by rw [g0]; exact B.inclusion_mem ⟨p,rfl⟩)
    exact inj _ _ hd (B.zero_mem p) (he.trans ((g0 p).trans (f0 p).symm))
  have fg : Continuous (fun z : A.domain => G z.val) := by
    rw [show (fun z : A.domain => G z.val) = fun z => (A.homeomorph z).val from
      funext fun z => (hG z).symm]
    exact continuous_subtype_val.comp A.homeomorph.continuous
  let V := A.domain ∩ G ⁻¹' B.target
  have vo : IsOpen V := by
    exact isOpen_iff_mem_nhds.mpr fun z hz => inter_mem (A.isOpen_domain.mem_nhds hz.1)
      (extCont A.isOpen_domain fg z hz.1 (B.isOpen_target.mem_nhds hz.2))
  have vz (p) : normalZero N p ∈ V :=
    ⟨A.zero_mem p,show G _ ∈ B.target by rw [g0]; exact B.inclusion_mem ⟨p,rfl⟩⟩
  have dc : ContinuousOn D V := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let r : V → B.target := fun z => ⟨G z.val,z.property.2⟩
    have cr : Continuous r := (fg.comp (show Continuous (fun z : V =>
      (⟨z.val,z.property.1⟩ : A.domain)) from continuous_subtype_val.subtype_mk _)).subtype_mk _
    convert continuous_subtype_val.comp (B.homeomorph.symm.continuous.comp cr) using 1
    exact funext fun z => dite_eq_left z.property.2
  obtain ⟨R,hr,rp,uo,sub,_⟩ := Tubular.shrink (normalBundle N) g V vo vz
  let U := {z : NormalTotal N | g.form z.proj z.snd z.snd < R z.proj ^ 2}
  have uv : U ⊆ V := fun z hz => sub _ _ (le_of_lt hz)
  have star (z) (hz : z ∈ U) (t : I) : normalScale N t.val z ∈ U := by
    change g.form z.proj (t.val • z.snd) (t.val • z.snd) < R z.proj ^ 2
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    have h : 0 ≤ g.form z.proj z.snd z.snd := by
      by_cases e : z.snd = 0
      · rw [e,map_zero]
      exact (g.positive _ _ e).le
    exact lt_of_le_of_lt ((mul_le_of_le_one_left (mul_nonneg t.property.1 h) t.property.2).trans
      (mul_le_of_le_one_left h t.property.2)) hz
  have one (z) : normalScale N 1 z = z := by simp [normalScale]
  have zero (z) : normalScale N 0 z = normalZero N z.proj := by simp [normalScale,normalZero]
  have fixs (p t) : normalScale N t (normalZero N p) = normalZero N p := by
    simp [normalScale,normalZero]
  have dp (z) (hz : z ∈ U) := dprop z (uv hz).2
  have dz (z) (hz : z ∈ U) : (D z).snd = 0 ↔ z.snd = 0 := by
    constructor
    · intro e
      have eq : D z = normalZero N (D z).proj := by
        unfold normalZero; rw [← e]
      have eg := (dp _ hz).2.symm.trans ((congrArg F eq).trans
        ((f0 _).trans (g0 _).symm))
      have ez : z = normalZero N (D z).proj :=
        congrArg Subtype.val (A.homeomorph.injective (Subtype.ext
          ((hG ⟨z,(uv hz).1⟩).trans (eg.trans (hG ⟨_,A.zero_mem _⟩).symm))))
      exact (show ∀ x, x = normalZero N (D z).proj → x.snd = 0 from fun _ h => h.symm ▸
        (show (normalZero N (D z).proj).snd = 0 from rfl)) z ez
    · intro e
      have eq : z = normalZero N z.proj := by unfold normalZero; rw [← e]
      rw [eq,d0]; rfl
  have nz {t : I} (ht : t ≠ 0) : t.val ≠ 0 := fun e => ht (Subtype.ext e)
  have cs : Continuous (fun q : I × NormalTotal N => normalScale N q.1.val q.2) :=
    (scaleCont N).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  refine ⟨R,D,F,deform N D,hr,rp,uo,?_,fun _ h => (uv h).1,star,fun z => (hF z).symm,
    fun z hz => ⟨(dp _ hz).1,fun h => (dp _ hz).2.trans (hG ⟨_,h⟩).symm⟩,?_,?_,?_,?_⟩
  · intro p
    change g.form p 0 0 < R p ^ 2
    simpa using pow_pos (rp p) 2
  · rintro ⟨t,z⟩ ⟨_,hz⟩
    apply ContinuousAt.continuousWithinAt
    by_cases ht : t = 0
    · subst t
      refine atZero hi A B ha hb D ?_ (fun p => ?_) d0 z
      · intro p
        filter_upwards [vo.mem_nhds (vz p)] with x hx
        obtain ⟨hd,he⟩ := dprop x hx.2
        exact ⟨hx.1,hd,(hF _).trans (he.trans (hG ⟨x,hx.1⟩).symm)⟩
      simpa only [d0] using (dc.continuousAt (vo.mem_nhds (vz p))).tendsto
    have cd := (dc.continuousAt (vo.mem_nhds (uv (star z hz t)))).comp (f := fun q : I × NormalTotal N => normalScale N q.1.val q.2)
      (cs.continuousAt (x := (t,z)))
    have ci := (continuous_subtype_val.comp continuous_fst :
      Continuous (fun q : I × NormalTotal N => q.1.val)).continuousAt (x := (t,z))
    apply ((scaleCont N).continuousAt.comp ((ci.inv₀ (nz ht)).prodMk_nhds cd)).congr
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (isOpen_ne.mem_nhds ht)] with q hq
    exact (ite_eq_right (show q.1 ≠ 0 from hq)).symm
  · intro z hz
    refine ⟨by simp [deform],by simp [deform,one],fun t => ⟨fun h => ite_eq_right h,?_⟩⟩
    by_cases ht : t = 0
    · subst t; unfold deform; rw [ite_eq_left (show (0 : I) = 0 from rfl)]
    unfold deform
    rw [ite_eq_right ht]
    change t.val⁻¹ • (D (normalScale N t.val z)).snd = 0 ↔ _
    rw [smul_eq_zero, dz _ (star z hz t)]
    simp [normalScale,nz ht]
  · intro p t
    simp [deform,fixs,d0]
  · intro z hz
    have fc : ContinuousOn F B.domain := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      convert continuous_subtype_val.comp B.homeomorph.continuous using 1
      exact funext fun x => (hF x).symm
    let d := fun t : I => D (normalScale N t.val z)
    have cd : Continuous d := dc.comp_continuous
      (cs.comp (continuous_id.prodMk (continuous_const (y := z)))) (fun t => uv (star _ hz t))
    have dm (t : I) : d t ∈ B.domain := (dp _ (star _ hz t)).1
    have e0 : d 0 = normalZero N z.proj := by simp [d,zero,d0]
    have e1 : d 1 = D z := by simp [d,one]
    let Q := fun q : I × I => F (normalScale N q.1.val (d q.2))
    have cq : Continuous Q := fc.comp_continuous
      (cs.comp (continuous_fst.prodMk (cd.comp continuous_snd)))
      (fun q => B.star _ (dm _) _ q.1.property)
    have q0 (t : I) : Q (t,0) = i z.proj := by simp [Q,e0,fixs,f0]
    have q1 (t : I) : Q (1,t) = F (d t) := by simp [Q,one]
    have qb (t : I) : Q (t,1) = F (normalScale N t.val (D z)) := by simp [Q,e1]
    have qc (t : I) : Q (0,t) = i (deform N D (t,z)).proj := by
      change F (normalScale N 0 (d t)) = _
      rw [zero,f0]
      by_cases ht : t = 0
      · subst t; rw [e0]; simp [deform,normalZero]
      simp [deform,ht,d,normalScale]
    let a : Path (i z.proj) (F (D z)) :=
      ⟨⟨fun t => Q (1,t),cq.comp (continuous_const.prodMk continuous_id)⟩,
        q0 1,(q1 1).trans (congrArg F e1)⟩
    let b : Path (i (D z).proj) (F (D z)) :=
      ⟨⟨fun t => Q (t,1),cq.comp (continuous_id.prodMk continuous_const)⟩,
        by change Q (0,1) = _; simp [qb,zero,f0], (q1 1).trans (congrArg F e1)⟩
    let c : Path (i z.proj) (i (D z).proj) :=
      ⟨⟨fun t => Q (0,t),cq.comp (continuous_const.prodMk continuous_id)⟩,
        q0 0,b.source⟩
    exact ⟨a,b,c,q1,qb,qc,square Q cq a b c q0 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
