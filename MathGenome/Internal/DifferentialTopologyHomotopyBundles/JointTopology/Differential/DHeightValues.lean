import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DHeightValues
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DExhaustion

namespace JointTopology.HeightValues
open SmoothManifolds RegularLevelData JetAtlas JetTest MorseData Filter Topology Set DJetAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
universe u
variable {n d k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {T : Manifold d .euclidean (Euclidean d)} {h : M → ℝ}

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def differences (J : Fin (k+1) → E → F) (y : Fin (k+1) → E) (j : Fin k) :=
  J 0 (y 0) - J j.succ (y j.succ)

/-- Subtract a common offset so the exceptional slot need not move. -/
theorem diffRegular {J : Fin (k+1) → E → F} {p : Fin (k+1) → E}
    (hl : ∀ j, Local (J j) (p j)) (b : Fin (k+1))
    (hs : ∀ j, j ≠ b → Function.Surjective (fderiv ℝ (J j) (p j))) :
    Regular (differences J) p := by
  let P (j : Fin (k+1)) : (Fin (k+1) → E) →L[ℝ] E := ContinuousLinearMap.proj j
  have hL (j) : Local (J j ∘ P j) p :=
    (hl j).compose (f := P j) (x := p) (local_of_smooth (P j).contDiff)
  have hd : Local (differences J) p := by
    apply DJetTest.local_pi (J := fun j (y : Fin (k+1) → E) => J 0 (y 0) - J j.succ (y j.succ))
    intro j
    obtain ⟨U,hu,hp,ha⟩ := hL 0
    obtain ⟨V,hv,hq,hb⟩ := hL j.succ
    exact ⟨U ∩ V,hu.inter hv,⟨hp,hq⟩,(ha.mono inter_subset_left).sub (hb.mono inter_subset_right)⟩
  refine ⟨hd,?_⟩
  intro w
  let t : Fin (k+1) → F := Fin.cases 0 (fun j => -w j)
  have aux (j) : ∃ v, fderiv ℝ (J j) (p j) v = t j - t b := by
    by_cases he : j = b
    · subst j
      exact ⟨0,by simp⟩
    exact hs j he _
  choose v hv using aux
  refine ⟨v,funext fun j => ?_⟩
  have hj (l) := ((hl l).atPoint.differentiableAt (by simp)).hasFDerivAt.comp p
    (P l).hasFDerivAt
  have eq := (hasFDerivAt_pi'.mp (hd.atPoint.differentiableAt (by simp)).hasFDerivAt j).unique
    ((hj 0).sub (hj j.succ))
  refine (DFunLike.congr_fun eq v).trans ?_
  change fderiv ℝ (J 0) (p 0) (v 0) - fderiv ℝ (J j.succ) (p j.succ) (v j.succ) = _
  rw [hv,hv,sub_sub_sub_cancel_right]
  simp [t]
end

theorem exception {x : Fin (k+1) → M} (hx : equalHeight h x)
    (hi : InjOn h {p | IsCritical S h p}) :
    ∃ b, ∀ j, j ≠ b → ¬ IsCritical S h (x j) := by
  by_cases hh : ∃ b, IsCritical S h (x b)
  · obtain ⟨b,hb⟩ := hh
    have eq (j : Fin (k+1)) : h (x 0) = h (x j) := Fin.cases rfl hx.2 j
    exact ⟨b,fun j hj hc => hj (hx.1 (hi hc hb ((eq j).symm.trans (eq b))))⟩
  exact ⟨0,fun j _ hj => hh ⟨j,hj⟩⟩

theorem scalar (hh : IsSmoothReal S h) (c : Chart S) {x : M} (hx : x ∈ c.val.source) :
    ∃ H : Euclidean n → ℝ, Local H (c.val x).val ∧
      (∀ᶠ y in 𝓝 x, H (c.val y).val = h y) ∧
      (¬ IsCritical S h x → Function.Surjective (fderiv ℝ H (c.val x).val)) := by
  obtain ⟨U,ho,hu,G,hG,he⟩ := (hh x).2 _ c.property hx
  let A : Euclidean 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let H := A ∘ G
  have hl : Local H (c.val x).val := ⟨U,ho,hu,A.contDiff.comp_contDiffOn hG⟩
  have hn : ∀ᶠ y in 𝓝 x, H (c.val y).val = h y := by
    filter_upwards [he] with y hy
    exact congrFun hy 0
  refine ⟨H,hl,hn,?_⟩
  intro hr
  let L := fderiv ℝ H (c.val x).val
  have hne : ∃ v, L v ≠ 0 := by
    by_contra! hz
    exact hr ⟨c.val,H,⟨c.property,hx,U,ho,hu,A.contDiff.comp_contDiffOn hG,hn⟩,
      ContinuousLinearMap.ext hz⟩
  obtain ⟨v,hv⟩ := hne
  intro w
  exact ⟨(w / L v) • v,by change L _ = _; rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]⟩

theorem boundaryless (T : Manifold d .euclidean (Euclidean d)) : IsBoundaryless T := by
  apply eq_empty_of_forall_notMem
  rintro x ⟨c,_,_,hx⟩
  exact hx

theorem inverseChart (ht : HasStandardEuclideanChart T) (c : Chart T)
    {x : Euclidean d} (hx : x ∈ c.val.source) :
    ∃ G, Regular G (c.val x).val ∧ ∀ᶠ y in 𝓝 x, G (c.val y).val = y := by
  obtain ⟨b,hb,hu,hi⟩ := ht
  let a : Chart T := ⟨b,hb⟩
  have ha : x ∈ a.val.source := hu.symm ▸ mem_univ _
  obtain ⟨G,hg⟩ := transition c a hx ha
  obtain ⟨P,hp⟩ := transition a c ha hx
  obtain ⟨lg,eg⟩ := unpack hg
  obtain ⟨lp,ep⟩ := unpack hp
  have eq : G ∘ P =ᶠ[𝓝 (a.val x).val] id := by
    rw [← coord_nhds (boundaryless T) a ha]
    apply eventually_map.mpr
    filter_upwards [eg,ep] with y hy hz
    exact (congrArg G hz).trans hy
  have h0 : P (a.val x).val = (c.val x).val := ep.eq_of_nhds
  have dg : DifferentiableAt ℝ G (P (a.val x).val) := by
    rw [h0]
    exact lg.atPoint.differentiableAt (by simp)
  have inv := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ dg (lp.atPoint.differentiableAt (by simp)),h0,fderiv_id] at inv
  exact ⟨G,⟨lg,fun v => ⟨_,DFunLike.congr_fun inv v⟩⟩,eg.mono fun y hy => hy.trans (hi y)⟩

theorem block {H : Euclidean n → ℝ} {G : Euclidean d → Euclidean d}
    {p : JetCoordinates n d 0} (hl : Local H p.1) (hg : Regular G p.2.1) :
    Local (fun y : JetCoordinates n d 0 => (H y.1,G y.2.1)) p ∧
    (Function.Surjective (fderiv ℝ H p.1) →
      Function.Surjective (fderiv ℝ (fun y : JetCoordinates n d 0 => (H y.1,G y.2.1)) p)) := by
  let A : JetCoordinates n d 0 →L[ℝ] Euclidean n := ContinuousLinearMap.fst ℝ _ _
  let B : JetCoordinates n d 0 →L[ℝ] Euclidean d :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have lg : Local G (B p) := hg.1
  refine ⟨(hl.compose (x := p) (f := A) (by exact local_of_smooth (x := p) A.contDiff)).pair
    (lg.compose (x := p) (f := B) (by exact local_of_smooth (x := p) B.contDiff)),?_⟩
  intro hs w
  have da := (hl.atPoint.differentiableAt (by simp)).hasFDerivAt.comp (f := ⇑A) p (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := JetCoordinates n d 0) (F := Euclidean n) A)
  have db := (lg.atPoint.differentiableAt (by simp)).hasFDerivAt.comp (f := ⇑B) p (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := JetCoordinates n d 0) (F := Euclidean d) B)
  obtain ⟨v,hv⟩ := hs w.1
  obtain ⟨u,hu⟩ := hg.2 w.2
  refine ⟨(v,u,0),?_⟩
  exact (DFunLike.congr_fun (da.prodMk db).fderiv (v,u,0)).trans (Prod.ext hv hu)

variable [TopologicalSpace (Jet S T 0)]
  {e : Index S T → OpenPartialHomeomorph (Jet S T 0) (JetCoordinates n d 0)}

theorem slot (hS : IsBoundaryless S) (hh : IsSmoothReal S h)
    (ht : HasStandardEuclideanChart T) (he : Compatible e)
    {i : Index S T} {z : Jet S T 0} (hi : z ∈ (e i).source) :
    ∃ J : JetCoordinates n d 0 → ℝ × Euclidean d, Local J (e i z) ∧
      (¬ IsCritical S h (jetSource z) → Function.Surjective (fderiv ℝ J (e i z))) ∧
      Tendsto (fun y => jetSource ((e i).symm y)) (𝓝 (e i z)) (𝓝 (jetSource z)) ∧
      ∀ᶠ y in 𝓝 (e i z), J y = (h (jetSource ((e i).symm y)),jetTarget ((e i).symm y)) := by
  have good : Good i (e i).toPartialEquiv := he i
  have hp := (good.2.2 z (e i z)).mpr ⟨hi,rfl⟩
  obtain ⟨H,hl,hn,hs⟩ := scalar hh i.1 hp.2.2.1
  obtain ⟨G,hg,hm⟩ := inverseChart ht i.2 hp.2.2.2.1
  rw [← hp.2.2.2.2.1] at hl hs
  rw [← hp.2.2.2.2.2.1] at hg
  obtain ⟨ha,hb⟩ := block (p := e i z) hl hg
  obtain ⟨hu,hx,hy⟩ := good.tendsto hS (boundaryless T) ((e i).map_source hi)
  change Tendsto (fun y => jetSource ((e i).symm y)) _ (𝓝 (jetSource ((e i).symm (e i z)))) at hx
  change Tendsto (fun y => jetTarget ((e i).symm y)) _ (𝓝 (jetTarget ((e i).symm (e i z)))) at hy
  rw [(e i).left_inv hi] at hx hy
  refine ⟨_,ha,hb ∘ hs,hx,?_⟩
  filter_upwards [hu,hx.eventually hn,hy.eventually hm] with y h₁ h₂ h₃
  have hp' := good.inv h₁
  rw [hp'.2.2.2.2.1,hp'.2.2.2.2.2.1]
  exact Prod.ext h₂ h₃

def normal (h : M → ℝ) (z : Power S T 0 (k+1)) (j : Fin k) :=
  (h (jetSource (z 0)),jetTarget (z 0)) -
    (h (jetSource (z j.succ)),jetTarget (z j.succ))

omit [TopologicalSpace (Jet S T 0)] in
theorem normal_iff {z : Power S T 0 (k+1)}
    (hx : Function.Injective (fun j => jetSource (z j))) :
    z ∈ locus S T h k ↔ normal h z = 0 := by
  constructor
  · intro hz
    exact funext fun j => sub_eq_zero.mpr (Prod.ext (hz.1.2 j) (hz.2 j))
  intro hz
  have aux (j : Fin k) := Prod.mk.inj (sub_eq_zero.mp
    (show normal h z j = 0 from congrFun hz j))
  exact ⟨⟨hx,fun j => (aux j).1⟩,fun j => (aux j).2⟩

theorem equations (hS : IsBoundaryless S) (hh : IsSmoothReal S h)
    (hc : InjOn h {p | IsCritical S h p}) (ht : HasStandardEuclideanChart T) (he : Compatible e)
    {i : Fin (k+1) → Index S T} {z : Power S T 0 (k+1)} (hz : z ∈ locus S T h k)
    (hi : z ∈ (productChart e i).source) :
    ∃ D : Space n d 0 (k+1) → Fin k → ℝ × Euclidean d, Regular D (productChart e i z) ∧
      ∀ᶠ y in 𝓝 (productChart e i z), D y = normal h ((productChart e i).symm y) ∧
        ((productChart e i).symm y ∈ locus S T h k ↔ D y = 0) := by
  let := S.topologicalManifold.hausdorff
  let c := productChart e i
  choose J hl hs hx hn using fun j => slot hS hh ht he (i := i j) (z := z j) (hi j trivial)
  obtain ⟨b,hb⟩ := exception hz.1 hc
  refine ⟨differences J,diffRegular (p := c z) hl b (fun j hj => hs j (hb j hj)),?_⟩
  have tend : Tendsto (fun y => fun j => jetSource (c.symm y j)) (𝓝 (c z))
      (𝓝 (fun j => jetSource (z j))) :=
    tendsto_pi_nhds.mpr fun j => (hx j).comp (continuous_apply j).continuousAt
  have near : ∀ᶠ y in 𝓝 (c z), ∀ j, J j (y j) =
      (h (jetSource (c.symm y j)),jetTarget (c.symm y j)) :=
    eventually_all.mpr fun j => by
      have hj : Tendsto (fun y : Space n d 0 (k+1) => y j) (𝓝 (c z)) (𝓝 (e (i j) (z j))) :=
        (continuous_apply j).continuousAt
      exact hj.eventually (hn j)
  filter_upwards [near,tend.eventually ((open_tuples (continuous_id (X := M)) (k+1)).eventually_mem hz.1.1)]
    with y hy hinj
  have eq : differences J y = normal h (c.symm y) := by
    funext j
    unfold differences
    rw [hy,hy]
    rfl
  exact ⟨eq,(normal_iff (h := h) (z := c.symm y) hinj).trans (by rw [eq])⟩

theorem jetTest (hS : IsBoundaryless S) (hh : IsSmoothReal S h)
    (hc : InjOn h {p | IsCritical S h p}) (ht : HasStandardEuclideanChart T) (he : Compatible e)
    {i : Fin (k+1) → Index S T} {z : Power S T 0 (k+1)} (hz : z ∈ locus S T h k)
    (hi : z ∈ (productChart e i).source) :
    ∃ D, Defines e (locus S T h k) i (k := (1+d)*k) D (productChart e i z) := by
  obtain ⟨H,⟨hl,hs⟩,hn⟩ := equations hS hh hc ht he hz hi
  let L : (Fin k → ℝ × Euclidean d) ≃L[ℝ] Euclidean ((1+d)*k) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean,ModelData.Euclidean,Module.finrank_prod,
      Module.finrank_pi_fintype,mul_comm])
  let p := productChart e i z
  have hL : Local H p := hl
  refine ⟨L ∘ H,?_,Local.compose (f := H) (local_of_smooth L.contDiff) hL,?_⟩
  · filter_upwards [hn] with y hy
    rw [Function.comp_apply,L.map_eq_zero_iff]
    exact hy.2
  rw [fderiv_comp _ L.differentiableAt (hL.atPoint.differentiableAt (by simp)),L.fderiv]
  exact L.surjective.comp hs

theorem tests : testsType.{u} := by
  intro n a M _ S hS hn h hh hc k _
  constructor
  · intro x hx c hmem
    obtain ⟨b,hb⟩ := exception hx hc
    choose J hl hm hs using fun j => scalar hh (c j) (hmem j)
    refine ⟨differences J,diffRegular (p := coords c x) hl b (fun j hj => hs j (hb j hj)),?_⟩
    have near : ∀ᶠ y in 𝓝 x, ∀ j, J j ((c j).val (y j)).val = h (y j) := by
      apply eventually_all.mpr
      intro j
      have hj : Tendsto (fun y : Fin (k+1) → M => y j) (𝓝 x) (𝓝 (x j)) :=
        (continuous_apply j).continuousAt
      exact hj.eventually (hm j)
    filter_upwards [near] with y hy
    intro j
    unfold differences coords
    rw [hy,hy]
  intro T ht _ e he z hz i hi
  have r := jetTest hS hh hc ht he hz hi
  rwa [show 1 + (2*n-1) = 2*n by omega] at r

theorem transverseNormal (hS : IsBoundaryless S) (hh : IsSmoothReal S h)
    (hc : InjOn h {p | IsCritical S h p}) (ht : HasStandardEuclideanChart T) (he : Compatible e)
    {g : SmoothMaps S T} {x : Fin (k+1) → M} (hz : jets 0 g x ∈ locus S T h k)
    (tr : Transverse e (locus S T h k) g x) :
    ∃ c : Fin (k+1) → Chart S, (∀ j, x j ∈ (c j).val.source) ∧
      ∃ D : Base n (k+1) → Fin k → ℝ × Euclidean d, Regular D (coords c x) ∧
        ∀ᶠ y in 𝓝 x, D (coords c y) = normal h (jets 0 g y) := by
  obtain ⟨i,hi,l,B,hB,G,eg,_,hs⟩ := tr
  let := smoothTopology S T
  have hx : DJetTest.Fits i (g,x) := (DJetTest.fits_iff he).mpr hi
  let P := DJetTest.expr 0 i (g,x)
  let C := productChart e i
  have hp : Local P (base i x) := DJetTest.expr_local hx 0
  have hn : ∀ᶠ y in 𝓝 x, P (base i y) = C (jets 0 g y) := DJetTest.expr_near hS he hx
  have eq : B ∘ P =ᶠ[𝓝 (base i x)] G := by
    rw [← DJetTest.base_nhds hS hx]
    exact eventually_map.mpr ((hn.and eg).mono fun _ h => (congrArg B h.1).trans h.2.symm)
  rw [← eq.fderiv_eq] at hs
  obtain ⟨H,hH,hnorm⟩ := equations hS hh hc ht he hz hi
  rw [← hn.self_of_nhds] at hB hH hnorm
  have h0 := hB.1.self_of_nhds.mp (by rw [hn.self_of_nhds,C.left_inv hi];exact hz)
  have hl : Local H (P (base i x)) := hH.1
  have onto := Exhaustion.transfer_onto hp hB.2.1 h0 hB.2.2 hl hH.2
    ((hB.1.and hnorm).mono fun _ h => h.2.2.mp ∘ h.1.mpr) hs
  refine ⟨fun j => (i j).1,fun j => (hx j).1,H ∘ P,⟨hl.compose hp,onto⟩,?_⟩
  have hf : ∀ᶠ y in 𝓝 x, DJetTest.Fits i (g,y) :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually (DJetTest.fits_near hx)
  have t : Tendsto (base i) (𝓝 x) (𝓝 (base i x)) := (DJetTest.base_nhds hS hx).le
  filter_upwards [hn,hf,t.eventually (hp.atPoint.continuousAt.eventually hnorm)] with y hy hy' hm
  change H (P (base i y)) = _
  rw [hm.1,hy,C.left_inv ((DJetTest.fits_iff he).mp hy')]

theorem isolated {x : Fin 2 → M} {c : Fin 2 → Chart S} (hx : ∀ j, x j ∈ (c j).val.source)
    {D : Base n 2 → ℝ × Euclidean d} (hd : Regular D (coords c x))
    (dim : 1+d = 2*n) :
    ∀ᶠ y in 𝓝 x, D (coords c y) = 0 → y = x := by
  let L := (fderiv ℝ D (coords c x)).toLinearMap
  have hinj : Function.Injective L := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mpr hd.2
    simp [Base,Euclidean,ModelData.Euclidean,Module.finrank_prod,Module.finrank_pi_fintype,dim]
  obtain ⟨K,_,hk⟩ := L.injective_iff_antilipschitz.mp hinj
  have hl : Local D (coords c x) := hd.1
  have hne := eventually_nhdsWithin_iff.mp
    ((hl.atPoint.differentiableAt (by simp)).hasFDerivAt.eventually_ne (c := 0) ⟨K,hk⟩)
  have ht : Tendsto (coords c) (𝓝 x) (𝓝 (coords c x)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    exact (continuous_subtype_val.continuousAt.comp ((c j).val.continuousAt (hx j))).tendsto.comp
      (continuous_apply j).continuousAt
  have hm : ∀ᶠ y in 𝓝 x, ∀ j, y j ∈ (c j).val.source := by
    apply eventually_all.mpr
    intro j
    exact (continuous_apply j).continuousAt.eventually ((c j).val.open_source.eventually_mem (hx j))
  filter_upwards [ht.eventually hne,hm] with y hy hy'
  intro he
  have eq : coords c y = coords c x := by
    by_contra h
    exact hy h he
  exact funext fun j => chart_inj (c := c j) (hy' j) (hx j) (congrFun eq j)

theorem evaluate {D : Base n 2 → Fin 1 → ℝ × Euclidean d} {p : Base n 2}
    (hd : Regular D p) : Regular (fun y => D y 0) p := by
  let A : (Fin 1 → ℝ × Euclidean d) →L[ℝ] ℝ × Euclidean d := ContinuousLinearMap.proj 0
  have hl : Local D p := hd.1
  refine ⟨Local.compose (f := D) (g := ⇑A) (local_of_smooth A.contDiff) hl,?_⟩
  intro w
  obtain ⟨v,hv⟩ := hd.2 (fun _ => w)
  have eq := (hasFDerivAt_pi'.mp (hl.atPoint.differentiableAt (by simp)).hasFDerivAt 0).fderiv
  exact ⟨v,(DFunLike.congr_fun eq v).trans (congrFun hv 0)⟩

theorem general : generalType.{u} := by
  intro n a M _ S hS hn h hh hc T ht
  let := smoothTopology S T
  have hT := boundaryless T
  obtain ⟨t,_,_,_,_,_,e,_,he,_⟩ := DJetAtlas.atlasLaw S T hS hT 0
  have res (k : ℕ) : IsResidual (Multijet.transverseMaps e (locus S T h k)) := by
    have emb : Embedded e (locus S T h k) := fun z hz =>
      ⟨hz.1.1,fun i hi => ⟨_,jetTest hS hh hc ht he hz hi⟩⟩
    exact (C4_1.general hS hT (Nat.succ_pos k) e he _ emb).1
  obtain ⟨U,hu,eu⟩ := res 1
  obtain ⟨V,hv,ev⟩ := res 2
  let W (j : ℕ) := U j ∩ V j
  have hw (j) : IsOpen (W j) ∧ Dense (W j) :=
    ⟨(hu j).1.inter (hv j).1,(hu j).2.inter_of_isOpen_left (hv j).2 (hu j).1⟩
  refine ⟨⋂ j, W j,⟨W,hw,rfl⟩,(DBaire.completeTests S T hS hT).2 W
    (fun j => (hw j).1) (fun j => (hw j).2),?_⟩
  intro g hg
  constructor
  · intro x hx hp
    have h1 : g ∈ Multijet.transverseMaps e (locus S T h 1) := by
      rw [eu]
      exact mem_iInter.mpr fun j => (mem_iInter.mp hg j).1
    have hz : jets 0 g x ∈ locus S T h 1 := by
      apply (normal_iff (z := jets 0 g x) hx).mpr
      funext j
      rw [Fin.eq_zero j]
      exact hp
    obtain ⟨c,hc',D,hd,heq⟩ := transverseNormal hS hh hc ht he hz (h1 x hx hz)
    have eq : ∀ᶠ y in 𝓝 x, D (coords c y) 0 = pair h g.val y :=
      heq.mono fun y hy => congrFun hy 0
    have hi := isolated hc' (evaluate hd) (by omega)
    refine ⟨⟨c,hc',_,evaluate hd,eq⟩,?_⟩
    filter_upwards [hi,eq] with y hy hy' using fun h0 => hy (hy'.trans h0)
  intro x hx heq
  have h2 : g ∈ Multijet.transverseMaps e (locus S T h 2) := by
    rw [ev]
    exact mem_iInter.mpr fun j => (mem_iInter.mp hg j).2
  have hz : jets 0 g x ∈ locus S T h 2 :=
    ⟨⟨hx,fun j => (Prod.mk.inj (heq j)).1⟩,fun j => (Prod.mk.inj (heq j)).2⟩
  obtain ⟨c,_,D,hd,_⟩ := transverseNormal hS hh hc ht he hz (h2 x hx hz)
  have hl := LinearMap.finrank_le_finrank_of_surjective
    (f := (fderiv ℝ D (coords c x)).toLinearMap) hd.2
  simp [Base,Euclidean,ModelData.Euclidean,Module.finrank_prod,Module.finrank_pi_fintype] at hl
  omega

end
end JointTopology.HeightValues
