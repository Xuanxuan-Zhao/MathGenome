import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.DirectImageIsotopy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.DirectImageTubes
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Support
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_9

noncomputable section
open scoped unitInterval Topology
open IndexGeometry.GEO12 Topology Set Filter
namespace IndexGeometry.TOP05.DirectImageIsotopy
open IndexNormalSpec DirectImageSpec ProductSpec ThomIsoSpec GluingSpec Gluing BundleGroup
set_option maxHeartbeats 1800000

variable {Y Z : Type} [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
  [TopologicalSpace Z] [LocallyCompactSpace Z] [T2Space Z]

lemma reads_unique {P : Pair.{0}} {j : Y → P.space} {b b' : Kc Y ≃+ KU P 0}
    (hb : Reads P j b) (hb' : Reads P j b') : b = b' := by
  let := compactPair P.closed
  let := hausdorffPair P.closed
  obtain ⟨d,p,hd,hj,hp,he⟩ := hb
  obtain ⟨d',p',hd',hj',hp',he'⟩ := hb'
  have eq : d = d' := by
    ext x
    obtain ⟨z,rfl⟩ := d.symm.surjective x
    induction z using OnePoint.rec with
    | infty => rw [d.symm_apply_eq.mpr hd.symm,hd,hd']
    | coe y => rw [d.symm_apply_eq.mpr (hj y).symm,hj,hj']
  subst d'
  have ep := (pull (⟨d,d.continuous⟩ : C(Products.space P,OnePoint Y))).unique hp hp'
  subst p'
  apply AddEquiv.ext
  intro x
  exact Subtype.ext ((he x).trans (he' x).symm)

def Joined (k l : Y → Z) : Prop :=
  ∃ H : I → Y → Z, H 0 = k ∧ H 1 = l ∧
    IsOpenEmbedding (fun p : Y × I => (H p.2 p.1,p.2))

lemma extension_eq {P : Pair.{0}} {k l : Inside P → Z}
    {a b : KU P 0 →+ Kc Z} (ha : ExtendsByZero P k a)
    (hb : ExtendsByZero P l b) (h : Joined k l) : a = b := by
  let := compactPair P.closed
  let := hausdorffPair P.closed
  have hj : IsOpenEmbedding (Subtype.val : Inside P → P.space) :=
    P.closed.isOpen_compl.isOpenEmbedding_subtypeVal
  let : LocallyCompactSpace (Inside P) := hj.locallyCompactSpace
  obtain ⟨d,hd,hd'⟩ := Support.pairHomeo P.closed _ hj
    (by ext x; exact ⟨fun ⟨u,hu⟩ => hu ▸ u.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩)
  obtain ⟨H,rfl,rfl,hH⟩ := h
  let j : Inside P × I → OnePoint Z × I := fun p => (↑(H p.2 p.1),p.2)
  have ho : IsOpenEmbedding j :=
    (OnePoint.isOpenEmbedding_coe.prodMap IsOpenEmbedding.id).comp hH
  obtain ⟨c,hc,hoff⟩ := Support.collapseOpen j ho
  let π : OnePoint (Inside P × I) → OnePoint (Inside P) := OnePoint.map Prod.fst
  have hπ : Continuous π := OnePoint.continuous_map continuous_fst (by
    rw [coclosedCompact_eq_cocompact,coclosedCompact_eq_cocompact]
    exact (isProperMap_iff_tendsto_cocompact.mp isProperMap_fst_of_compactSpace).2)
  let G : C(OnePoint Z × I,Products.space P) :=
    ⟨d.symm ∘ π ∘ c,d.symm.continuous.comp (hπ.comp c.continuous)⟩
  have aux (t : I) (a : KU P 0 →+ Kc Z) (ha : ExtendsByZero P (H t) a) :
      ∃ p : BundleKSpec.K0 (Products.space P) →+ BundleKSpec.K0 (OnePoint Z), Pulls (G.comp (RelativeKSpec.endpoint (OnePoint Z) t)) p ∧ ∀ x : KU P 0, (a x).val = p x.val := by
    obtain ⟨f,p,hf,hf',hp,he⟩ := ha
    have ef : G.comp (RelativeKSpec.endpoint (OnePoint Z) t) = f := by
      ext z
      change d.symm (π (c (z,t))) = f z
      by_cases hz : z ∈ range (fun u => (↑(H t u) : OnePoint Z))
      · obtain ⟨u,rfl⟩ := hz
        rw [hf,← show j (u,t) = (↑(H t u),t) from rfl,hc]
        exact d.symm_apply_eq.mpr (hd' u).symm
      · rw [hf' z hz,hoff]
        · exact d.symm_apply_eq.mpr hd.symm
        rintro ⟨⟨u,s⟩,e⟩
        obtain rfl : s = t := congrArg Prod.snd e
        exact hz ⟨u,congrArg Prod.fst e⟩
    rw [ef]
    exact ⟨p,hp,he⟩
  obtain ⟨p,hp,ea⟩ := aux 0 a ha
  obtain ⟨q,hq,eb⟩ := aux 1 b hb
  have ep : p = q := by
    apply (pull (G.comp (RelativeKSpec.endpoint (OnePoint Z) 0))).unique hp
    intro E
    exact (hq E).trans (ends E G).symm
  subst q
  exact AddMonoidHom.ext fun x => Subtype.ext ((ea x).trans (eb x).symm)

variable {M : Manifold} {n : ℕ} {i j : M → V n} {C D' : TM M → EndV n}
  {g : RiemannianMetric M} [LocallyCompactSpace (Cot M g)] [T2Space (Cot M g)]
  {F : Family M g}

structure Replacement (T : Tube i C) (j : M → V n) (B : TM M → EndV n) where
  k : Inside (relative T.A) → Ambient n
  tube : IsOpenEmbedding k
  L : ∀ z, T.E.Fiber (T.j z) →ₗ[ℝ] Ambient n
  normal : ∀ z, Function.Bijective (fun v => shear j B z (L z v))
  complex : ∀ z v, shear j B z (L z (Complex.I • v)) = rot (shear j B z (L z v))
  expansion : ∃ H : C(I × Inside (relative T.A),Ambient n),
    ∀ z (v : T.E.Fiber (T.j z)) (u : Inside (relative T.A)), u.val.val = T.E.point (T.j z) v →
      H (0,u) = L z v ∧ ∀ (t : I) (w : Inside (relative T.A)),
        w.val.val = T.E.point (T.j z) ((t.val : ℂ) • v) →
        k w = di j z + t.val • H (t,u)

def Replacement.toTube {T : Tube i C} (R : Replacement T j D') : Tube j D' :=
  ⟨T.P,T.j,T.opened,T.image,T.E,T.g,T.A,R.k,R.tube,R.L,R.normal,R.complex,R.expansion⟩

theorem compare (hF : Formula F) (hi : Embedded i) (hj : Embedded j)
    (hC : Splitting i C) (hD : Splitting j D') (T : Tube i C)
    (R : Replacement T j D') (h : Joined T.k R.k) : F i hi = F j hj := by
  obtain ⟨t,e,r,m,ht,hm,hg,hi',hn,hd,ha⟩ := ThomIso.complexThom.2
  let B : Theory := ⟨t,e,r,m,ht,hm,hg,hi',hn,hd,ha⟩
  obtain ⟨d,b,a,ed,hb,ha,ef⟩ := hF i hi C hC T g B
  obtain ⟨d',b',a',ed',hb',ha',ef'⟩ := hF j hj D' hD R.toTube g B
  have eq : d = d' := Homeomorph.ext fun z => (ed z).trans (ed' z).symm
  subst d'
  have eb : b = b' := reads_unique hb hb'
  have ea : a = a' := extension_eq ha ha' h
  subst b'
  subst a'
  exact AddMonoidHom.ext fun x => (ef x).trans (ef' x).symm

def Nearby (i j : M → V n) : Prop :=
  ∃ C B, Splitting i C ∧ Splitting j B ∧ ∃ (T : Tube i C) (R : Replacement T j B),
    Joined T.k R.k

theorem of_local (hF : Formula F)
    (localTubes : ∀ {n : ℕ} (f : I → M → V n), (∀ t, Embedded (f t)) →
      Continuous (fun p : I × TM M => di (f p.1) p.2) →
      ∀ t, ∀ᶠ s in 𝓝 t, Nearby (f t) (f s)) : Isotopy F := by
  intro n f hf h
  suffices IsLocallyConstant (fun t => F (f t) (hf t)) from
    this.apply_eq_of_preconnectedSpace 0 1
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  filter_upwards [localTubes f hf h t] with s hs
  obtain ⟨_,_,hC,hB,T,R,hR⟩ := hs
  exact (compare hF (hf t) (hf s) hC hB T R hR).symm

open scoped Manifold ContDiff
open DirectImageTubes IndexNormal

def back (hi : Embedded i) (x : M) : V n →ₗ[ℝ] Tangent M x :=
  (LinearEquiv.ofInjective (D i x) (hi.2.1 x)).symm.toLinearMap.comp
    ((tan i x).starProjection.toLinearMap.codRestrict _ (tan i x).starProjection_apply_mem)

lemma back_eq (hi : Embedded i) (x : M) (w : V n) :
    D i x (back hi x w) = (tan i x).starProjection w :=
  congrArg Subtype.val ((LinearEquiv.ofInjective (D i x) (hi.2.1 x)).apply_symm_apply
    ⟨_,(tan i x).starProjection_apply_mem w⟩)

def move (hi : Embedded i) (j : M → V n) (x : M) : EndV n :=
  ContinuousLinearMap.id ℝ _ + ((D j x - D i x).comp (back hi x)).toContinuousLinearMap

lemma move_apply (hi : Embedded i) (j : M → V n) (x : M) (w : V n) :
    move hi j x w = w + (D j x (back hi x w) - D i x (back hi x w)) := rfl

lemma move_normal (hi : Embedded i) (j : M → V n) (x : M) {w : V n} (hw : w ∈ perp i x) :
    move hi j x w = w := by
  have hz : back hi x w = 0 := hi.2.1 x (by
    rw [back_eq,map_zero]; exact (tan i x).starProjection_apply_eq_zero_iff.mpr hw)
  rw [move_apply,hz,map_zero,map_zero,sub_zero,add_zero]

lemma move_tan (hi : Embedded i) (j : M → V n) (x : M) (v : Tangent M x) :
    move hi j x (D i x v) = D j x v := by
  have he : back hi x (D i x v) = v :=
    hi.2.1 x ((back_eq hi x _).trans (Submodule.starProjection_eq_self_iff.mpr ⟨v,rfl⟩))
  rw [move_apply,he]; abel

lemma move_smooth (hi : Embedded i) (hj : Embedded j) :
    ContMDiff M.model 𝓘(ℝ, EndV n) ∞ (move hi j) := by
  intro x
  obtain ⟨B,hB⟩ := localLeft hi x
  have hx : x ∈ (chartTM x).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have h := (contMDiffAt_const (c := ContinuousLinearMap.id ℝ (V n))).add
    (((smoothA hj x x hx).sub (smoothA hi x x hx)).clm_comp
      (hB.self_of_nhds.1.clm_comp (projection_smooth hi x)))
  apply h.congr_of_eventuallyEq
  filter_upwards [hB,(chartTM x).open_baseSet.mem_nhds hx] with y hy hye
  ext w : 1
  let v := (chartTM x).continuousLinearMapAt ℝ y (back hi y w)
  have hv : (chartTM x).symmL ℝ y v = back hi y w :=
    (chartTM x).symmL_continuousLinearMapAt hye _
  have hw : (tan i y).starProjection w = A i x y v := by
    change _ = D i y ((chartTM x).symmL ℝ y v)
    rw [hv,back_eq]
  rw [move_apply]
  change _ = w + (A j x y (B y ((tan i y).starProjection w)) - A i x y (B y ((tan i y).starProjection w)))
  rw [hw,hy.2]
  change _ = w + (D j y ((chartTM x).symmL ℝ y v) - D i y ((chartTM x).symmL ℝ y v))
  rw [hv]

lemma move_cont (hc : Closed M) (hi : Embedded i) (f : I → M → V n)
    (h : Continuous (fun p : I × TM M => di (f p.1) p.2)) :
    Continuous (fun p : I × M => move hi (f p.1) p.2) := by
  apply continuous_clm_apply.mpr
  intro w
  have hz : Continuous (fun x : M => (⟨x,back hi x w⟩ : TM M)) := by
    apply (closedEmbedding hc hi).isEmbedding.continuous_iff.mpr
    exact (hi.1.continuous.prodMk ((projection_cont hi).clm_apply continuous_const)).congr
      fun x => Prod.ext rfl (back_eq hi x w).symm
  exact continuous_const.add ((h.snd.comp (continuous_fst.prodMk (hz.comp continuous_snd))).sub
    ((smooth_di hi).continuous.snd.comp (hz.comp continuous_snd)))

def blend (A : EndV n) (t : I) : EndV n :=
  ContinuousLinearMap.id ℝ _ + t.val • (A - ContinuousLinearMap.id ℝ _)

lemma uniform_move (hc : Closed M) (f : I → M → V n) (hf : ∀ t, Embedded (f t))
    (h : Continuous (fun p : I × TM M => di (f p.1) p.2)) (t : I) :
    ∀ᶠ s in 𝓝 t, ∀ x u, (blend (move (hf t) (f s) x) u).IsInvertible := by
  let := hc.1
  let b := fun p : I × M × I => blend (move (hf t) (f p.1) p.2.1) p.2.2
  have cb : Continuous b := continuous_const.add (continuous_snd.snd.subtype_val.smul
    (((move_cont hc (hf t) f h).comp (continuous_fst.prodMk continuous_snd.fst)).sub continuous_const))
  have hsub : ({t} : Set I) ×ˢ (univ : Set (M × I)) ⊆ {p | (b p).IsInvertible} := by
    rintro ⟨s,x,u⟩ ⟨hs,_⟩
    obtain rfl : s = t := hs
    have he : move (hf s) (f s) x = ContinuousLinearMap.id ℝ _ := by
      ext w : 1
      rw [move_apply,sub_self,add_zero]; rfl
    change (blend (move (hf s) (f s) x) u).IsInvertible
    rw [he,blend,sub_self,smul_zero,add_zero]
    exact ⟨ContinuousLinearEquiv.refl _ _,rfl⟩
  obtain ⟨U,W,ho,_,hu,hw,hs⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage cb) hsub
  filter_upwards [ho.mem_nhds (hu (mem_singleton _))] with s hsu x u
  exact hs (a := (s,x,u)) ⟨hsu,hw (mem_univ _)⟩

lemma move_id (hi : Embedded i) (x : M) : move hi i x = ContinuousLinearMap.id ℝ _ := by
  ext w : 1
  rw [move_apply,sub_self,add_zero]; rfl

lemma adapted (hc : Closed M) (hi : Embedded i) (hj : Embedded j)
    (hinv : ∀ x, (move hi j x).IsInvertible) :
    ∃ C, Splitting j C ∧ ∀ z w, w ∈ perp i z.1 → C z w = 0 := by
  obtain ⟨B,hB⟩ := splittingExists j hc hj
  let P := fun x => (move hi j x).comp ((tan i x).starProjection.comp (move hi j x).inverse)
  have hp : ContMDiff M.model 𝓘(ℝ,EndV n) ∞ P := by
    intro x
    have hm := move_smooth hi hj x
    exact hm.clm_comp ((projection_smooth hi x).clm_comp
      (((hinv x).contDiffAt_map_inverse (n := ∞)).contMDiffAt.comp x hm))
  refine ⟨fun z => (B z).comp (P z.1),⟨hB.1.clm_comp
    (hp.comp (Bundle.contMDiff_proj (TangentSpace M.model : M → Type))),?_⟩,?_⟩
  · intro z a b
    rw [hB.2]
    apply and_congr_right
    rintro ⟨v,rfl⟩
    have he := (hinv z.1).inverse_apply_eq.mpr (move_tan hi j z.1 v).symm
    simp only [P,ContinuousLinearMap.comp_apply,he,
      Submodule.starProjection_eq_self_iff.mpr (show D i z.1 v ∈ tan i z.1 from ⟨v,rfl⟩),
      move_tan]
  · intro z w hw
    have he := (hinv z.1).inverse_apply_eq.mpr (move_normal hi j z.1 hw).symm
    simp only [P,ContinuousLinearMap.comp_apply,he,
      (tan i z.1).starProjection_apply_eq_zero_iff.mpr hw,map_zero]

lemma transverse (hi : Embedded i) (x : M) (h : (move hi j x).IsInvertible) :
    IsCompl (tan j x) (perp i x) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro _ ⟨v,rfl⟩ hw
    have e : D i x v = D j x v :=
      ((h.inverse_apply_eq.mpr (move_tan hi j x v).symm).symm.trans
        (h.inverse_apply_eq.mpr (move_normal hi j x hw).symm))
    exact Submodule.disjoint_def.mp (tan i x).isCompl_orthogonal.disjoint
      _ ⟨v,e⟩ hw
  · rw [codisjoint_iff]
    apply top_unique
    intro w _
    let y := (move hi j x).inverse w
    let a := (tan i x).starProjection y
    have hy : w = move hi j x y := h.inverse_apply_eq.mp rfl
    have hb : y - a ∈ perp i x := Submodule.sub_starProjection_mem_orthogonal _
    obtain ⟨v,hv⟩ : a ∈ tan i x := (tan i x).starProjection_apply_mem y
    refine Submodule.mem_sup.mpr ⟨_,⟨v,rfl⟩,_,hb,?_⟩
    calc
      D j x v + (y - a) = move hi j x a + move hi j x (y - a) := by
        rw [move_normal hi j _ hb,← hv,move_tan]
      _ = w := by rw [← map_add,add_sub_cancel,← hy]


def shifted (i j : M → V n) (p : TotalN i) := di j p.val.1 + p.val.2

lemma place_eq (h : ∀ z w, w ∈ perp i z.1 → C z w = 0) (p : TotalN i) :
    place C p = shifted i i p := by
  change di i p.val.1 + (p.val.2.1,p.val.2.2 + (perp i p.val.1.1).starProjection
    (C p.val.1 p.val.2.1)) = _
  rw [h _ _ p.property.1,map_zero,add_zero]; rfl

section
variable {hc : Closed M} {hi : Embedded i} {R : Realization i (diskFoot hc hi)}
  {m : R.bundle.Metric} (A : Data (diskPair hc hi) R.bundle m) (S : Gauge (TotalN i))

lemma near_of_shift (hj : Embedded j) (hinv : ∀ x, (move hi j x).IsInvertible)
    (h0 : IsOpenEmbedding (shifted i i ∘ rawTube A S))
    (h1 : IsOpenEmbedding (shifted i j ∘ rawTube A S))
    (h : Joined (shifted i i ∘ rawTube A S) (shifted i j ∘ rawTube A S)) :
    Nearby i j := by
  obtain ⟨C,hC,hc0⟩ := adapted hc hi hi (fun x => by
    rw [move_id]; exact ⟨ContinuousLinearEquiv.refl _ _,rfl⟩)
  obtain ⟨B,hB,hb0⟩ := adapted hc hi hj hinv
  have ep : place (i := i) C = shifted i i := funext (place_eq hc0)
  have ht : IsOpenEmbedding (place C ∘ rawTube A S) := ep.symm ▸ h0
  let T := makeTube A S hC ht
  let L := fun z => readFiber R (diskIncl hc hi z)
  let e := fun x => ((tan j x).quotientEquivOfIsCompl _ (transverse hi x (hinv x))).symm
  have he (z : TM M) (v : R.bundle.Fiber (diskIncl hc hi z)) :
      shear j B z (L z v) =
        ((e z.1).prodCongr (e z.1)) (readEquiv R (diskIncl hc hi z) v) := by
    unfold shear
    dsimp only
    rw [hb0 z _ (read_mem R _ v).1,sub_zero]; rfl
  have hn (z : TM M) : Function.Bijective (fun v => shear j B z (L z v)) := by
    simp_rw [he]
    exact ((e z.1).prodCongr (e z.1)).bijective.comp (readEquiv R _).bijective
  have hl (z : TM M) (v : R.bundle.Fiber (diskIncl hc hi z)) :
      shear j B z (L z (Complex.I • v)) = rot (shear j B z (L z v)) := by
    rw [he,he,read_rot]
    exact Prod.ext (map_neg (e z.1) _) rfl
  refine ⟨C,B,hC,hB,T,⟨_,h1,L,hn,hl,?_⟩,?_⟩
  · refine ⟨⟨fun p => (expanded A S p.1 p.2).val.2,
      (continuous_subtype_val.comp (expanded_cont A S)).snd⟩,?_⟩
    intro z v u hu
    change Inside (relative A) at u
    constructor
    · change (expanded A S 0 u).val.2 = _
      rw [expanded_zero,read_point A u z v hu]; rfl
    intro t w hw
    have he' : rawTube A S w = t.val • expanded A S t u :=
      Gauge.expansion _ _ t (normalHomeo A u) (normalHomeo A w)
        (read_scaled A z v u w t hu hw)
    change di j (rawTube A S w).val.1 + (rawTube A S w).val.2 = _
    rw [he']
    change di j (expanded A S t u).val.1 + t.val • (expanded A S t u).val.2 = _
    rw [expanded_base,read_point A u z v hu]; rfl
  · change Joined (place C ∘ rawTube A S) (shifted i j ∘ rawTube A S)
    rwa [ep]
end

lemma slice_open {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {H : I → X → Y} (h : IsOpenEmbedding (fun p : X × I => (H p.2 p.1,p.2))) (t : I) :
    IsOpenEmbedding (H t) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (h.continuous.fst.comp (continuous_id.prodMk continuous_const))
    (fun x y e => congrArg Prod.fst (h.injective (a₁ := (x,t)) (a₂ := (y,t)) (Prod.ext e rfl))) ?_
  intro U hU
  have ho := (h.isOpenMap _ (hU.preimage continuous_fst)).preimage
    (continuous_id.prodMk (continuous_const (y := t)))
  convert ho using 1
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(x,t),hx,rfl⟩
  · rintro ⟨⟨x,s⟩,hx,e⟩
    obtain rfl : s = t := congrArg Prod.snd e
    exact ⟨x,hx,congrArg Prod.fst e⟩


def exchange (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    ((X × Y) × I) ≃ₜ ((X × I) × Y) where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def actVertical {X : Type} [TopologicalSpace X] (A : X → EndV n)
    (ha : Continuous A) (hinv : ∀ x, (A x).IsInvertible) : X × V n ≃ₜ X × V n where
  toFun p := (p.1,A p.1 p.2)
  invFun p := (p.1,(A p.1).inverse p.2)
  left_inv p := Prod.ext rfl ((hinv _).inverse_apply_eq.mpr rfl)
  right_inv p := Prod.ext rfl ((hinv _).inverse_apply_eq.mp rfl).symm
  continuous_toFun := continuous_fst.prodMk ((ha.comp continuous_fst).clm_apply continuous_snd)
  continuous_invFun := by
    have hc : Continuous (fun x => (A x).inverse) := continuous_iff_continuousAt.mpr fun x =>
      ((hinv x).contDiffAt_map_inverse (n := ∞)).continuousAt.comp ha.continuousAt
    exact continuous_fst.prodMk ((hc.comp continuous_fst).clm_apply continuous_snd)

def baseFamily (i : M → V n) (r : ℝ) (f : I → M → V n)
    (p : BaseDomain i r × I) : V n × I :=
  (f p.2 p.1.val.1 + p.1.val.2,p.2)

lemma block_open {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
    {l : X → W × V n} (hl : IsOpenEmbedding l) {b : W × I → V n × I}
    (ht : IsOpenEmbedding b) {A : W × I → EndV n} (ca : Continuous A)
    (hinv : ∀ p, (A p).IsInvertible) :
    IsOpenEmbedding (fun p : X × I =>
      (( (b ((l p.1).1,p.2)).1,A ((l p.1).1,p.2) (l p.1).2),(b ((l p.1).1,p.2)).2)) :=
  (exchange (V n) (V n)).symm.isOpenEmbedding.comp
    ((ht.prodMap IsOpenEmbedding.id).comp ((actVertical A ca hinv).isOpenEmbedding.comp
      ((exchange W (V n)).isOpenEmbedding.comp (hl.prodMap (IsOpenEmbedding.id (X := I))))))

set_option maxHeartbeats 300000 in
lemma block_eq (hi : Embedded i) (j : M → V n) (q : TotalN i)
    (h : ∀ z w, w ∈ perp i z.1 → C z w = 0) :
    (j q.val.1.1 + q.val.2.1,move hi j q.val.1.1 (place C q).2) = shifted i j q := by
  rw [place_eq h]
  change (_,move hi j q.val.1.1 (D i q.val.1.1 q.val.1.2 + q.val.2.2)) = _
  rw [map_add,move_tan,move_normal hi _ _ q.property.2]
  rfl

set_option maxHeartbeats 300000 in
lemma separate_open (hc : Closed M) (hi : Embedded i) (hC : Splitting i C)
    {r : ℝ} {X : Type} [TopologicalSpace X] {k : X → TotalN i}
    (hk : IsOpenEmbedding k) (hr : ∀ x, ‖(k x).val.2.1‖ < r) :
    IsOpenEmbedding (fun x => (⟨((k x).val.1.1,(k x).val.2.1),(k x).property.1,hr x⟩,
      (place C (k x)).2) : X → BaseDomain i r × V n) := by
  let a : BaseDomain i r → normalSet i := fun p => ⟨p.val,p.property.1⟩
  have ha : IsEmbedding a := .of_comp (continuous_subtype_val.subtype_mk _)
    continuous_subtype_val IsEmbedding.subtypeVal
  exact open_of_embedding_comp _ (ha.prodMap IsEmbedding.id)
    ((separateHomeo hc hi hC).isOpenEmbedding.comp hk)

attribute [local irreducible] move
set_option maxHeartbeats 400000 in
theorem cylinder_open (hc : Closed M) (hi : Embedded i)
    (f : I → M → V n) (h : Continuous (fun p : I × TM M => di (f p.1) p.2))
    (hinv : ∀ t x, (move hi (f t) x).IsInvertible) {r : ℝ}
    (ht : IsOpenEmbedding (baseFamily i r f))
    {X : Type} [TopologicalSpace X] {k : X → TotalN i}
    (hk : IsOpenEmbedding k) (hr : ∀ x, ‖(k x).val.2.1‖ < r) :
    IsOpenEmbedding (fun p : X × I => (shifted i (f p.2) (k p.1),p.2)) := by
  obtain ⟨C,hC,hc0⟩ := adapted hc hi hi (fun x => by
    rw [move_id]; exact ⟨ContinuousLinearEquiv.refl _ _,rfl⟩)
  let l : X → BaseDomain i r × V n := fun x =>
    (⟨((k x).val.1.1,(k x).val.2.1),(k x).property.1,hr x⟩,(place C (k x)).2)
  have hl : IsOpenEmbedding l := separate_open hc hi hC hk hr
  let A := fun p : BaseDomain i r × I => move hi (f p.2) p.1.val.1
  have ca : Continuous A := by
    let u : BaseDomain i r × I → I × M := fun p => (p.2,p.1.val.1)
    have cu : Continuous u := continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst).fst
    exact (move_cont hc hi f h).comp cu
  have ho := block_open hl ht ca (fun p => hinv p.2 p.1.val.1)
  have eq : (fun p : X × I => (((baseFamily i r f ((l p.1).1,p.2)).1,A ((l p.1).1,p.2) (l p.1).2),(baseFamily i r f ((l p.1).1,p.2)).2)) = (fun p => (shifted i (f p.2) (k p.1),p.2)) := funext fun p => Prod.ext (block_eq hi (f p.2) (k p.1) hc0) rfl
  exact (congrArg IsOpenEmbedding eq).mp ho

theorem near_of_base (hc : Closed M) (hi : Embedded i)
    (f : I → M → V n) (h : Continuous (fun p : I × TM M => di (f p.1) p.2))
    (h0 : f 0 = i) (hj : Embedded (f 1))
    (hinv : ∀ t x, (move hi (f t) x).IsInvertible) {r : ℝ} (hr : 0 < r)
    (ht : IsOpenEmbedding (baseFamily i r f)) : Nearby i (f 1) := by
  let S := smallGauge i hr
  let R := realize hi (diskFoot hc hi)
  let : T2Space (diskPair hc hi).space := (diskPair hc hi).haus
  let : CompactSpace (diskPair hc hi).space := (diskPair hc hi).compact
  obtain ⟨_,m,_⟩ := Complement.compact R.bundle
  obtain ⟨c,t,b,⟨d⟩,_⟩ := Koszul.bundle R.bundle m
  let A : Data (diskPair hc hi) R.bundle m := ⟨c,t,b,d⟩
  let H := fun t => shifted i (f t) ∘ rawTube A S
  have ho : IsOpenEmbedding (fun p : Inside (relative A) × I => (H p.2 p.1,p.2)) := by
    apply cylinder_open hc hi f h hinv ht (raw_open A S)
    intro x
    let p := Gauge.homeo (hermGauge R m) S (normalHomeo A x)
    exact (norm_fst_le p.val.val.2).trans_lt (small_lt hr p)
  have he : H 0 = shifted i i ∘ rawTube A S := by unfold H; rw [h0]
  exact near_of_shift A S hj (hinv 1) (he ▸ slice_open (H := H) ho 0)
    (slice_open (H := H) ho 1) ⟨H,he,rfl,ho⟩


open scoped NNReal
open Metric

def CoversAt {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (p : X) : Prop :=
  ∀ U ∈ 𝓝 p, f '' U ∈ 𝓝 (f p)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma family_inverse (f : I → E → E) (t : I) (a : E)
    (hd : ∀ᶠ p in 𝓝 (t,a), DifferentiableAt ℝ (f p.1) p.2 ∧
      ContinuousAt (fun s => f s p.2) p.1)
    (hc : ContinuousAt (fun p : I × E => fderiv ℝ (f p.1) p.2) (t,a))
    (hi : (fderiv ℝ (f t) a).IsInvertible) :
    let g := fun p : I × E => (p.1,f p.1 p.2)
    ∃ U ∈ 𝓝 (t,a), InjOn g U ∧ ∀ p ∈ U, CoversAt g p := by
  intro g
  obtain ⟨L,hL⟩ := hi
  rcases L.subsingleton_or_nnnorm_symm_pos with hE|hN
  · have eq : g = id := funext fun p => Prod.ext rfl (hE.elim _ _)
    rw [eq]
    exact ⟨univ,univ_mem,injOn_id _,fun _ _ U hU => by simpa using hU⟩
  let N := ‖(L.symm : E →L[ℝ] E)‖₊
  obtain ⟨c,hc0,hcl⟩ := exists_between (inv_pos.mpr (show 0 < N from hN))
  have near : ∀ᶠ p in 𝓝 (t,a), ‖fderiv ℝ (f p.1) p.2 - L.toContinuousLinearMap‖ ≤ (c : ℝ) := by
    have h := hc.preimage_mem_nhds (ball_mem_nhds _ (show 0 < (c : ℝ) from hc0))
    filter_upwards [h] with p hp
    rw [← dist_eq_norm,hL]
    exact le_of_lt hp
  obtain ⟨S,hs,U,hu,hsub⟩ := mem_nhds_prod_iff.mp (hd.and near)
  obtain ⟨r,hr,hru⟩ := Metric.mem_nhds_iff.mp hu
  let V := ball a r
  have app (s : I) (h : s ∈ interior S) :
      ApproximatesLinearOn (f s) L.toContinuousLinearMap V c := by
    intro x hx y hy
    exact (convex_ball a r).norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz => (hsub (show (s,z) ∈ S ×ˢ U from ⟨interior_subset h,hru hz⟩)).1.1)
      (fun z hz => (hsub (show (s,z) ∈ S ×ˢ U from ⟨interior_subset h,hru hz⟩)).2) hy hx
  refine ⟨interior S ×ˢ V,prod_mem_nhds (interior_mem_nhds.mpr hs) (ball_mem_nhds _ hr),?_,?_⟩
  · rintro ⟨s,x⟩ hx ⟨u,y⟩ hy e
    obtain rfl : s = u := congrArg Prod.fst e
    exact Prod.ext rfl ((app s hx.1).injOn (.inr hcl) hx.2 hy.2 (congrArg Prod.snd e))
  rintro ⟨s,x⟩ hx W hw
  obtain ⟨T,hT,B,hB,hsb⟩ := mem_nhds_prod_iff.mp hw
  obtain ⟨ε,hε,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hB (isOpen_ball.mem_nhds hx.2))
  have pos : 0 < ((N : ℝ)⁻¹ - c) * ε :=
    mul_pos (sub_pos.mpr (by exact_mod_cast hcl)) hε
  have cf : ContinuousAt (fun u => f u x) s :=
    (hsub (show (s,x) ∈ S ×ˢ U from ⟨interior_subset hx.1,hru hx.2⟩)).1.2
  have hdist : ∀ᶠ p in 𝓝 (s,f s x), dist p.2 (f p.1 x) < ((N : ℝ)⁻¹ - c) * ε :=
    (show ContinuousAt (fun p : I × E => dist p.2 (f p.1 x)) (s,f s x) from continuousAt_snd.dist (cf.comp (f := (Prod.fst : I × E → I)) (x := (s,f s x)) continuousAt_fst)).eventually (gt_mem_nhds (by simpa using pos))
  filter_upwards [hdist,continuousAt_fst.preimage_mem_nhds
    (inter_mem hT (isOpen_interior.mem_nhds hx.1))] with p hp ht
  obtain ⟨z,hz,ez⟩ := (app p.1 ht.2).surjOn_closedBall_of_nonlinearRightInverse
    L.toNonlinearRightInverse hε.le (he.trans inter_subset_right) (show p.2 ∈
      closedBall (f p.1 x) (((N : ℝ)⁻¹ - c) * ε) from hp.le)
  exact ⟨(p.1,z),hsb ⟨ht.1,(he hz).1⟩,Prod.ext rfl ez⟩
end

section
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

lemma augmented_inverse (f : I → E → G) (b : E → G →L[ℝ] E) (t : I) (a : E)
    (hb : ContDiffAt ℝ ∞ b a)
    (hf : ∀ᶠ x in 𝓝 a, (∀ s, DifferentiableAt ℝ (f s) x) ∧ Continuous (fun s => f s x))
    (hc : ContinuousAt (fun p : I × E => fderiv ℝ (f p.1) p.2) (t,a))
    (hin : ∀ v, b a (fderiv ℝ (f t) a v) = 0 → v = 0) :
    let g := fun p : I × E × G => (p.1,augmented (f p.1) b p.2)
    ∃ U ∈ 𝓝 (t,a,(0 : G)), InjOn g U ∧ ∀ p ∈ U, CoversAt g p := by
  let B := fun p : E × G => b p.1 p.2
  let z := (a,(0 : G))
  have hB : ContDiffAt ℝ ∞ B z := (hb.comp z contDiffAt_fst).clm_apply contDiffAt_snd
  have H : ∀ᶠ p in 𝓝 z, DifferentiableAt ℝ B p ∧
      (∀ s, DifferentiableAt ℝ (f s) p.1) ∧ Continuous (fun s => f s p.1) :=
    ((hB.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp) |>.mono
      fun _ hp => hp.differentiableAt (by simp)).and ((show ContinuousAt Prod.fst z from continuousAt_fst).eventually hf)
  let L := fun p : I × E × G => (fderiv ℝ B p.2).prod
    (((fderiv ℝ (f p.1) p.2.1).comp (ContinuousLinearMap.fst ℝ E G)) + ContinuousLinearMap.snd ℝ E G)
  have der : ∀ᶠ p in 𝓝 (t,z), HasFDerivAt (augmented (f p.1) b) (L p) p.2 ∧
      ContinuousAt (fun s => augmented (f s) b p.2) p.1 := by
    filter_upwards [continuousAt_snd.eventually H] with p hp
    exact ⟨hp.1.hasFDerivAt.prodMk (((hp.2.1 p.1).hasFDerivAt.comp p.2
      (hasFDerivAt_fst (𝕜 := ℝ))).add (hasFDerivAt_snd (𝕜 := ℝ))),
      continuousAt_const.prodMk (hp.2.2.continuousAt.add continuousAt_const)⟩
  apply family_inverse (fun s => augmented (f s) b) t z
  · exact der.mono fun p hp => ⟨hp.1.differentiableAt,hp.2⟩
  · have cl : ContinuousAt L (t,z) := by
      apply continuousAt_clm_apply.mpr
      intro v
      exact (((hB.continuousAt_fderiv (by simp)).comp (f := Prod.snd) (x := (t,z)) continuousAt_snd).clm_apply
        continuousAt_const).prodMk (((hc.comp (f := fun p : I × E × G => (p.1,p.2.1)) (x := (t,z)) (continuousAt_fst.prodMk continuousAt_snd.fst)).clm_apply
          continuousAt_const).add continuousAt_const)
    exact cl.congr (der.mono fun p hp => hp.1.fderiv.symm)
  · rw [der.self_of_nhds.1.fderiv]
    have db : fderiv ℝ B z = (b a).comp (ContinuousLinearMap.snd ℝ E G) := by
      have hb' := (hb.differentiableAt (by simp)).hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ))
      have hd : HasFDerivAt B ((b a).comp (ContinuousLinearMap.snd ℝ E G)) z := by
        simpa only [z,map_zero,add_zero] using! hb'.clm_apply (hasFDerivAt_snd (𝕜 := ℝ))
      exact hd.fderiv
    have inj : Function.Injective (L (t,z)) := by
      apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨u,v⟩ e
      have e1 : fderiv ℝ B z (u,v) = 0 := congrArg Prod.fst e
      rw [db] at e1
      change b a v = 0 at e1
      have e2 : fderiv ℝ (f t) a u + v = 0 := congrArg Prod.snd e
      have hu := hin u (by simpa [map_add,e1] using congrArg (b a) e2)
      subst u
      rw [map_zero,zero_add] at e2
      subst v
      rfl
    exact ⟨(LinearEquiv.ofBijective (L (t,z)).toLinearMap
      ⟨inj,LinearMap.surjective_of_injective inj⟩).toContinuousLinearEquiv,rfl⟩
end

variable (f : I → M → V n)

lemma cont_family (h : Continuous (fun p : I × TM M => di (f p.1) p.2)) :
    Continuous (fun p : I × M => f p.1 p.2) := by
  have hz : Continuous (fun x : M => (⟨x,0⟩ : TM M)) :=
    Bundle.Trivialization.continuous_zeroSection ℝ
  exact h.fst.comp (continuous_fst.prodMk (hz.comp continuous_snd))

set_option maxHeartbeats 350000 in
lemma chart_inverse (hc : Closed M) (hf : ∀ t, Embedded (f t))
    (h : Continuous (fun p : I × TM M => di (f p.1) p.2)) (t : I) (x : M)
    (B : M → V n →L[ℝ] IndexNormal.E M)
    (hB : ContMDiffAt M.model 𝓘(ℝ,V n →L[ℝ] IndexNormal.E M) ∞ B x)
    (hker : ∀ v, B x v = 0 ↔ v ∈ perp (f t) x) :
    let c := extChartAt M.model x
    let g := fun p : I × IndexNormal.E M × V n =>
      (p.1,augmented (f p.1 ∘ c.symm) (B ∘ c.symm) p.2)
    ∃ U ∈ 𝓝 (t,c x,(0 : V n)), InjOn g U ∧ ∀ p ∈ U, CoversAt g p := by
  intro c g
  let : BoundarylessManifold M.model M := ModelWithCorners.Boundaryless.of_boundary_eq_empty hc.2
  have ct : c.target ∈ 𝓝 (c x) := mem_interior_iff_mem_nhds.mp
    (M.model.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint)
  have cs (y : IndexNormal.E M) (hy : y ∈ interior c.target) :
      MDifferentiableAt 𝓘(ℝ,IndexNormal.E M) M.model c.symm y :=
    ((contMDiffOn_extChartAt_symm («I» := M.model) (n := ∞) x).contMDiffAt
      (mem_interior_iff_mem_nhds.mp hy)).mdifferentiableAt (by simp)
  have df (s : I) (y : IndexNormal.E M) (hy : y ∈ interior c.target) :=
    (hf s).1.mdifferentiable (by simp) (c.symm y) |>.comp y (cs y hy)
  refine augmented_inverse (fun s => f s ∘ c.symm) (B ∘ c.symm) t (c x) (inChart hc hB) ?_ ?_ ?_
  · filter_upwards [interior_mem_nhds.mpr ct] with y hy
    exact ⟨fun s => mdifferentiableAt_iff_differentiableAt.mp (df s y hy),
      (cont_family f h).comp (continuous_id.prodMk continuous_const)⟩
  · have cm : ContinuousAt (fun p : I × IndexNormal.E M => move (hf t) (f p.1) (c.symm p.2)) (t,c x) :=
      by
        let u : I × IndexNormal.E M → I × M := fun p => (p.1,c.symm p.2)
        have cu : ContinuousAt u (t,c x) := continuousAt_fst.prodMk
          ((show ContinuousAt c.symm (c x) from continuousAt_extChartAt_symm x).comp (f := Prod.snd) (x := (t,c x)) continuousAt_snd)
        exact (move_cont hc (hf t) f h).continuousAt.comp (f := u) (x := (t,c x)) cu
    have cd := (inChart hc ((hf t).1 x)).continuousAt_fderiv (by simp)
    apply (cm.clm_comp (cd.comp (f := Prod.snd) (x := (t,c x)) continuousAt_snd)).congr
    filter_upwards [continuousAt_snd.preimage_mem_nhds (interior_mem_nhds.mpr ct)] with p hp
    ext w : 1
    change move (hf t) (f p.1) (c.symm p.2) (fderiv ℝ (f t ∘ c.symm) p.2 w) =
      fderiv ℝ (f p.1 ∘ c.symm) p.2 w
    have chain (s : I) : fderiv ℝ (f s ∘ c.symm) p.2 w = D (f s) (c.symm p.2)
        (mfderiv 𝓘(ℝ,IndexNormal.E M) M.model c.symm p.2 w) := by
      have he := mfderiv_comp p.2 ((hf s).1.mdifferentiable (by simp) (c.symm p.2)) (cs p.2 hp)
      rw [mfderiv_eq_fderiv] at he
      exact DFunLike.congr_fun he w
    rw [chain,chain,move_tan]
  · intro v hv
    have hl : c.symm (c x) = x := c.left_inv (mem_extChartAt_source _)
    rw [Function.comp_apply,hl,derChart hc (hf t),hker] at hv
    have hz : D (f t) x v = 0 :=
      Submodule.disjoint_def.mp (tan (f t) x).isCompl_orthogonal.disjoint _ ⟨v,rfl⟩ hv
    exact (hf t).2.1 x (hz.trans (map_zero _).symm)

def addFamily (p : I × M × V n) : I × V n := (p.1,f p.1 p.2.1 + p.2.2)

def goodAt (i : M → V n) (p : I × M × V n) : Prop :=
  ∀ W ∈ 𝓝 p, addFamily f '' (W ∩ Prod.snd ⁻¹' normalSet i) ∈ 𝓝 (addFamily f p)

lemma local_family (hc : Closed M) (hf : ∀ t, Embedded (f t))
    (h : Continuous (fun p : I × TM M => di (f p.1) p.2)) (t : I) (x : M) :
    ∃ U ∈ 𝓝 (t,x,(0 : V n)), InjOn (addFamily f) (U ∩ Prod.snd ⁻¹' normalSet (f t)) ∧
      ∀ p ∈ U ∩ Prod.snd ⁻¹' normalSet (f t), goodAt f (f t) p := by
  obtain ⟨B,hB,hker⟩ := normalEquation (hf t) x
  obtain ⟨U,hu,hin,ho⟩ := chart_inverse f hc hf h t x B hB hker.self_of_nhds
  let c := extChartAt M.model x
  let a := fun p : I × M × V n => (p.1,c p.2.1,p.2.2)
  let d := fun p : I × IndexNormal.E M × V n => (p.1,c.symm p.2.1,p.2.2)
  let g := fun p : I × IndexNormal.E M × V n =>
    (p.1,augmented (f p.1 ∘ c.symm) (B ∘ c.symm) p.2)
  let l := fun y : I × V n => (y.1,(0 : IndexNormal.E M),y.2)
  have cl : Continuous l := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have ca : ContinuousAt a (t,x,0) := continuousAt_fst.prodMk
    (((show ContinuousAt c x from continuousAt_extChartAt x).comp continuousAt_snd.fst).prodMk
      continuousAt_snd.snd)
  have cd : ContinuousAt d (t,c x,0) := continuousAt_fst.prodMk
    (((show ContinuousAt c.symm (c x) from continuousAt_extChartAt_symm x).comp (f := fun p : I × IndexNormal.E M × V n => p.2.1) (x := (t,c x,0))
      continuousAt_snd.fst).prodMk continuousAt_snd.snd)
  have hl : c.symm (c x) = x := c.left_inv (mem_extChartAt_source _)
  let : BoundarylessManifold M.model M := ModelWithCorners.Boundaryless.of_boundary_eq_empty hc.2
  have ct : c.target ∈ 𝓝 (c x) := mem_interior_iff_mem_nhds.mp
    (M.model.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint)
  let V' := {p : I × IndexNormal.E M × V n | ContinuousAt d p ∧
    ∀ v, B (c.symm p.2.1) v = 0 ↔ v ∈ perp (f t) (c.symm p.2.1)}
  have hv : V' ∈ 𝓝 (t,c x,0) := by
    have hk : ∀ᶠ y in 𝓝 (d (t,c x,0)).2.1, ∀ v, B y v = 0 ↔ v ∈ perp (f t) y := by
      simpa only [d,hl] using hker
    filter_upwards [cd.snd.fst.eventually hk,continuousAt_snd.fst.preimage_mem_nhds ct] with p hp ht
    exact ⟨continuousAt_fst.prodMk (((continuousAt_extChartAt_symm'' ht).comp (f := fun p : I × IndexNormal.E M × V n => p.2.1) (x := p)
      continuousAt_snd.fst).prodMk continuousAt_snd.snd),hp⟩
  let W := a ⁻¹' (U ∩ interior V') ∩ {p | p.2.1 ∈ c.source}
  have hW : W ∈ 𝓝 (t,x,0) := inter_mem (ca.preimage_mem_nhds
    (inter_mem hu (interior_mem_nhds.mpr hv))) (continuousAt_snd.fst.preimage_mem_nhds
      (extChartAt_source_mem_nhds («I» := M.model) x))
  have left (p) (hp : p ∈ W) : d (a p) = p :=
    Prod.ext rfl (Prod.ext (c.left_inv hp.2) rfl)
  have eq (p) (hp : p ∈ W ∩ Prod.snd ⁻¹' normalSet (f t)) :
      g (a p) = l (addFamily f p) := by
    have hk := (interior_subset hp.1.1.2).2
    change ∀ v, B (c.symm (c p.2.1)) v = 0 ↔ v ∈ perp (f t) (c.symm (c p.2.1)) at hk
    rw [c.left_inv hp.1.2] at hk
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change B (c.symm (c p.2.1)) p.2.2 = 0
      rw [c.left_inv hp.1.2]; exact (hk _).mpr hp.2
    · change f p.1 (c.symm (c p.2.1)) + p.2.2 = _
      rw [c.left_inv hp.1.2]; rfl
  refine ⟨W,hW,?_,?_⟩
  · intro p hp q hq e
    have he := hin hp.1.1.1 hq.1.1.1 ((eq p hp).trans ((congrArg l e).trans (eq q hq).symm))
    exact (left p hp.1).symm.trans ((congrArg d he).trans (left q hq.1))
  intro p hp T ht
  have ht' : T ∈ 𝓝 (d (a p)) := by rwa [left p hp.1]
  have H := ho (a p) hp.1.1.1 _ (inter_mem (mem_interior_iff_mem_nhds.mp hp.1.1.2)
    ((interior_subset hp.1.1.2).1.preimage_mem_nhds ht'))
  change g '' _ ∈ 𝓝 (g (a p)) at H
  rw [eq p hp] at H
  refine mem_of_superset (cl.continuousAt.preimage_mem_nhds H) ?_
  rintro y ⟨q,⟨hq,hqt⟩,e⟩
  exact ⟨d q,⟨hqt,(hq.2 _).mp (congrArg (fun z => z.2.1) e)⟩,
    Prod.ext (congrArg (fun z : I × IndexNormal.E M × V n => z.1) e) (congrArg (fun z : I × IndexNormal.E M × V n => z.2.2) e)⟩

lemma family_uniform (hc : Closed M) (hf : ∀ t, Embedded (f t))
    (h : Continuous (fun p : I × TM M => di (f p.1) p.2)) (t : I) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ s in 𝓝 t,
      ∀ p q : BaseDomain (f t) r,
        baseAdd (f s) p.val = baseAdd (f s) q.val →
        p = q ∧ goodAt f (f t) (s,p.val) := by
  let := hc.1
  let a := fun z : (M × M) × I × Ambient n => (z.2.1,z.1.1,z.2.2.1)
  let b := fun z : (M × M) × I × Ambient n => (z.2.1,z.1.2,z.2.2.2)
  have ca : Continuous a := by unfold a; fun_prop
  have cb : Continuous b := by unfold b; fun_prop
  let S := {z | (a z).2 ∈ normalSet (f t) → (b z).2 ∈ normalSet (f t) →
    addFamily f (a z) = addFamily f (b z) → a z = b z ∧ goodAt f (f t) (a z)}
  have hs : (univ : Set (M × M)) ×ˢ ({(t,0)} : Set (I × Ambient n)) ⊆ interior S := by
    rintro ⟨⟨x,y⟩,w⟩ ⟨_,hw⟩
    obtain rfl : w = (t,0) := hw
    apply mem_interior_iff_mem_nhds.mpr
    by_cases he : x = y
    · subst y
      obtain ⟨U,hu,hj,ho⟩ := local_family f hc hf h t x
      filter_upwards [ca.continuousAt.preimage_mem_nhds hu,cb.continuousAt.preimage_mem_nhds hu]
        with z ha hb h1 h2 h3
      exact ⟨hj ⟨ha,h1⟩ ⟨hb,h2⟩ h3,ho _ ⟨ha,h1⟩⟩
    · have hn : addFamily f (t,x,0) ≠ addFamily f (t,y,0) := by
        simpa [addFamily] using (hf t).2.2.injective.ne he
      have c : Continuous (addFamily f) := continuous_fst.prodMk
        (((cont_family f h).comp (continuous_fst.prodMk continuous_snd.fst)).add continuous_snd.snd)
      filter_upwards [(isOpen_ne_fun (c.comp ca) (c.comp cb)).mem_nhds hn] with z hz _ _ heq
      exact False.elim (hz heq)
  obtain ⟨U,W,_,ho,hu,hw,sub⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    isOpen_interior hs
  obtain ⟨T,ht,L,hl,hsub⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds (hw (mem_singleton _)))
  obtain ⟨r,hr,hlr⟩ := Metric.mem_nhds_iff.mp hl
  refine ⟨r,hr,?_⟩
  filter_upwards [ht] with s hst p q e
  have hw' : (s,p.val.2,q.val.2) ∈ W := by
    refine hsub ⟨hst,hlr ?_⟩
    rw [Metric.mem_ball,dist_zero_right]
    exact max_lt p.property.2 q.property.2
  have hh : ((p.val.1,q.val.1),s,p.val.2,q.val.2) ∈ S :=
    interior_subset (sub ⟨hu (mem_univ _),hw'⟩)
  have ht' := hh p.property.1 q.property.1 (Prod.ext rfl e)
  exact ⟨Subtype.ext (congrArg Prod.snd ht'.1),ht'.2⟩
lemma reparam_open (h : Continuous (fun p : I × TM M => di (f p.1) p.2))
    {r : ℝ} (γ : I → I) (hγ : Continuous γ)
    (hg : ∀ u, ∀ p q : BaseDomain i r,
        baseAdd (f (γ u)) p.val = baseAdd (f (γ u)) q.val →
        p = q ∧ goodAt f i (γ u,p.val)) :
    IsOpenEmbedding (baseFamily i r (f ∘ γ)) := by
  have c : Continuous (baseFamily i r (f ∘ γ)) := by
    have cv : Continuous (fun p : BaseDomain i r × I => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    exact (((cont_family f h).comp ((hγ.comp continuous_snd).prodMk cv.fst)).add cv.snd).prodMk
      continuous_snd
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap c ?_ ?_
  · rintro ⟨p,u⟩ ⟨q,v⟩ e
    obtain rfl : u = v := congrArg Prod.snd e
    exact Prod.ext (hg u p q (congrArg Prod.fst e)).1 rfl
  intro S hS
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨⟨p,u⟩,hp,rfl⟩
  obtain ⟨T,hT,U,hU,sub⟩ := mem_nhds_prod_iff.mp (hS.mem_nhds hp)
  obtain ⟨W,hW,hsub⟩ := (mem_nhds_subtype _ _ _).mp hT
  have hn : W ∩ {z : M × V n | ‖z.2‖ < r} ∈ 𝓝 p.val := inter_mem hW
    ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds p.property.2)
  have ha := (hg u p p rfl).2 _ (prod_mem_nhds univ_mem hn)
  let a := fun y : V n × I => (γ y.2,y.1)
  have ca : Continuous a := (hγ.comp continuous_snd).prodMk continuous_fst
  filter_upwards [ca.continuousAt.preimage_mem_nhds ha,continuousAt_snd.preimage_mem_nhds hU]
    with y hy hyu
  obtain ⟨⟨s,q⟩,⟨⟨_,hw,hr⟩,hnq⟩,he⟩ := hy
  obtain rfl : s = γ y.2 := congrArg Prod.fst he
  let v : BaseDomain i r := ⟨q,hnq,hr⟩
  exact ⟨(v,y.2),sub ⟨hsub hw,hyu⟩,Prod.ext (congrArg Prod.snd he) rfl⟩

lemma local_tubes (hc : Closed M) (hf : ∀ t, Embedded (f t))
    (h : Continuous (fun p : I × TM M => di (f p.1) p.2)) (t : I) :
    ∀ᶠ s in 𝓝 t, Nearby (f t) (f s) := by
  obtain ⟨r,hr,hg⟩ := family_uniform f hc hf h t
  have inv : ∀ᶠ s in 𝓝 t, ∀ x, (move (hf t) (f s) x).IsInvertible := by
    filter_upwards [uniform_move hc f hf h t] with s hs x
    simpa [blend] using hs x 1
  let : LocallyPathConnectedSpace (↥I) := (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).locallyPathConnectedSpace
  filter_upwards [pathComponentIn_mem_nhds (hg.and inv)] with s hs
  obtain ⟨γ,hγ⟩ := hs
  have h0 : (f ∘ γ) 0 = f t := congrArg f γ.source
  have h1 : (f ∘ γ) 1 = f s := congrArg f γ.target
  have hd : Continuous (fun p : I × TM M => di ((f ∘ γ) p.1) p.2) :=
    h.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)
  have ho := reparam_open f h γ γ.continuous (i := f t) (r := r) (fun u => (hγ u).1)
  exact h1 ▸ near_of_base hc (hf t) (f ∘ γ) hd h0 (hf _) (fun u => (hγ u).2) hr ho

theorem result : DirectImageIsotopySpec.result := by
  intro M hc g _ _ F hF
  exact of_local hF (fun f => local_tubes f hc)

end IndexGeometry.TOP05.DirectImageIsotopy
