import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSurfaceModels
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace JointTopology.SurfaceModels
open Topology Real
open scoped ContDiff

open Filter

private structure Raw {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Set E) (p : F → E) (a : E → F) : Prop where
  mem : ∀ u, p u ∈ S
  smooth : ContDiff ℝ ∞ p
  left : ∀ u, a (p u) = u
  coord : ∀ u, ContDiffAt ℝ ∞ a (p u)
  right : ∀ u, ∀ᶠ x in 𝓝 (p u), x ∈ S → p (a x) = x

private theorem stereo {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : E ≃L[ℝ] ℝ × F)
    (S : Set E) (hs : ∀ x, x ∈ S ↔ (e x).1 ^ 2 + ‖(e x).2‖ ^ 2 = 1)
    (x : E) (hx : x ∈ S) :
    ∃ (p : F → E) (a : E → F), Raw S p a ∧ p (a x) = x := by
  obtain ⟨s, hsq, hnx⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ 1 + s * (e x).1 ≠ 0 := by
    by_cases h : (e x).1 = -1
    · exact ⟨-1, by norm_num, by rw [h]; norm_num⟩
    exact ⟨1, by norm_num, by intro he; apply h; linarith⟩
  let d : F → ℝ := fun u => 2 / (1 + ‖u‖ ^ 2)
  let b : E → ℝ := fun y => 1 + s * (e y).1
  let p : F → E := fun u => e.symm (s * (d u - 1), d u • u)
  let a : E → F := fun y => (b y)⁻¹ • (e y).2
  have pos (u : F) : 0 < d u := by unfold d; positivity
  have ep (u : F) : e (p u) = (s * (d u - 1), d u • u) := e.apply_symm_apply _
  have bp (u : F) : b (p u) = d u := by
    unfold b
    rw [ep, ← mul_assoc, ← sq, hsq]
    simp
  have db : ContDiff ℝ ∞ b := contDiff_const.add (contDiff_const.mul (contDiff_fst.comp e.contDiff))
  have dd : ContDiff ℝ ∞ d := contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ))
    (fun u => by positivity)
  have right (y : E) (hy : y ∈ S) (hn : b y ≠ 0) : p (a y) = y := by
    have h := (hs y).mp hy
    have hb : b y ^ 2 + ‖(e y).2‖ ^ 2 = 2 * b y := by
      unfold b
      nlinarith [congrArg (fun t => t * (e y).1 ^ 2) hsq]
    have da : d (a y) = b y := by
      unfold d a
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow]
      apply (div_eq_iff (by positivity : 1 + (b y ^ 2)⁻¹ * ‖(e y).2‖ ^ 2 ≠ 0)).mpr
      field_simp
      nlinarith
    apply e.injective
    rw [ep, da]
    apply Prod.ext
    · change s * (1 + s * (e y).1 - 1) = _
      rw [add_sub_cancel_left, ← mul_assoc, ← sq, hsq, one_mul]
    · exact smul_inv_smul₀ hn _
  refine ⟨p,a,⟨?_, e.symm.contDiff.comp ((contDiff_const.mul (dd.sub contDiff_const)).prodMk
    (dd.smul contDiff_id)), ?_, ?_, ?_⟩, right x hx hnx⟩
  · intro u
    rw [hs, ep]
    change (s * (d u - 1)) ^ 2 + ‖d u • u‖ ^ 2 = 1
    rw [mul_pow, hsq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hd : d u * (1 + ‖u‖ ^ 2) = 2 := div_mul_cancel₀ _ (by positivity)
    nlinarith [congrArg (fun t => d u * t) hd]
  · intro u
    unfold a
    rw [bp, ep]
    exact inv_smul_smul₀ (pos u).ne' _
  · intro u
    exact (db.contDiffAt.inv (by rw [bp]; exact (pos u).ne')).smul
      (contDiff_snd.comp e.contDiff).contDiffAt
  · intro u
    filter_upwards [db.continuous.continuousAt.eventually_ne (show b (p u) ≠ 0 by
      rw [bp]; exact (pos u).ne')] with y hy
    exact fun h => right y h hy

private def Covered {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set E) :=
  ∀ x : S, ∃ p : Plane → S, Patch p ∧ x ∈ Set.range p

private theorem patchOfRaw {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {p : Plane → E} {a : E → Plane} (h : Raw S p a) (x : S)
    (hx : p (a x) = x) : ∃ q : Plane → S, Patch q ∧ x ∈ Set.range q := by
  let q : Plane → S := fun u => ⟨p u,h.mem u⟩
  refine ⟨q, ⟨.of_continuous_injective_isOpenMap (h.smooth.continuous.subtype_mk _) ?_ ?_,
    h.smooth, a, h.left, h.coord⟩, a x, Subtype.ext hx⟩
  · exact Function.LeftInverse.injective (f := q) (g := fun y : S => a y.val) h.left
  intro U hu
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨u,huu,rfl⟩
  have ht : Tendsto (fun y : S => y.val) (𝓝 (q u)) (𝓝 (p u)) :=
    continuous_subtype_val.continuousAt
  have ha := (h.coord u).continuousAt.tendsto.comp ht
  filter_upwards [ht.eventually (h.right u), ha (hu.mem_nhds (h.left u |>.symm ▸ huu))]
    with y hy hyu
  exact ⟨a y, hyu, Subtype.ext (hy y.property)⟩

private theorem sphereCover : Covered sphere := by
  intro x
  obtain ⟨p,a,h,hx⟩ := stereo (ContinuousLinearEquiv.refl ℝ Space3) sphere
    (fun _ => Iff.rfl) x.val x.property
  let e := Complex.equivRealProdCLM
  refine patchOfRaw (p := p ∘ e.symm) (a := e ∘ a) ⟨fun _ => h.mem _,
    h.smooth.comp e.symm.contDiff, ?_, fun u => e.contDiff.contDiffAt.comp _ (h.coord _),
    ?_⟩ x ?_
  · intro u
    simp [h.left,e]
  · intro u
    filter_upwards [h.right (e.symm u)] with y hy
    simpa using hy
  · simpa using hx

private theorem torusCover : Covered torus := by
  intro x
  have circ (z : ℂ) : z ∈ {w : ℂ | ‖w‖ = 1} ↔
      (Complex.equivRealProdCLM z).1 ^ 2 + ‖(Complex.equivRealProdCLM z).2‖ ^ 2 = 1 := by
    change ‖z‖ = 1 ↔ z.re ^ 2 + ‖z.im‖ ^ 2 = 1
    rw [Real.norm_eq_abs, sq_abs]
    have hz := Complex.sq_norm z
    rw [Complex.normSq_apply] at hz
    constructor <;> intro h <;> nlinarith [norm_nonneg z]
  obtain ⟨p,a,h,hx⟩ := stereo Complex.equivRealProdCLM _ circ x.val.1 x.property.1
  obtain ⟨q,b,k,kx⟩ := stereo Complex.equivRealProdCLM _ circ x.val.2 x.property.2
  refine patchOfRaw (S := torus) (p := fun u => (p u.1, q u.2)) (a := fun y : Space4 => (a y.1,b y.2))
    ⟨fun _ => ⟨h.mem _,k.mem _⟩, (h.smooth.comp contDiff_fst).prodMk (k.smooth.comp contDiff_snd),
      fun _ => Prod.ext (h.left _) (k.left _), ?_, ?_⟩ x (Prod.ext hx kx)
  · intro u
    exact ((h.coord u.1).comp (f := Prod.fst) _ contDiffAt_fst).prodMk ((k.coord u.2).comp (f := Prod.snd) _ contDiffAt_snd)
  · intro u
    filter_upwards [continuousAt_fst.eventually (h.right (u.1)),
      continuousAt_snd.eventually (k.right (u.2))] with y hy ky
    exact fun hy' => Prod.ext (hy hy'.1) (ky hy'.2)

private def Deck {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (r : S → S → Prop) :=
  ∀ x y, Quot.mk r x = Quot.mk r y →
    ∃ (t : S → S) (T : E → E), ContDiff ℝ ∞ T ∧ (∀ z, (t z).val = T z) ∧
      t x = y ∧ ∀ z, Quot.mk r (t z) = Quot.mk r z

private theorem atlas {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {r : S → S → Prop} {f : E → Space4} {g : Quot r → Space4}
    (cover : Covered S) (loc : IsLocalHomeomorph (Quot.mk r)) (deck : Deck r)
    (hg : ∀ x, g (Quot.mk r x) = f x)
    (hf : ContDiff ℝ ∞ f)
    (hd : ∀ (c : ℝ → E) (v : E), (∀ t, c t ∈ S) → HasDerivAt c v 0 →
      HasDerivAt (f ∘ c) 0 0 → v = 0) : SurfaceAtlas S r g := by
  refine ⟨cover, ?_, ?_⟩
  · rintro p ⟨hp,H,a,ha,da⟩
    refine ⟨loc.comp hp.isLocalHomeomorph, ?_⟩
    let P : Plane → E := fun u => (p u).val
    have eq : g ∘ Quot.mk r ∘ p = f ∘ P := funext fun u => hg _
    rw [eq]
    have df : ContDiff ℝ ∞ (f ∘ P) := hf.comp H
    refine ⟨df, fun u => ?_⟩
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    let l : ℝ → Plane := fun t => t • v + u
    have l0 : l 0 = u := by simp [l]
    have dl : HasDerivAt l v 0 := by
      simpa [l] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).add_const u
    have dv := (df.differentiable (by simp) (l 0)).hasFDerivAt.comp_hasDerivAt 0 dl
    rw [l0,hv] at dv
    have dc := (H.differentiable (by simp) (l 0)).hasFDerivAt.comp_hasDerivAt 0 dl
    have z := hd (P ∘ l) _ (fun t => (p _).property) dc dv
    have d := ((da (l 0)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 dc
    rw [z,map_zero] at d
    exact dl.unique (d.congr_of_eventuallyEq (Eventually.of_forall fun t => (ha (l t)).symm))
  rintro p q ⟨_,hp,_⟩ ⟨hq,_,a,ha,da⟩ u v e
  obtain ⟨t,T,hT,ht,et,qt⟩ := deck _ _ e
  let b := t ∘ p
  have hb : ContDiff ℝ ∞ (fun w => (b w).val) := by
    rw [show (fun w => (b w).val) = T ∘ (fun w => (p w).val) from funext fun w => ht _]
    exact hT.comp hp
  have eb : b u = q v := et
  have cb : Continuous b := hb.continuous.subtype_mk _
  refine ⟨fun w => a (b w), ContDiffAt.comp _ ?_ hb.contDiffAt, by simp only [eb,ha], ?_⟩
  · rw [eb]; exact da v
  filter_upwards [cb.continuousAt.preimage_mem_nhds (hq.isOpen_range.mem_nhds
    (show b u ∈ Set.range q from ⟨v,eb.symm⟩))] with w hw
  obtain ⟨z,hz⟩ := (show b w ∈ Set.range q from hw)
  rw [← hz, ha, hz]
  exact qt _


private def Sheets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (r : S → S → Prop) := IsLocalHomeomorph (Quot.mk r) ∧ Deck r

private theorem trivialSheets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) : Sheets (S := S) Eq := by
  let a : Quot (@Eq S) → S := Quot.lift id (fun _ _ h => h)
  have inj : Function.Injective (Quot.mk (@Eq S)) := fun _ _ h => congrArg a h
  constructor
  · apply IsOpenEmbedding.isLocalHomeomorph
    refine .of_continuous_injective_isOpenMap isQuotientMap_quot_mk.continuous inj ?_
    intro U hU
    rw [← isQuotientMap_quot_mk.isCoinducing.isOpen_preimage, Set.preimage_image_eq _ inj]
    exact hU
  · exact fun _ _ h => ⟨id,id,contDiff_id,fun _ => rfl,inj h,fun _ => rfl⟩

private theorem descend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {r : S → S → Prop} {f : E → Space4} (hs : IsCompact S) (cov : Covered S) (sh : Sheets r)
    (hf : ContDiff ℝ ∞ f)
    (hd : ∀ (c : ℝ → E) (v : E), (∀ t, c t ∈ S) → HasDerivAt c v 0 →
      HasDerivAt (f ∘ c) 0 0 → v = 0)
    (he : ∀ x y : S, f x = f y ↔ r x y) : Embedded S r f := by
  let _ := isCompact_iff_compactSpace.mp hs
  let g : Quot r → Space4 := Quot.lift (fun x : S => f x) (fun x y => (he x y).mpr)
  have hc : Continuous g := isQuotientMap_quot_mk.continuous_iff.mpr
    (hf.continuous.comp continuous_subtype_val)
  refine ⟨hf, hd, he, inferInstance, g, (hc.isClosedEmbedding ?_).isEmbedding, fun _ => rfl,
    atlas cov sh.1 sh.2 (fun _ => rfl) hf hd⟩
  intro x y
  induction x using Quot.inductionOn with
  | _ x =>
    induction y using Quot.inductionOn with
    | _ y => exact fun h => Quot.sound ((he x y).mp h)

private theorem compactSphere : IsCompact sphere := by
  apply (isCompact_closedBall (0 : Space3) 1).of_isClosed_subset
  · exact isClosed_eq (by fun_prop : Continuous (fun p : Space3 => p.1 ^ 2 + ‖p.2‖ ^ 2))
      continuous_const
  intro x hx
  change x.1 ^ 2 + ‖x.2‖ ^ 2 = 1 at hx
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
  exact max_le (abs_le.mpr ⟨by nlinarith [sq_nonneg ‖x.2‖], by nlinarith [sq_nonneg ‖x.2‖]⟩)
    (by nlinarith [sq_nonneg x.1])

private theorem compactTorus : IsCompact torus := by
  have h : IsCompact {z : ℂ | ‖z‖ = 1} := by
    simpa [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : ℂ) 1
  exact h.prod h

private theorem first {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℝ → E × F} {v : E × F}
    (h : HasDerivAt c v 0) : HasDerivAt (fun t => (c t).1) v.1 0 :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt 0 h

private theorem second {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℝ → E × F} {v : E × F}
    (h : HasDerivAt c v 0) : HasDerivAt (fun t => (c t).2) v.2 0 :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt 0 h

theorem sphereEmbedding : sphereType := by
  apply descend compactSphere sphereCover (trivialSheets _)
  · exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd
  · intro c v _ h d
    have a : (v.1 : ℂ) = 0 := (first h).ofReal_comp.unique (first d)
    have b := second d
    exact Prod.ext (Complex.ofReal_eq_zero.mp a) ((second h).unique b)
  · intro x y
    simp [Prod.ext_iff, Subtype.ext_iff]

theorem torusEmbedding : torusType := by
  apply descend compactTorus torusCover (trivialSheets _) contDiff_id
  · exact fun _ _ _ h d => h.unique d
  · exact fun _ _ => Subtype.ext_iff.symm

private theorem projectFiber (x y : sphere) : project x = project y ↔ anti x y := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    have hx : x.val.1 ^ 2 + ‖x.val.2‖ ^ 2 = 1 := x.property
    have hy : y.val.1 ^ 2 + ‖y.val.2‖ ^ 2 = 1 := y.property
    by_cases hz : y.val.2 = 0
    · have hw : x.val.2 = 0 := by simpa [hz] using b
      rw [hw] at hx
      rw [hz] at hy
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show x.val.1 ^ 2 = y.val.1 ^ 2 by linarith) with e|e
      · exact Or.inl (Subtype.ext (Prod.ext e (hw.trans hz.symm)))
      · exact Or.inr (Prod.ext e (by simp [hw,hz]))
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp b with e|e
    · rw [e] at a
      exact Or.inl (Subtype.ext (Prod.ext (Complex.ofReal_injective (mul_right_cancel₀ hz a)) e))
    · rw [e, mul_neg, neg_eq_iff_eq_neg, ← neg_mul, ← Complex.ofReal_neg] at a
      exact Or.inr (Prod.ext (Complex.ofReal_injective (mul_right_cancel₀ hz a)) e)
  · rintro (rfl|h)
    · rfl
    · simp [project,h]

private theorem localQuotient {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {r : S → S → Prop} {f : E → Space4} (he : ∀ x y : S, f x = f y ↔ r x y)
    (τ : S → S) (T : E → E) (hT : ContDiff ℝ ∞ T) (htv : ∀ x, (τ x).val = T x) (free : ∀ x, x ≠ τ x)
    (rel : ∀ x y, r x y ↔ x = y ∨ x = τ y) : Sheets r := by
  have ht : Continuous τ := by
    apply continuous_induced_rng.mpr
    rw [show Subtype.val ∘ τ = T ∘ (fun x : S => x.val) from funext htv]
    exact hT.continuous.comp continuous_subtype_val
  let g : Quot r → Space4 := Quot.lift (fun x : S => f x) (fun x y => (he x y).mpr)
  have hg (x : S) : g (Quot.mk r x) = f x := rfl
  have eq : ∀ x y, Quot.mk r x = Quot.mk r y ↔ x = y ∨ x = τ y := by
    intro x y
    rw [← rel]
    exact ⟨fun e => (he x y).mp (by rw [← hg, ← hg, e]), Quot.sound⟩
  constructor
  case right =>
    intro x y h
    rcases (eq y x).mp h.symm with e|e
    · exact ⟨id,id,contDiff_id,fun _ => rfl,e.symm,fun _ => rfl⟩
    · exact ⟨τ,T,hT,htv,e.symm,fun z => (eq _ _).mpr (Or.inr rfl)⟩
  have op : IsOpenMap (Quot.mk r) := by
    intro s hs
    rw [← isQuotientMap_quot_mk.isCoinducing.isOpen_preimage]
    have e : Quot.mk r ⁻¹' (Quot.mk r '' s) = s ∪ τ ⁻¹' s := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, eq, Set.mem_union]
      grind
    rw [e]
    exact hs.union (hs.preimage ht)
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun x => ?_
  obtain ⟨U,V,hu,hv,hxu,hxv,dis⟩ := t2_separation (free x)
  let W := U ∩ τ ⁻¹' V
  have hw : IsOpen W := hu.inter (hv.preimage ht)
  refine ⟨W, hw.mem_nhds ⟨hxu,hxv⟩, .of_continuous_injective_isOpenMap
    (isQuotientMap_quot_mk.continuous.comp continuous_subtype_val) ?_
    (op.comp hw.isOpenMap_subtype_val)⟩
  intro a b e
  rcases (eq a b).mp e with hab|hab
  · exact Subtype.ext hab
  · exact (Set.disjoint_left.mp dis a.property.1 (hab.symm ▸ (show τ b ∈ V from b.property.2))).elim

private theorem projectEmbedded (sh : Sheets anti) : Embedded sphere anti project := by
  refine descend compactSphere sphereCover sh ?_ ?_ projectFiber
  · exact ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_snd).prodMk
      (contDiff_snd.pow 2)
  intro c v hc h d
  have a := first d
  have b := second d
  have A : (v.1 : ℂ) * (c 0).2 + ((c 0).1 : ℂ) * v.2 = 0 :=
    ((first h).ofReal_comp.mul (second h)).unique a
  have B : (↑(2 : ℕ) : ℂ) * (c 0).2 ^ (2 - 1 : ℕ) * v.2 = 0 :=
    ((second h).pow 2).unique b
  by_cases hz : (c 0).2 = 0
  · have hs : (c 0).1 ^ 2 + ‖(c 0).2‖ ^ 2 = 1 := hc 0
    have hn : (c 0).1 ≠ 0 := by intro e; simp [e,hz] at hs
    have hv : v.2 = 0 := by simpa [hz, hn] using A
    have k : HasDerivAt (fun t => (c t).1 ^ 2 + ‖(c t).2‖ ^ 2) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hc)
    have T := (((first h).pow 2).add (second h).norm_sq).unique k
    exact Prod.ext (by simpa [hv, hn] using T) hv
  · have hv : v.2 = 0 := by simpa [hz] using B
    exact Prod.ext (by simpa [hv,hz] using A) hv

theorem projectiveEmbedding : projectiveType := by
  let τ : sphere → sphere := fun x => ⟨-x.val, by
    change (-x.val.1) ^ 2 + ‖-x.val.2‖ ^ 2 = 1
    rw [neg_sq, norm_neg]
    exact x.property⟩
  suffices sh : Sheets anti from ⟨projectEmbedded sh, sh.1⟩
  refine localQuotient projectFiber τ Neg.neg contDiff_id.neg (fun _ => rfl) ?_ (fun x y => or_congr_right ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
  intro x h
  have e : x.val = -x.val := congrArg Subtype.val h
  have z : x.val = 0 := Prod.ext (CharZero.eq_neg_self_iff.mp (congrArg Prod.fst e))
    (CharZero.eq_neg_self_iff.mp (congrArg Prod.snd e))
  have hx : x.val.1 ^ 2 + ‖x.val.2‖ ^ 2 = 1 := x.property
  simp [z] at hx

private theorem radiusPos {p : Space4} (hp : p ∈ torus) : 0 < 2 + p.2.re := by
  have h := (abs_le.mp ((Complex.abs_re_le_norm p.2).trans_eq hp.2)).1
  linarith

private theorem radius {p : Space4} (hp : p ∈ torus) : ‖(klein p).1‖ = 2 + p.2.re := by
  change ‖(2 + (p.2.re : ℂ)) * p.1 ^ 2‖ = _
  rw [norm_mul, norm_pow, hp.1, one_pow, mul_one]
  simpa using (show ‖((2 + p.2.re : ℝ) : ℂ)‖ = 2 + p.2.re by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (radiusPos hp)])

private theorem nz {p : Space4} (hp : p ∈ torus) : p.1 ≠ 0 :=
  norm_ne_zero_iff.mp (hp.1.trans_ne one_ne_zero)

private theorem radiusNZ {p : Space4} (hp : p ∈ torus) : 2 + (p.2.re : ℂ) ≠ 0 := by
  exact_mod_cast (radiusPos hp).ne'

private theorem kleinFiber (x y : torus) : klein x = klein y ↔ flip x y := by
  constructor
  · intro h
    have hr : x.val.2.re = y.val.2.re := add_left_cancel
      ((radius x.property).symm.trans (by rw [h, radius y.property]))
    obtain ⟨a,b⟩ := Prod.mk.inj h
    rw [hr] at a
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ (radiusNZ y.property) a) with e|e
    · rw [e] at b
      exact Or.inl (Subtype.ext (Prod.ext e (Complex.ext hr
        (Complex.ofReal_injective (mul_right_cancel₀ (nz y.property) b)))))
    · rw [e, mul_neg, neg_eq_iff_eq_neg, ← neg_mul, ← Complex.ofReal_neg] at b
      exact Or.inr (Prod.ext e (Complex.ext hr
        (Complex.ofReal_injective (mul_right_cancel₀ (nz y.property) b))))
  · rintro (rfl|h)
    · rfl
    · simp [klein,h]

private theorem kleinEmbedded (sh : Sheets flip) : Embedded torus flip klein := by
  refine descend compactTorus torusCover sh ?_ ?_ kleinFiber
  · have R : ContDiff ℝ ∞ (fun p : Space4 => (p.2.re : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_snd)
    have I : ContDiff ℝ ∞ (fun p : Space4 => (p.2.im : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp contDiff_snd)
    exact ((contDiff_const.add R).mul (contDiff_fst.pow 2)).prodMk (I.mul contDiff_fst)
  intro c v hc h d
  have R : HasDerivAt (fun t => (c t).2.re) v.2.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (second h)
  have I : HasDerivAt (fun t => (c t).2.im) v.2.im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (second h)
  have a := first d
  have b := second d
  have k : HasDerivAt (fun t => (2 + (c t).2.re) ^ 2) 0 0 := by
    have K := a.norm_sq
    simp only [Prod.fst_zero, inner_zero_right, mul_zero] at K
    exact K.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
      congrArg (· ^ 2) (radius (hc t)).symm)
  have T := ((R.const_add 2).pow 2).unique k
  have hr : v.2.re = 0 := by simpa [(radiusPos (hc 0)).ne'] using T
  have A := ((R.ofReal_comp.const_add 2).mul ((first h).pow 2)).unique a
  have B := (I.ofReal_comp.mul (first h)).unique b
  have hv : v.1 = 0 := by simpa [hr, nz (hc 0), radiusNZ (hc 0)] using A
  exact Prod.ext hv (Complex.ext hr (by simpa [hv, nz (hc 0)] using B))

private theorem circleNorm (u : ℝ) : ‖(⟨cos u, sin u⟩ : ℂ)‖ = 1 := by
  have h : ‖(⟨cos u, sin u⟩ : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    exact (by simpa only [sq] using Real.cos_sq_add_sin_sq u)
  nlinarith [norm_nonneg (⟨cos u, sin u⟩ : ℂ)]

theorem kleinEmbedding : kleinType := by
  let τ : torus → torus := fun x => ⟨(-x.val.1, star x.val.2),
    by exact ⟨(norm_neg _).trans x.property.1, (norm_star _).trans x.property.2⟩⟩
  have sh : Sheets flip := by
    refine localQuotient kleinFiber τ (fun z => (-z.1,star z.2))
      (contDiff_fst.neg.prodMk (Complex.conjCLE.contDiff.comp contDiff_snd)) (fun _ => rfl)
      ?_ (fun x y => or_congr_right ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
    intro x h
    exact nz x.property (CharZero.eq_neg_self_iff.mp (congrArg (fun z : torus => z.val.1) h))
  refine ⟨kleinEmbedded sh, sh.1, ?_⟩
  intro u v
  refine ⟨⟨circleNorm _,circleNorm _⟩, ?_⟩
  have hc : cos u = cos (u/2) ^ 2 - sin (u/2) ^ 2 := by
    rw [← Real.cos_two_mul', mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  have hs : sin u = 2 * sin (u/2) * cos (u/2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  apply Prod.ext <;> apply Complex.ext <;>
    simp only [klein, sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, hc, hs] <;> ring

/-- The angular parameters cover the whole double cover, with the second
period acting trivially and the first period implementing the twist. -/
theorem kleinAngles :
    let p : ℝ → ℝ → Space4 := fun u v : ℝ => (⟨cos (u/2), sin (u/2)⟩, ⟨cos v, sin v⟩)
    (∀ x : torus, ∃ u v, p u v = x.val) ∧
    ∀ u v, p u (v + 2 * π) = p u v ∧
      p (u + 2 * π) v = (-(p u (-v)).1, star (p u (-v)).2) := by
  have polar (z : ℂ) (hz : ‖z‖ = 1) : (⟨cos z.arg, sin z.arg⟩ : ℂ) = z := by
    apply Complex.ext
    · simpa only [hz, one_mul] using Complex.norm_mul_cos_arg z
    · simpa only [hz, one_mul] using Complex.norm_mul_sin_arg z
  dsimp only
  constructor
  · intro x
    refine ⟨2 * x.val.1.arg, x.val.2.arg, ?_⟩
    rw [mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
    exact Prod.ext (polar _ x.property.1) (polar _ x.property.2)
  intro u v
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi, show (u + 2 * π) / 2 = u/2 + π by ring,
    Real.cos_add_pi, Real.sin_add_pi, Real.cos_neg, Real.sin_neg]
  exact ⟨rfl, Prod.ext rfl (Complex.ext rfl (neg_neg _).symm)⟩

end JointTopology.SurfaceModels
