import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Tangent
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DHandleBlock
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_1
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace JointTopology.HandleBlock
open SmoothManifolds MorseData HandleData Filter Topology Set
open scoped ContDiff RealInnerProductSpace
universe u
variable {n k q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {f : M → ℝ} {p : M} {ε d : ℝ}
  {L : LocalModel S f p k q}
set_option maxHeartbeats 800000

private abbrev eu (k : ℕ) : Euclidean k ≃L[ℝ] V k :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm

theorem model (hn : IsNondegenerateCritical S f p) (hi : HasIndex S f p k)
    (hp : p ∉ boundary S) : ∃ q, k + q = n ∧ Nonempty (LocalModel S f p k q) := by
  classical
  obtain ⟨l,q,hl,hd,c,hc,hp',X,Y,φ,ψ,oX,oY,hx,hsub,hφ,hψ,hlf,hrt,sφ,sψ,h0,hf⟩ :=
    LocalMorse.normalForm S f p hn hp
  have hkl : k = l := by
    obtain ⟨b,g,_,⟨hg,rfl⟩,rfl⟩ := hi
    obtain ⟨a,h,_,⟨hh,rfl⟩,rfl⟩ := hl
    exact (Hessian.change S f p b a g h hh hg.1).2.2.1
  subst l
  let E := (eu k).prodCongr (eu q)
  let T := E.symm ⁻¹' Y
  let g := E ∘ φ
  let h := ψ ∘ E.symm
  have sg : ContDiffOn ℝ ∞ g X := E.contDiff.comp_contDiffOn sφ
  have sh : ContDiffOn ℝ ∞ h T := sψ.comp E.symm.contDiff.contDiffOn (fun _ hz => hz)
  have hm (w) (hw : w ∈ T) : h w ∈ Subtype.val '' c.target := hsub (hψ hw)
  let j : Space k q → ModelSpace n a := fun w =>
    if hw : w ∈ T then ⟨h w, (hm w hw).choose.property |> fun ht => (hm w hw).choose_spec.2 ▸ ht⟩
    else c p
  have hj (w) (hw : w ∈ T) : (j w).val = h w := by simp [j,hw]
  have jt (w) (hw : w ∈ T) : j w ∈ c.target := by
    obtain ⟨v,hv,he⟩ := hm w hw
    rwa [show j w = v from Subtype.ext ((hj w hw).trans he.symm)]
  have mg (x) (hx : x ∈ X) : g x ∈ T := by
    change E.symm (E (φ x)) ∈ Y
    simpa using hφ hx
  let b : OpenPartialHomeomorph (ModelSpace n a) (Space k q) :=
    { toFun := fun z => g z.val
      invFun := j
      source := Subtype.val ⁻¹' X
      target := T
      open_source := oX.preimage continuous_subtype_val
      open_target := oY.preimage E.symm.continuous
      map_source' := fun _ hz => mg _ hz
      map_target' := fun w hw => show (j w).val ∈ X by rw [hj w hw]; exact hψ hw
      left_inv' := by
        intro z hz
        apply Subtype.ext
        rw [hj _ (mg _ hz)]
        simp only [h,g,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply]
        exact hlf hz
      right_inv' := by
        intro w hw
        change E (φ (j w).val) = w
        rw [hj w hw, show φ (h w) = E.symm w from hrt hw, E.apply_symm_apply]
      continuousOn_toFun := sg.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hz => hz)
      continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.mpr
        (sh.continuousOn.congr (fun w hw => hj w hw)) }
  refine ⟨q,hd,⟨c.trans b,⟨hp',hx⟩,?_,?_,c,hc,inter_subset_left,X,g,h,oX,sg,
    sh.mono inter_subset_left,fun z hz => ⟨hz.2,rfl⟩,?_⟩⟩
  · change E (φ (c p).val) = 0
    rw [h0,map_zero]
  · intro z hz
    rw [hf z hz.1 hz.2]
    change f p + _ = f p - ‖eu k (φ (c z).val).1‖^2 + ‖eu q (φ (c z).val).2‖^2
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp [quadraticModel,squareSum,eu,sub_eq_add_neg,add_assoc]
  · intro w hw
    change h w = (c (c.symm (j w))).val
    rw [c.right_inv (jt w hw.1),hj w hw.1]

def unscale (ε : ℝ) (w : Space k q) : Space k q :=
  ((Real.sqrt (ε + ‖w.2‖^2))⁻¹ • w.1, (Real.sqrt (ε/4))⁻¹ • w.2)

lemma scaleSmooth (he : 0 < ε) : ContDiff ℝ ∞ (scale (k := k) (q := q) ε) := by
  have h : ContDiff ℝ ∞ (fun z : Space k q => Real.sqrt (ε/4) • z.2) :=
    by fun_prop
  exact (((contDiff_const.add (h.norm_sq ℝ)).sqrt (fun z => by positivity)).smul
    contDiff_fst).prodMk h

lemma unscaleSmooth (he : 0 < ε) : ContDiff ℝ ∞ (unscale (k := k) (q := q) ε) := by
  have h : ContDiff ℝ ∞ (fun z : Space k q => ε + ‖z.2‖^2) :=
    contDiff_const.add (contDiff_snd.norm_sq ℝ)
  exact (((h.sqrt (fun z => by positivity)).inv (fun z => by positivity)).smul
    contDiff_fst).prodMk (by fun_prop)

lemma unscale_scale (he : 0 < ε) (w : Space k q) : unscale ε (scale ε w) = w := by
  simp only [unscale,scale, inv_smul_smul₀ (show Real.sqrt (ε/4) ≠ 0 by positivity)]
  rw [inv_smul_smul₀ (by positivity),Prod.mk.eta]

lemma scale_unscale (he : 0 < ε) (w : Space k q) : scale ε (unscale ε w) = w := by
  simp only [unscale,scale, smul_inv_smul₀ (show Real.sqrt (ε/4) ≠ 0 by positivity)]
  rw [smul_inv_smul₀ (by positivity),Prod.mk.eta]

lemma scale_sq {r : ℝ} (hr : 0 ≤ r) (v : V k) :
    ‖Real.sqrt r • v‖^2 = r * ‖v‖^2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hr]

lemma scale_mem (he : 0 < ε) (w : Space k q) :
    scale ε w ∈ region k q ε ↔ ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1 := by
  have aux {r x : ℝ} (h : 0 < r) (hx : 0 ≤ x) : r*x^2 ≤ r ↔ x ≤ 1 := by
    rw [mul_le_iff_le_one_right h]
    constructor <;> intro h1 <;> nlinarith
  simp only [region,mem_ofPred_eq,scale,scale_sq (by positivity : 0 ≤ ε/4)]
  rw [scale_sq (by positivity),aux (by positivity) (norm_nonneg _),aux (by positivity) (norm_nonneg _),and_comm]

lemma inside (he : 0 < ε) (z : Handle k q) : scale ε (incl z) ∈ region k q ε :=
  (scale_mem he _).mpr ⟨z.1.property,z.2.property⟩

lemma diskCompact (k : ℕ) : CompactSpace (Disk k) := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact {x : V k | ‖x‖ ≤ 1}
  rw [show {x : V k | ‖x‖ ≤ 1} = Metric.closedBall (0 : V k) 1 by ext; simp]
  exact isCompact_closedBall _ _

lemma scalarCont (hf : IsSmoothReal S f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (continuous_apply (0 : Fin 1)).continuousAt.comp
    (hf x).1

lemma coords (he : 0 < ε) (fit : region k q ε ⊆ L.e.target) (z : Handle k q) :
    L.e (attach L ε z) = scale ε (incl z) :=
  L.e.right_inv (fit (inside he z))

lemma member (he : 0 < ε) (fit : region k q ε ⊆ L.e.target) (z : Handle k q) :
    attach L ε z ∈ L.e.source := L.e.map_target (fit (inside he z))

lemma free_iff (he : 0 < ε) (fit : region k q ε ⊆ L.e.target) (z : Handle k q) :
    ‖(L.e (attach L ε z)).2‖^2 = ε/4 ↔ ‖z.2.val‖ = 1 := by
  rw [coords he fit]
  change ‖Real.sqrt (ε/4) • z.2.val‖^2 = ε/4 ↔ _
  rw [scale_sq (by positivity), mul_eq_left₀ (by positivity)]
  constructor <;> intro h <;> nlinarith [norm_nonneg z.2.val]

lemma range_iff (he : 0 < ε) (fit : region k q ε ⊆ L.e.target) {x : M}
    (hx : x ∈ L.e.source) : x ∈ range (attach L ε) ↔ L.e x ∈ region k q ε := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [coords he fit]
    exact inside he z
  · intro h
    have h' := (scale_mem he (unscale ε (L.e x))).mp (by rwa [scale_unscale he])
    refine ⟨(⟨_,h'.1⟩,⟨_,h'.2⟩),?_⟩
    change L.e.symm (scale ε (unscale ε (L.e x))) = x
    rw [scale_unscale he,L.e.left_inv hx]

lemma emptyRim (h : k = 0 ∨ q = 0) : IsEmpty (Rim k q) := by
  have hh (x : Sphere 0) : False := by
    have := x.property
    simp [Subsingleton.elim x.val 0] at this
  rcases h with rfl|rfl
  · exact ⟨fun x => hh x.1⟩
  · exact ⟨fun x => hh x.2⟩

theorem blockData (he : 0 < ε) (fit : region k q ε ⊆ L.e.target) (hf : Continuous f) :
    Block L ε := by
  let := S.topologicalManifold.hausdorff
  let := diskCompact k
  let := diskCompact q
  have hcont : Continuous (attach L ε) := by
    have hc : Continuous (incl (k := k) (q := q)) := by unfold incl; fun_prop
    exact L.e.symm.continuousOn.comp_continuous ((scaleSmooth he).continuous.comp hc)
      (fun z => fit (inside he z))
  have emb := hcont.isClosedEmbedding (by
    intro x y h
    have hh := congrArg L.e h
    rw [coords he fit,coords he fit] at hh
    have hxy := (show Function.LeftInverse (unscale ε) (scale (k := k) (q := q) ε)
      from unscale_scale he).injective hh
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hxy)) (Subtype.ext (congrArg Prod.snd hxy)))
  have bound (z : Handle k q) : f p - ε ≤ f (attach L ε z) ∧ f (attach L ε z) ≤ f p + ε/4 := by
    rw [L.form _ (member he fit z), coords he fit]
    obtain ⟨h1,h2⟩ := inside he z
    constructor <;> linarith [sq_nonneg ‖(scale ε (incl z)).1‖]
  have hw (z : Handle k q) : f (attach L ε z) = f p - ε ↔ z ∈ range wall := by
    rw [L.form _ (member he fit z),coords he fit]
    let y := Real.sqrt (ε/4) • z.2.val
    change f p - ‖Real.sqrt (ε + ‖y‖^2) • z.1.val‖^2 + ‖y‖^2 = _ ↔ _
    rw [scale_sq (by positivity)]
    constructor
    · intro h
      have eq : ‖z.1.val‖^2 = 1 := by
        apply mul_left_cancel₀ (show ε + ‖y‖^2 ≠ 0 by positivity)
        linarith
      exact ⟨(⟨z.1.val,by nlinarith [norm_nonneg z.1.val]⟩,z.2),rfl⟩
    · rintro ⟨w,rfl⟩
      simp only [wall,w.1.property]
      ring
  refine ⟨fit,isCompact_range hcont,?_,emb.isEmbedding,
    ⟨scaleSmooth he,unscale ε,unscaleSmooth he,unscale_scale he,scale_unscale he⟩,
    bound,hw,?_,?_,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨_,inside he z,rfl⟩
    · rintro ⟨w,hw',rfl⟩
      rw [range_iff he fit (L.e.map_target (fit hw')),L.e.right_inv (fit hw')]
      exact hw'
  · intro A hA
    constructor
    · intro h
      exact ⟨h.inter (isClosed_le hf continuous_const),h.preimage hcont⟩
    · rintro ⟨ho,ha⟩
      rw [show A = A ∩ sublevel f (f p - ε) ∪ attach L ε '' (attach L ε ⁻¹' A) by
        rw [image_preimage_eq_inter_range,← inter_union_distrib_left]
        exact (inter_eq_self_of_subset_left hA).symm]
      exact ho.union (emb.isClosedMap _ ha)
  · intro z
    rw [free_iff he fit,coords he fit]
    change (_ ∧ _) ↔ Real.sqrt (ε + ‖Real.sqrt (ε/4) • z.2.val‖^2) • z.1.val = 0 ∧ _
    rw [smul_eq_zero,or_iff_right (by positivity)]
    rfl
  · intro hk
    refine ⟨disjoint_left.mpr ?_,emptyRim (.inl hk)⟩
    rintro _ ⟨z,rfl⟩ hz
    obtain ⟨w,_⟩ := (hw z).mp (le_antisymm hz (bound z).1)
    subst k
    have := w.1.property
    simp [Subsingleton.elim w.1.val 0] at this
  · intro hq
    refine ⟨?_,emptyRim (.inr hq),?_⟩
    · subst q
      apply eq_empty_of_forall_notMem
      rintro _ ⟨z,hz,rfl⟩
      change ‖z.2.val‖ = 1 at hz
      simp [Subsingleton.elim z.2.val 0] at hz
    · refine ⟨emb.isClosed_range.preimage continuous_subtype_val,?_⟩
      suffices {z : level f (f p - ε) | z.val ∈ range (attach L ε)} =
          Subtype.val ⁻¹' L.e.source by rw [this]; exact L.e.open_source.preimage continuous_subtype_val
      ext z
      constructor
      · rintro ⟨w,hw'⟩
        change z.val ∈ L.e.source
        rw [← hw']; exact member he fit w
      · intro hz
        apply (range_iff he fit hz).mpr
        have hh : f z.val = f p - ε := z.property
        rw [L.form _ hz] at hh
        subst q
        constructor
        · simp [Subsingleton.elim (L.e z.val).2 0]; positivity
        · linarith

def FitsBox (L : LocalModel S f p k q) (ε : ℝ) : Prop :=
  ∀ w : Space k q, ‖w.1‖^2 ≤ 2*ε → ‖w.2‖^2 ≤ 2*ε → w ∈ L.e.target

lemma eventuallyFits (L : LocalModel S f p k q) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), FitsBox L ε := by
  have h0 : (0 : Space k q) ∈ L.e.target := L.zero ▸ L.e.map_source L.center
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp L.e.open_target 0 h0
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0 : ℝ) < r^2/2 by positivity))] with ε he
  change ε < r^2/2 at he
  intro w hx hy
  apply hsub
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
  constructor <;> nlinarith

lemma normalize_sqrt {r : ℝ} (hr : 0 < r) (x : V k) (hx : ‖x‖ = 1) :
    ‖Real.sqrt r • x‖⁻¹ • (Real.sqrt r • x) = x := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),hx,mul_one,
    inv_smul_smul₀ (by positivity)]

lemma polarSmooth (z : Space k q × Plane) (hx : 0 < ε + ε/4 + z.2.2 - z.2.1)
    (hy : 0 < ε/4 + z.2.2) : ContDiffAt ℝ ∞ (polar ε) z := by
  have a : ContDiffAt ℝ ∞ (fun t : Space k q × Plane => ε + ε/4 + t.2.2 - t.2.1) z := by fun_prop
  have b : ContDiffAt ℝ ∞ (fun t : Space k q × Plane => ε/4 + t.2.2) z := by fun_prop
  exact ((a.sqrt hx.ne').smul contDiffAt_fst.fst).prodMk ((b.sqrt hy.ne').smul contDiffAt_fst.snd)

lemma normDir (x : V k) (hx : 0 < ‖x‖^2) : ‖‖x‖⁻¹ • x‖ = 1 := by
  have hn : 0 < ‖x‖ := by nlinarith [norm_nonneg x]
  rw [norm_smul, Real.norm_eq_abs,abs_of_pos (by positivity), inv_mul_cancel₀ hn.ne']

theorem seamData (he : 0 < ε) (hb : FitsBox L ε) : seam L ε := by
  refine ⟨ε/8,by positivity,by linarith,?_,?_⟩
  · rintro d t ⟨ht,hu⟩
    obtain ⟨ht1,ht2⟩ := abs_lt.mp ht
    obtain ⟨hu1,hu2⟩ := abs_lt.mp hu
    have hx : 0 < ε + ε/4 + t.2 - t.1 := by linarith
    have hy : 0 < ε/4 + t.2 := by linarith
    refine ⟨?_,?_,?_,polarSmooth _ hx hy⟩
    · apply hb <;> simp only [polar, scale_sq hx.le,scale_sq hy.le,d.1.property,d.2.property] <;> linarith
    · exact Prod.ext (normalize_sqrt hx _ d.1.property) (normalize_sqrt hy _ d.2.property)
    · simp only [normals,polar,scale_sq hx.le,scale_sq hy.le,d.1.property,d.2.property]
      apply Prod.ext <;> dsimp <;> ring
  · rintro w ⟨ht,hu⟩
    simp only [normals,abs_lt] at ht hu
    have hx : 0 < ‖w.1‖^2 := by linarith
    have hy : 0 < ‖w.2‖^2 := by linarith
    have ax : w.1 ≠ 0 := by intro h; simp [h] at hx
    have ay : w.2 ≠ 0 := by intro h; simp [h] at hy
    refine ⟨normDir _ hx,normDir _ hy,?_,?_⟩
    · simp only [polar,normals,directions,
        show ε + ε/4 + (‖w.2‖^2 - ε/4) - (ε - ‖w.1‖^2 + ‖w.2‖^2) = ‖w.1‖^2 by ring,
        show ε/4 + (‖w.2‖^2 - ε/4) = ‖w.2‖^2 by ring,
        Real.sqrt_sq (norm_nonneg _),smul_inv_smul₀ (norm_ne_zero_iff.mpr ax),
        smul_inv_smul₀ (norm_ne_zero_iff.mpr ay)]
    · have sx : ContDiffAt ℝ ∞ (@Prod.fst (V k) (V q)) w := contDiffAt_fst
      have sy : ContDiffAt ℝ ∞ (@Prod.snd (V k) (V q)) w := contDiffAt_snd
      exact ((((sx.norm ℝ ax).inv (norm_ne_zero_iff.mpr ax)).smul sx).prodMk
        (((sy.norm ℝ ay).inv (norm_ne_zero_iff.mpr ay)).smul sy)).prodMk
          (((contDiffAt_const.sub (sx.norm_sq ℝ)).add (sy.norm_sq ℝ)).prodMk
            ((sy.norm_sq ℝ).sub contDiffAt_const))

lemma union_iff (he : 0 < ε) (B : Block L ε) {x} (hx : x ∈ L.e.source) :
    x ∈ unionSet L ε ↔ f x ≤ f p - ε ∨ ‖(L.e x).2‖^2 ≤ ε/4 := by
  rw [unionSet,mem_union,range_iff he B.fits hx]
  change (f x ≤ _ ∨ _ ∧ _) ↔ _
  have h := L.form x hx
  constructor
  · exact fun h => h.imp_right And.left
  · rintro (h1|h1)
    · exact .inl h1
    · by_cases h2 : f x ≤ f p - ε
      · exact .inl h2
      · exact .inr ⟨h1,by linarith⟩

lemma shell_bounds (L : LocalModel S f p k q) (hf : Continuous f) :
    shell L ε ⊆ slab f (f p - ε) (f p + ε) := by
  apply closure_minimal _ (isClosed_Icc.preimage hf)
  exact fun z hz => ⟨le_of_not_ge fun h => hz.2 (.inl h),hz.1⟩

lemma shell_radius (he : 0 < ε) (B : Block L ε) {x} (hx : x ∈ L.e.source)
    (hs : x ∈ shell L ε) : ε/4 ≤ ‖(L.e x).2‖^2 := by
  by_contra! h
  have ho := L.e.isOpen_inter_preimage
    (isOpen_lt (continuous_snd.norm.pow 2) (continuous_const (y := ε/4)))
  obtain ⟨z,⟨hz,hz'⟩,_,hn⟩ := mem_closure_iff.mp hs _ ho ⟨hx,h⟩
  exact hn ((union_iff he B hz).mpr (.inr (le_of_lt hz')))

lemma intoShell (he : 0 < ε) (B : Block L ε) (hf : Continuous f) {x}
    (hx : x ∈ L.e.source) (ht : f x < f p + ε)
    (hs : f p - ε ≤ f x) (hr : ε/4 ≤ ‖(L.e x).2‖^2) : x ∈ shell L ε := by
  let w := L.e x
  let g : ℝ → Space k q := fun r => (w.1,r • w.2)
  have hg : Tendsto g (𝓝[>] 1) (𝓝 w) := by
    have cg : Continuous g := by unfold g; fun_prop
    simpa [g] using (cg.continuousWithinAt (x := 1) (s := Ioi 1)).tendsto
  have hw := L.e.map_source hx
  have hg' : Tendsto (L.e.symm ∘ g) (𝓝[>] 1) (𝓝 x) := by
    simpa only [L.e.left_inv hx] using (L.e.symm.continuousAt hw).tendsto.comp hg
  apply mem_closure_of_tendsto hg'
  filter_upwards [self_mem_nhdsWithin, hg (L.e.open_target.mem_nhds hw),
    (hf.continuousAt.tendsto.comp hg') (gt_mem_nhds ht)] with r hr' hrg hlt
  change 1 < r at hr'
  have hbig : ‖w.2‖^2 < ‖(g r).2‖^2 := by
    change _ < ‖r • w.2‖^2
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith),mul_pow]
    exact lt_mul_of_one_lt_left (by change 0 < ‖(L.e x).2‖^2; linarith) (by nlinarith)
  change f (L.e.symm (g r)) < f p + ε at hlt
  refine ⟨hlt.le,?_⟩
  rw [Function.comp_apply,union_iff he B (L.e.map_target hrg),
    L.form _ (L.e.map_target hrg),L.e.right_inv hrg]
  rw [L.form _ hx] at hs
  change f p - ‖w.1‖^2 + ‖w.2‖^2 ≥ _ at hs
  change ε/4 ≤ ‖w.2‖^2 at hr
  change ¬ (f p - ‖w.1‖^2 + ‖(g r).2‖^2 ≤ _ ∨ _)
  push Not
  constructor <;> linarith

def GoodSlab (S : Manifold n a M) (f : M → ℝ) (p : M) (d : ℝ) : Prop :=
  ∀ z ∈ slab f (f p - d) (f p + d), z ∉ boundary S ∧ (IsCritical S f z → z = p)

theorem shellData (he : 0 < ε) (B : Block L ε) (hf : Continuous f) (hd : ε < d)
    (hc : IsCompact (slab f (f p - d) (f p + d))) (good : GoodSlab S f p d) :
    ShellData L ε := by
  have sb := shell_bounds (ε := ε) L hf
  have sub : shell L ε ⊆ slab f (f p - d) (f p + d) :=
    fun z hz => Icc_subset_Icc (by linarith) (by linarith) (sb hz)
  refine ⟨hc.of_isClosed_subset isClosed_closure sub,?_,?_,?_,?_⟩
  · intro z hz
    refine ⟨sb hz,(good z (sub hz)).1,fun h => ?_⟩
    obtain rfl := (good z (sub hz)).2 h
    have hr := shell_radius he B L.center hz
    rw [L.zero] at hr
    simp at hr
    linarith
  · rintro z ⟨hs,hz⟩
    have ha : f p - ε ≤ f z := (sb hs).1
    rcases hz with h|⟨w,rfl⟩
    · exact .inl (le_antisymm h ha)
    · have h1 := shell_radius he B (member he B.fits w) hs
      have h2 := (inside he w).1
      rw [← coords he B.fits] at h2
      exact .inr ⟨w,(free_iff he B.fits w).mp (le_antisymm h2 h1),rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨h1,h2⟩ := B.bounds z
    exact intoShell he B hf (member he B.fits z) (by linarith) h1
      ((free_iff he B.fits z).mpr hz).ge
  · intro z hz ht
    dsimp only [normals]
    refine ⟨by rw [L.form z hz]; ring,⟨?_,?_⟩,?_⟩
    · intro h
      have ha : f p - ε ≤ f z := (sb h).1
      constructor <;> linarith [L.form z hz,shell_radius he B hz h]
    · rintro ⟨h1,h2⟩
      apply intoShell he B hf hz ht <;> linarith [L.form z hz]
    · rw [union_iff he B hz]
      apply or_congr <;> constructor <;> intro h <;> linarith [L.form z hz]

lemma extension (hf : IsSmoothReal S f) (x : M) :
    ∃ c g, IsChartExtension S f x c g := by
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨U,ho,hz,F,hF,h⟩ := (hf x).2 c hc hx
  refine ⟨c,fun y => F y 0,hc,hx,U,ho,hz,?_,?_⟩
  · exact (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) (0 : Fin 1)).comp_contDiffOn hF
  · filter_upwards [h] with z hz'
    exact congrFun hz' 0

lemma regularPatch (hf : IsSmoothReal S f) (x : M) (hx : ¬ IsCritical S f x) :
    ∃ (c : ModelChart n a M) (g : Euclidean n → ℝ) (v : Euclidean n)
      (W : Set M), IsOpen W ∧ x ∈ W ∧ ∀ z ∈ W, IsChartExtension S f z c g ∧
        fderiv ℝ g (c z).val v ≠ 0 := by
  obtain ⟨c,g,hg⟩ := extension hf x
  have hn : ∃ v, fderiv ℝ g (c x).val v ≠ 0 := by
    by_contra! h
    exact hx ⟨c,g,hg,ContinuousLinearMap.ext h⟩
  obtain ⟨v,hv⟩ := hn
  obtain ⟨hc,hx,U,ho,hy,hs,he⟩ := hg
  have ht := continuous_subtype_val.continuousAt.comp (c.continuousAt hx)
  have hd := (hs.continuousOn_fderiv_of_isOpen ho (by simp)).continuousAt (ho.mem_nhds hy)
  have hdc : ContinuousAt (fun z => fderiv ℝ g (c z).val v) x :=
    (hd.comp (f := Subtype.val ∘ c) ht).clm_apply continuousAt_const
  have hnear : ∀ᶠ z in 𝓝 x, IsChartExtension S f z c g ∧ fderiv ℝ g (c z).val v ≠ 0 := by
    filter_upwards [c.open_source.mem_nhds hx, ht.preimage_mem_nhds (ho.mem_nhds hy),
      eventually_eventually_nhds.mpr he,hdc.eventually_ne hv] with z hz hu heq hne
    exact ⟨⟨hc,hz,U,ho,hu,hs,heq⟩,hne⟩
  obtain ⟨W,hsub,hw,hxw⟩ := mem_nhds_iff.mp hnear
  exact ⟨c,g,v,W,hw,hxw,fun _ hz => hsub hz⟩

lemma radial_deriv (w : Space k q) (hw : w.2 ≠ 0) (c ε : ℝ) :
    fderiv ℝ (fun z : Space k q => c - ‖z.1‖^2 + ‖z.2‖^2) w (radial w) = 1 ∧
    0 < fderiv ℝ (fun z : Space k q => ‖z.2‖^2 - ε/4) w (radial w) := by
  have hx := (ContinuousLinearMap.fst ℝ (V k) (V q)).hasFDerivAt (x := w) |>.norm_sq
  have hy := (ContinuousLinearMap.snd ℝ (V k) (V q)).hasFDerivAt (x := w) |>.norm_sq
  erw [((hx.const_sub c).add hy).fderiv,(hy.sub_const (ε/4)).fderiv]
  have hn := norm_ne_zero_iff.mpr hw
  simp [radial]
  all_goals field_simp
  all_goals norm_num

lemma split_sum {I : Type u} (ρ : Option I → M → ℝ)
    (hl : LocallyFinite (fun i => tsupport (ρ i))) (x : M) :
    ∑ᶠ i, ρ i x = ρ none x + ∑ᶠ i, ρ (some i) x := by
  apply finsum_option
  exact ((hl.comp_injective (Option.some_injective _)).point_finite x).subset
    (fun i hi => subset_closure hi)

lemma free_closed (L : LocalModel S f p k q) (B : Block L ε) :
    IsClosed (free L ε) := by
  let := S.topologicalManifold.hausdorff
  let := diskCompact k
  let := diskCompact q
  have h : IsClosed (freeFace k q) :=
    isClosed_eq (continuous_snd.subtype_val.norm) continuous_const
  exact (h.isCompact.image B.embedding.continuous).isClosed

theorem fieldData (he : 0 < ε) (B : Block L ε) (H : ShellData L ε)
    (hf : IsSmoothReal S f) (hd : ε < d) (good : GoodSlab S f p d) : field L ε := by
  classical
  let := S.topologicalManifold.hausdorff
  let I := ↥(shell L ε \ free L ε)
  choose c g v W ho hw hv using fun i : I => regularPatch hf i.val (H.regular _ i.property.1).2.2
  let R := {z | z ∈ L.e.source ∧ (L.e z).2 ≠ 0}
  have hR : IsOpen R := L.e.isOpen_inter_preimage (isOpen_ne_fun continuous_snd continuous_const)
  have hfr : free L ε ⊆ R := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨member he B.fits z,fun h => ?_⟩
    have hh := (free_iff he B.fits z).mpr hz
    rw [h,norm_zero] at hh
    linarith
  let A : Option (Option I) → Set M
    | none => (shell L ε)ᶜ
    | some none => R
    | some (some i) => W i \ free L ε
  have hA : ∀ i, IsOpen (A i) := by
    rintro (_|(_|i))
    · exact H.compact.isClosed.isOpen_compl
    · exact hR
    · exact (ho i).sdiff (free_closed L B)
  have hcover : ∀ x, ∃ i, x ∈ A i := by
    intro x
    by_cases hx : x ∈ shell L ε
    · by_cases h : x ∈ free L ε
      · exact ⟨some none,hfr h⟩
      · let i : I := ⟨x,hx,h⟩
        exact ⟨some (some i),hw i,h⟩
    · exact ⟨none,hx⟩
  obtain ⟨ρ,hs,_,hl,hsum,hsub⟩ := Partition.smoothPartition S A hA hcover
  let r := fun i : I => ρ (some (some i))
  have hval (i : I) (x) (hx : x ∈ tsupport (r i)) :=
    hv i x (show x ∈ W i from (hsub (some (some i)) hx).1)
  let P : I → Patch S f := fun i =>
    ⟨c i,g i,v i,r i,hs _,fun x hx => by
      dsimp only
      rw [map_smul,smul_eq_mul,inv_mul_cancel₀ (hval i x hx).2],hval i⟩
  have hl' : LocallyFinite (fun i => tsupport (ρ (some i))) :=
    hl.comp_injective (Option.some_injective _)
  have hr : LocallyFinite (fun i => tsupport (r i)) :=
    hl'.comp_injective (Option.some_injective _)
  let U := f ⁻¹' Ioo (f p - d) (f p + d) \ tsupport (ρ none)
  have hu : IsOpen U :=
    (isOpen_Ioo.preimage (scalarCont hf)).sdiff isClosed_closure
  have hK : shell L ε ⊆ U := by
    intro x hx
    obtain ⟨ha,hb⟩ := (H.regular x hx).1
    exact ⟨⟨by linarith,by linarith⟩,fun h => hsub none h hx⟩
  have hnorm (x) (hx : x ∈ U) : ρ (some none) x + ∑ᶠ i, r i x = 1 := by
    have h := hsum x
    have h0 : ρ none x = 0 := by
      by_contra hn
      exact hx.2 (subset_closure hn)
    rw [split_sum ρ hl x,h0,zero_add,split_sum (fun i => ρ (some i)) hl' x] at h
    exact h
  refine ⟨U,ρ (some none),I,P,hu,hK,disjoint_left.mpr ?_,hs _,hsub _,hr,hnorm,?_,
    fun w hw => radial_deriv w hw _ _⟩
  · intro x hx
    exact (good x (Ioo_subset_Icc_self hx.1)).1
  · intro x hx
    have hnot : x ∉ ⋃ i, tsupport (r i) := by
      intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact (hsub (some (some i)) hi).2 hx
    filter_upwards [hu.mem_nhds (hK (H.outgoing hx)),
      (hr.isClosed_iUnion (fun _ => isClosed_closure)).isOpen_compl.mem_nhds hnot] with z hz hn
    have hvz (i) : z ∉ tsupport (r i) := fun h => hn (mem_iUnion.mpr ⟨i,h⟩)
    refine ⟨?_,hvz⟩
    have hzero (i) : r i z = 0 := by
      by_contra h
      exact hvz i (subset_closure h)
    simpa only [hzero,finsum_zero,add_zero] using hnorm z hz

/-- Relative interior in the upper sublevel gives precisely the shell
defined by the ambient closure of the difference. -/
theorem shell_relative (L : LocalModel S f p k q) (ε : ℝ)
    (x : sublevel f (f p + ε)) :
    x.val ∈ shell L ε ↔ x ∉ interior (Subtype.val ⁻¹' unionSet L ε :
      Set (sublevel f (f p + ε))) := by
  let A := sublevel f (f p + ε)
  let Y := unionSet L ε
  have eq : (Subtype.val : A → M) '' (Subtype.val ⁻¹' Y)ᶜ = A \ Y := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w.property,hw⟩
    · rintro ⟨hz,hn⟩
      exact ⟨⟨z,hz⟩,hn,rfl⟩
  change _ ↔ x ∈ (interior (Subtype.val ⁻¹' Y : Set A))ᶜ
  rw [← closure_compl,closure_subtype,eq]
  rfl

theorem compactDirections (k q : ℕ) : CompactSpace (Rim k q) := by
  have sphereCompact (m : ℕ) : CompactSpace (Sphere m) := by
    apply isCompact_iff_compactSpace.mp
    change IsCompact {x : V m | ‖x‖ = 1}
    rw [show {x : V m | ‖x‖ = 1} = Metric.sphere (0 : V m) 1 by ext; simp]
    exact isCompact_sphere _ _
  let := sphereCompact k
  let := sphereCompact q
  infer_instance

def Patch.velocity (P : Patch S f) (w : Euclidean n) : Euclidean n :=
  (fderiv ℝ P.g w P.v)⁻¹ • P.v

theorem Patch.velocity_smooth (P : Patch S f) {x} (hx : x ∈ tsupport P.weight) :
    ContDiffAt ℝ ∞ P.velocity (P.c x).val := by
  obtain ⟨⟨_,_,U,ho,hx',hs,_⟩,hn⟩ := P.valid x hx
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ P.g) (P.c x).val :=
    (hs.contDiffAt (ho.mem_nhds hx')).fderiv_right (by simp)
  have hv : ContDiffAt ℝ ∞ (fun w => fderiv ℝ P.g w P.v) (P.c x).val :=
    hd.clm_apply contDiffAt_const
  exact (hv.inv hn).smul (contDiffAt_const (c := P.v))

theorem radial_smooth (w : Space k q) (hw : w.2 ≠ 0) : ContDiffAt ℝ ∞ radial w := by
  have h : ContDiffAt ℝ ∞ (fun z : Space k q => 2 * ‖z.2‖^2) w :=
    contDiffAt_const.mul (contDiffAt_snd.norm_sq ℝ)
  exact contDiffAt_const.prodMk ((h.inv (by simp [hw])).smul contDiffAt_snd)

/-- Evaluate the weighted field on a scalar given by its Morse-chart
representative and representatives in the ordinary patches. Terms
off their supports vanish regardless of the extensions used there. -/
def act (L : LocalModel S f p k q) {I : Type u} (b : M → ℝ) (P : I → Patch S f)
    (G : Space k q → ℝ) (g : I → Euclidean n → ℝ) (x : M) : ℝ :=
  b x * fderiv ℝ G (L.e x) (radial (L.e x)) + ∑ᶠ i,
    (P i).weight x * fderiv ℝ (g i) ((P i).c x).val ((P i).velocity ((P i).c x).val)

theorem act_normalized {I : Type u} {b : M → ℝ} {P : I → Patch S f}
    (hb : tsupport b ⊆ {z | z ∈ L.e.source ∧ (L.e z).2 ≠ 0})
    {x : M} (h : b x + ∑ᶠ i, (P i).weight x = 1) :
    act L b P (fun w => f p - ‖w.1‖^2 + ‖w.2‖^2) (fun i => (P i).g) x = 1 := by
  unfold act
  rw [← h]
  congr 1
  · by_cases hx : b x = 0
    · simp [hx]
    rw [(radial_deriv _ (hb (subset_closure hx)).2 (f p) 0).1,mul_one]
  · apply finsum_congr
    intro i
    by_cases hi : (P i).weight x = 0
    · simp [hi]
    have hu : fderiv ℝ (P i).g ((P i).c x).val ((P i).velocity ((P i).c x).val) = 1 :=
      (P i).unit x (subset_closure hi)
    rw [hu,mul_one]

theorem act_transverse {I : Type u} {b : M → ℝ} {P : I → Patch S f}
    (hb : tsupport b ⊆ {z | z ∈ L.e.source ∧ (L.e z).2 ≠ 0})
    {x : M} (h : b x = 1 ∧ ∀ i, x ∉ tsupport (P i).weight)
    (g : I → Euclidean n → ℝ) (ε : ℝ) :
    0 < act L b P (fun w => ‖w.2‖^2 - ε/4) g x := by
  have hn := (hb (subset_closure (show x ∈ Function.support b by simp [h.1]))).2
  have hz (i) : (P i).weight x = 0 := by
    by_contra hi
    exact h.2 i (subset_closure hi)
  simpa [act,h.1,hz] using (radial_deriv _ hn (f p) ε).2

open TangentBundleData BundleOperationsData FrameData
variable {T : TangentBundleStructure S} (R : TangentRealization T)

def smoothSection (X : (∀ x, TangentSpace S x)) : Prop :=
  letI := R.space.topology
  IsSmooth S R.space.bundle.totalManifold (fun x => ⟨x,X x⟩)

open scoped Classical
def coord (T : TangentBundleStructure S) (c : TangentIndex S) (X : (∀ x, TangentSpace S x)) (x : M) :=
  if h : x ∈ c.val.source then T.fiberCoordinates.equiv c.val c.property x h (X x)
  else 0

lemma smoothCoord {X : (∀ x, TangentSpace S x)} (h : smoothSection R X) (c : TangentIndex S)
    (x : M) (hx : x ∈ c.val.source) :
    VectorSmoothAt S.smoothStructure.val (coord T c X) x := by
  let := R.space.topology
  have hv := Frames.trivializationCoordinates_smoothAt R.space.bundle c ⟨x,X x⟩
    (by rw [R.baseSet]; exact hx)
  apply (hv.comp (g := fun y => ⟨y,X y⟩) (x := x)
    R.space.bundle.totalManifold.smoothStructure.property.1.1 (h x)).congr
  filter_upwards [c.val.open_source.mem_nhds hx] with y hy
  simp only [coord,dite_eq_left hy,R.coordinates c y hy]

lemma sectionOfCoord (X : (∀ x, TangentSpace S x)) (h : ∀ x : M, ∃ c : TangentIndex S, x ∈ c.val.source ∧
    VectorSmoothAt S.smoothStructure.val (coord T c X) x) : smoothSection R X := by
  let := R.space.topology
  intro x
  obtain ⟨c,hx,hv⟩ := h x
  apply Frames.smoothAt_from_trivialization R.space.bundle S.smoothStructure.property.1 c
    (by rw [R.baseSet]; exact hx)
    (manifoldContDiff_id (⊤ : ℕ∞) _ S.smoothStructure.property.1 x) hv (fun _ => rfl)
  filter_upwards [c.val.open_source.mem_nhds hx] with y hy
  simp only [coord,dite_eq_left hy,R.coordinates c y hy]

def liftVector (T : TangentBundleStructure S) (c : ModelChart n a M)
    (v : M → Euclidean n) (x : M) : TangentSpace S x := by
  classical
  exact if h : c ∈ S.smoothStructure.val ∧ x ∈ c.source then
    (T.fiberCoordinates.equiv c h.1 x h.2).symm (v x) else 0

lemma weighted (c : ModelChart n a M) (b : M → ℝ) (hb : IsSmoothReal S b)
    (v : M → Euclidean n) (hv : ∀ x ∈ tsupport b,
      c ∈ S.smoothStructure.val ∧ x ∈ c.source ∧ VectorSmoothAt S.smoothStructure.val v x) :
    smoothSection R (fun x => b x • liftVector T c v x) := by
  classical
  apply sectionOfCoord
  intro x
  by_cases hx : x ∈ tsupport b
  · obtain ⟨hc,hs,hd⟩ := hv x hx
    refine ⟨⟨c,hc⟩,hs,?_⟩
    have hw : VectorSmoothAt S.smoothStructure.val b x :=
      (scalarContDiffAt_iff _ _ _ _).mp (hb x)
    apply ((hw.prod hd).postcomp (h := fun t => t.1 • t.2)
      (contDiff_fst.smul contDiff_snd)).congr
    filter_upwards [c.open_source.mem_nhds hs] with y hy
    simp [coord,liftVector,hc,hy]
  · obtain ⟨d,hd,hs⟩ := S.smoothStructure.property.1.1 x
    refine ⟨⟨d,hd⟩,hs,(VectorSmoothAt.const _ 0 x).congr ?_⟩
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx,d.open_source.mem_nhds hs] with y hy h
    have hz : b y = 0 := by by_contra hn; exact hy (subset_closure hn)
    simp [coord,h,hz]

lemma smoothSum {I : Type u} (A : I → Set M) (hl : LocallyFinite A)
    (X : (∀ x, TangentSpace S x)) (Y : I → (∀ x, TangentSpace S x)) (hx : smoothSection R X) (hy : ∀ i, smoothSection R (Y i))
    (hz : ∀ i x, x ∉ A i → Y i x = 0) :
    smoothSection R (fun x => X x + ∑ᶠ i, Y i x) := by
  classical
  apply sectionOfCoord
  intro x
  obtain ⟨c,hc,hs⟩ := S.smoothStructure.property.1.1 x
  let j : TangentIndex S := ⟨c,hc⟩
  refine ⟨j,hs,?_⟩
  obtain ⟨W,hw,hfin⟩ := hl x
  let s := hfin.toFinset
  have hsm (t : Finset I) : VectorSmoothAt S.smoothStructure.val
      (fun y => ∑ i ∈ t, coord T j (Y i) y) x := by
    induction t using Finset.induction_on with
    | empty => simpa using VectorSmoothAt.const S.smoothStructure.val (0 : Euclidean n) x
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((smoothCoord R (hy i) j x hs).prod ih).postcomp
        (h := fun w => w.1 + w.2) (contDiff_fst.add contDiff_snd)
  apply (((smoothCoord R hx j x hs).prod (hsm s)).postcomp
    (h := fun w => w.1 + w.2) (contDiff_fst.add contDiff_snd)).congr
  filter_upwards [hw,c.open_source.mem_nhds hs] with y hyw hys
  have sub : Function.support (fun i => Y i y) ⊆ ↑s := by
    intro i hi
    exact hfin.mem_toFinset.mpr ⟨y,by by_contra hn; exact hi (hz i y hn),hyw⟩
  simp [coord,j,hys,finsum_eq_sum_of_support_subset _ sub,map_sum]

lemma lift_eval {c : ModelChart n a M} {g : Euclidean n → ℝ} {x : M}
    (T : TangentBundleStructure S) (v : M → Euclidean n)
    (h : IsChartExtension S f x c g) (G : SmoothGerm S x) (hg : G.val = Germ.ofFun f) :
    (liftVector T c v x).val G = fderiv ℝ g (c x).val (v x) := by
  obtain ⟨hc,hx,U,ho,hu,hd,he⟩ := h
  obtain ⟨xs,_,_,hs,_,_,ha⟩ := coordinate_tangent_model S x c hc hx
  obtain ⟨ys,ht,hy⟩ := T.fiberCoordinates.isCoordinates c hc x hx
  have hv (i) : (liftVector T c v x).val (xs i) = v x i := by
    rw [show xs i = ys i from Subtype.ext ((hs i).trans (ht i).symm), ← hy]
    simp [liftVector,hc,hx]
  rw [ha _ G g ⟨⟨U,ho,hu,hd⟩,(Germ.coe_eq.mpr he).trans hg.symm⟩]
  simp_rw [hv]
  have eq : v x = ∑ i, v x i • Pi.single i (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [eq,map_sum]
  simp only [map_smul,smul_eq_mul]

lemma Patch.smoothVelocity (P : Patch S f) {x} (hx : x ∈ tsupport P.weight) :
    VectorSmoothAt S.smoothStructure.val (fun y => P.velocity (P.c y).val) x := by
  obtain ⟨⟨hc,hs,U,ho,hu,hd,_⟩,hne⟩ := P.valid x hx
  let D := fun z => fderiv ℝ P.g z P.v
  have hD : ContDiffOn ℝ ∞ D U := (hd.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const
  let W := U ∩ D ⁻¹' {r | r ≠ 0}
  have hw : IsOpen W := hD.continuousOn.isOpen_inter_preimage ho
    (isOpen_ne_fun continuous_id continuous_const)
  exact BundleOperations.vectorSmoothAt_of_chart S _ x P.c hc hs W hw ⟨hu,hne⟩ P.velocity
    (((hD.mono inter_subset_left).inv (fun _ h => h.2)).smul contDiffOn_const) EventuallyEq.rfl

lemma transport {c : ModelChart n a M} (hc : c ∈ S.smoothStructure.val)
    (hs : L.e.source ⊆ c.source)
    {U : Set (Euclidean n)} {g : Euclidean n → Space k q} {h : Space k q → Euclidean n}
    (ho : IsOpen U) (sg : ContDiffOn ℝ ∞ g U) (sh : ContDiffOn ℝ ∞ h L.e.target)
    (hg : ∀ z ∈ L.e.source, (c z).val ∈ U ∧ g (c z).val = L.e z)
    (hh : ∀ w ∈ L.e.target, h w = (c (L.e.symm w)).val)
    {x} (hx : x ∈ L.e.source) (F : Space k q → ℝ) (hF : ContDiff ℝ ∞ F)
    {r : M → ℝ} (hr : ∀ z ∈ L.e.source, F (L.e z) = r z) :
    IsChartExtension S r x c (F ∘ g) ∧
    ∀ v, fderiv ℝ (F ∘ g) (c x).val (fderiv ℝ h (L.e x) v) =
      fderiv ℝ F (L.e x) v := by
  have ht := L.e.map_source hx
  have sd := hF.comp_contDiffOn sg
  refine ⟨⟨hc,hs hx,U,ho,(hg x hx).1,sd,?_⟩,?_⟩
  · filter_upwards [L.e.open_source.mem_nhds hx] with y hy
    exact (congrArg F (hg y hy).2).trans (hr y hy)
  have eh : h (L.e x) = (c x).val := by rw [hh _ ht,L.e.left_inv hx]
  have eq : (F ∘ g) ∘ h =ᶠ[𝓝 (L.e x)] F := by
    filter_upwards [L.e.open_target.mem_nhds ht] with w hw
    simp only [Function.comp_apply,hh w hw,(hg _ (L.e.map_target hw)).2,L.e.right_inv hw]
  have dh := (sh.contDiffAt (L.e.open_target.mem_nhds ht)).differentiableAt (by simp)
  have dg := (sd.contDiffAt (ho.mem_nhds (hg x hx).1)).differentiableAt (by simp)
  rw [← eh] at dg ⊢
  rw [← eq.fderiv_eq, fderiv_comp _ dg dh]
  intro v
  rfl

lemma radialVelocity {c : ModelChart n a M} (hc : c ∈ S.smoothStructure.val)
    (hs : L.e.source ⊆ c.source)
    {U : Set (Euclidean n)} {g : Euclidean n → Space k q} {h : Space k q → Euclidean n}
    (ho : IsOpen U) (sg : ContDiffOn ℝ ∞ g U) (sh : ContDiffOn ℝ ∞ h L.e.target)
    (hg : ∀ z ∈ L.e.source, (c z).val ∈ U ∧ g (c z).val = L.e z)
    {x} (hx : x ∈ L.e.source) (hne : (L.e x).2 ≠ 0) :
    VectorSmoothAt S.smoothStructure.val
      (fun y => fderiv ℝ h (L.e y) (radial (L.e y))) x := by
  have he : VectorSmoothAt S.smoothStructure.val L.e x := by
    apply BundleOperations.vectorSmoothAt_of_chart S _ x c hc (hs hx) U ho (hg x hx).1 g sg
    filter_upwards [L.e.open_source.mem_nhds hx] with y hy
    exact (hg y hy).2
  have hr : ContDiffOn ℝ ∞ radial {w : Space k q | w.2 ≠ 0} := by
    have hd : ContDiffOn ℝ ∞ (fun z : Space k q => 2 * ‖z.2‖^2) {w | w.2 ≠ 0} :=
      contDiffOn_const.mul (contDiffOn_snd.norm_sq ℝ)
    exact contDiffOn_const.prodMk ((hd.inv (fun z hz => by
      change z.2 ≠ 0 at hz
      simp [hz])).smul contDiffOn_snd)
  exact (he.postcompOn L.e.open_target (L.e.map_source hx)
    (sh.fderiv_of_isOpen L.e.open_target (by simp))).clm_apply
      (he.postcompOn (isOpen_ne_fun continuous_snd continuous_const) hne hr)

def evalAt {x : M} (G : SmoothGerm S x) : TangentSpace S x →+ ℝ where
  toFun v := v.val G
  map_zero' := rfl
  map_add' _ _ := rfl

lemma ordinary {I : Type u} (P : I → Patch S f)
    (hl : LocallyFinite (fun i => tsupport (P i).weight))
    (T : TangentBundleStructure S) (x : M) (G : SmoothGerm S x) (hg : G.val = Germ.ofFun f) :
    evalAt G (∑ᶠ i, (P i).weight x • liftVector T (P i).c
      (fun y => (P i).velocity ((P i).c y).val) x) = ∑ᶠ i, (P i).weight x := by
  rw [AddMonoidHom.map_finsum]
  · apply finsum_congr
    intro i
    by_cases h : (P i).weight x = 0
    · simp [h]
    change (P i).weight x * (liftVector T (P i).c
      (fun y => (P i).velocity ((P i).c y).val) x).val G = _
    have hx : x ∈ tsupport (P i).weight := subset_closure h
    rw [lift_eval T _ ((P i).valid x hx).1 G hg]
    exact (congrArg ((P i).weight x * ·) ((P i).unit x hx)).trans (mul_one _)
  · apply (hl.point_finite x).subset
    intro i hi
    apply subset_closure
    by_contra hn
    have hn : (P i).weight x = 0 := not_ne_iff.mp hn
    exact hi (by simp [hn])

theorem realize (H : ShellData L ε) (hf : IsSmoothReal S f) (hfield : field L ε) : normalizedSection L ε := by
  classical
  obtain ⟨U,b,I,P,ho,hK,hd,hb,hsub,hl,hunit,hnear,hr⟩ := hfield
  obtain ⟨c,hc,hs,W,g,h,hw,sg,sh,hg,hh⟩ := L.smooth
  obtain ⟨B⟩ := TangentResults.tangent.1 S
  obtain ⟨R⟩ := TangentResults.tangent.2 S B
  let v := fun y => fderiv ℝ h (L.e y) (radial (L.e y))
  let X := fun y => b y • liftVector B c v y
  let Y := fun i y => (P i).weight y • liftVector B (P i).c
    (fun z => (P i).velocity ((P i).c z).val) y
  let Z := fun y => X y + ∑ᶠ i, Y i y
  have zeroY (i) (y) (hy : y ∉ tsupport (P i).weight) : Y i y = 0 := by
    have hz : (P i).weight y = 0 := by by_contra hn; exact hy (subset_closure hn)
    simp [Y,hz]
  have sm : smoothSection R Z := by
    apply smoothSum R _ hl X Y _ _ zeroY
    · apply weighted R c b hb v
      intro y hy
      obtain ⟨hy',hne⟩ := hsub hy
      exact ⟨hc,hs hy',radialVelocity hc hs hw sg sh hg hy' hne⟩
    · intro i
      apply weighted R _ _ (P i).smooth
      intro y hy
      have ht := ((P i).valid y hy).1
      exact ⟨ht.1,ht.2.1,(P i).smoothVelocity hy⟩
  refine ⟨U,B,Z,ho,hK,hd,?_,?_,?_⟩
  · let := R.space.topology
    let := B.topology
    exact manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ R.space.bundle.totalManifold.smoothStructure.property.1.1
      (fun x => ⟨x,Z x⟩) (fun z => (⟨z.proj,z.snd⟩ : TangentBundleData.TotalSpace S))
      sm R.smooth_to_original
  · intro x hx
    let G : SmoothGerm S x := ⟨Germ.ofFun f,(mem_smoothGermAlgebra_iff S x _).mpr ⟨f,hf x,rfl⟩⟩
    refine ⟨G,rfl,?_⟩
    change evalAt G (X x + ∑ᶠ i, Y i x) = 1
    rw [map_add,show evalAt G (∑ᶠ i, Y i x) = _ from ordinary P hl B x G rfl,← hunit x hx]
    congr 1
    by_cases hz : b x = 0
    · simp [X,hz]
    obtain ⟨hx',hne⟩ := hsub (subset_closure hz)
    obtain ⟨he,ht⟩ := transport hc hs hw sg sh hg hh hx'
      (fun w => f p - ‖w.1‖^2 + ‖w.2‖^2)
      ((contDiff_const.sub (contDiff_fst.norm_sq ℝ)).add (contDiff_snd.norm_sq ℝ))
      (r := f) (fun y hy => (L.form y hy).symm)
    change b x * (liftVector B c v x).val G = b x
    rw [lift_eval B v he G rfl]
    unfold v
    rw [ht,(hr _ hne).1,mul_one]
  · intro x hx
    filter_upwards [hnear x hx,ho.mem_nhds (hK (H.outgoing hx))] with z hz hu
    obtain ⟨hz',hne⟩ := hsub (subset_closure (show z ∈ Function.support b by simp [hz.1]))
    let r := fun y => ‖(L.e y).2‖^2 - ε/4
    obtain ⟨he,ht⟩ := transport hc hs hw sg sh hg hh hz'
      (fun w => ‖w.2‖^2 - ε/4) ((contDiff_snd.norm_sq ℝ).sub contDiff_const)
      (r := r) (fun _ _ => rfl)
    have ⟨_,_,V,hV,hzV,hF,heq⟩ := he
    have sr := BundleOperations.vectorSmoothAt_of_chart S r z c hc (hs hz') V hV hzV _ hF heq
    let G : SmoothGerm S z := ⟨Germ.ofFun r,(mem_smoothGermAlgebra_iff S z _).mpr
      ⟨r,(scalarContDiffAt_iff _ _ _ _).mpr sr,rfl⟩⟩
    refine ⟨hu,hz',G,rfl,?_⟩
    have eq : Z z = liftVector B c v z := by
      have hzero (i) := zeroY i z (hz.2 i)
      simp [Z,X,hzero,hz.1]
    rw [eq,lift_eval B v he G rfl]
    unfold v
    rw [ht]
    exact (hr _ hne).2
theorem construct : result.{u} := by
  intro n k a M inst S f p d hf hn hi hd hc good
  have hp : p ∈ slab f (f p - d) (f p + d) := ⟨by linarith,by linarith⟩
  obtain ⟨q,hq,⟨L⟩⟩ := model hn hi (good p hp).1
  refine ⟨q,hq,L,?_⟩
  filter_upwards [self_mem_nhdsWithin,eventuallyFits L,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd)] with ε he hb hε
  change 0 < ε at he
  change ε < d at hε
  have fit : region k q ε ⊆ L.e.target := by
    rintro w ⟨hw,hw'⟩
    apply hb <;> linarith
  have B := blockData he fit (scalarCont hf)
  have H := shellData he B (scalarCont hf) hε hc good
  have hfield := fieldData he B H hf hε good
  refine ⟨hε,B,H,seamData he hb,hfield,realize H hf hfield,?_⟩
  intro h0
  cases h0
  have singleton : slab f (f p - d) (f p + d) = {p} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr hp)
    intro z hz
    apply (good z hz).2
    obtain ⟨c,g,hg⟩ := extension hf z
    refine ⟨c,g,hg,ContinuousLinearMap.ext ?_⟩
    intro v
    rw [Subsingleton.elim v 0,map_zero]
    rfl
  refine ⟨singleton,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z,rfl⟩
    rw [← singleton]
    obtain ⟨h1,h2⟩ := B.bounds z
    exact ⟨by linarith,by linarith⟩
  · rw [singleton_subset_iff,range_iff he fit L.center,L.zero]
    simp [region,he.le,show 0 ≤ ε/4 by positivity]

end JointTopology.HandleBlock
