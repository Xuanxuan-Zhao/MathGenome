import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DHandleAttachment
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHandleBlock

noncomputable section
namespace JointTopology.SmoothHandle
open SmoothManifolds ModelData MorseData HandleData HandleBlock Set Topology Filter
open scoped ContDiff
universe u v w
variable {n k q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {f : M → ℝ} {p : M} {ε d : ℝ}
  {L : LocalModel S f p k q} {C : Cut L ε}
set_option maxHeartbeats 800000
namespace Gluing

section
variable {X : Type v} {Y : Type w} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {s : Set (ModelData.Euclidean m)}
  {i : X → E} {j : Y → F} {b : s → X} {c : s → Y} {x : s}

lemma transfer (h : ambient i s b x) {g : E → F} {U : Set E}
    (ho : IsOpen U) (hx : i (b x) ∈ U) (hg : ContDiffOn ℝ ∞ g U)
    (eq : g ∘ i ∘ b =ᶠ[𝓝 x] j ∘ c) : ambient j s c x := by
  obtain ⟨V,hV,hy,G,hG,he⟩ := h
  refine ⟨V ∩ G ⁻¹' U,hG.continuousOn.isOpen_inter_preimage hV ho,⟨hy,?_⟩,g ∘ G,
    hg.comp (hG.mono inter_subset_left) (fun _ h => h.2),(he.fun_comp g).trans eq⟩
  change G x.val ∈ U
  rw [show G x.val = i (b x) from he.eq_of_nhds]
  exact hx

lemma euclideanTest {b : s → M} (hb : ContinuousAt b x) (hx : b x ∈ L.e.source) :
    charts S s b x ↔ ambient L.e s b x := by
  obtain ⟨c,hc,sub,U,g,h,ho,hg,hh,eg,eh⟩ := L.smooth
  constructor
  · intro H
    apply transfer (H.2 c hc (sub hx)) ho (eg _ hx).1 hg
    filter_upwards [hb.preimage_mem_nhds (L.e.open_source.mem_nhds hx)] with y hy
    exact (eg _ hy).2
  intro H
  have Hc : ambient (fun z => (c z).val) s b x := by
    apply transfer H L.e.open_target (L.e.map_source hx) hh
    filter_upwards [hb.preimage_mem_nhds (L.e.open_source.mem_nhds hx)] with y hy
    exact (eh _ (L.e.map_source hy)).trans (by rw [L.e.left_inv hy]; rfl)
  refine ⟨hb,fun a ha ha' => ?_⟩
  obtain ⟨V,hV,hxV,G,hG,eG⟩ := chartContDiffAt_of_compatible
    (S.smoothStructure.property.1.2 c hc a ha) (sub hx) ha'
  exact transfer Hc hV hxV hG (eG.comp_tendsto hb)

lemma ambientContinuous (h : ambient i s b x) : ContinuousAt (i ∘ b) x := by
  obtain ⟨V,hV,hy,G,hG,he⟩ := h
  exact ((hG.continuousOn.continuousAt (hV.mem_nhds hy)).comp
    continuous_subtype_val.continuousAt).congr he

lemma blockTest (I : Input L ε d) {r : X → Handle k q} {b : s → X} :
    ambient (incl ∘ r) s b x ↔ charts S s (attach L ε ∘ r ∘ b) x := by
  have he : IsEmbedding (incl (k := k) (q := q)) :=
    IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  have hcont (h : ambient (incl ∘ r) s b x) : ContinuousAt (attach L ε ∘ r ∘ b) x :=
    I.block.embedding.continuous.continuousAt.comp
      (he.isInducing.continuousAt_iff.mpr (ambientContinuous h))
  constructor
  · intro h
    apply (euclideanTest (hcont h) (member I.pos I.block.fits _)).mpr
    apply transfer h isOpen_univ (mem_univ _) (scaleSmooth I.pos).contDiffOn
    exact Eventually.of_forall fun _ => (coords I.pos I.block.fits _).symm
  · intro h
    apply transfer ((euclideanTest h.1 (member I.pos I.block.fits _)).mp h)
      isOpen_univ (mem_univ _) (unscaleSmooth I.pos).contDiffOn
    exact Eventually.of_forall fun y => by
      simp only [Function.comp_apply,coords I.pos I.block.fits,unscale_scale I.pos]
end

variable (I : Input L ε d) (D : Stages L ε C)

include I in
lemma wallHeight (z : Wall k q) : f (attach L ε (wall z)) = f p - ε :=
  (I.block.wallEq _).mpr ⟨z,rfl⟩

def foot (z : Wall k q) : D.A.body.X :=
  Classical.choose (show attach L ε (wall z) ∈ range D.A.i by
    rw [D.A.image]
    exact (wallHeight I z).le)

lemma foot_eq (z : Wall k q) : D.A.i (foot I D z) = attach L ε (wall z) :=
  Classical.choose_spec (show attach L ε (wall z) ∈ range D.A.i by
    rw [D.A.image]
    exact (wallHeight I z).le)

include I in
lemma levelFrontier {x : M} (hm : x ∈ L.e.source) (hz : f x = f p - ε) :
    x ∈ frontier (sublevel f (f p - ε)) := by
  let v := L.e (x)
  have ht : v ∈ L.e.target := L.e.map_source hm
  have he : f p - ε = f p - ‖v.1‖^2 + ‖v.2‖^2 :=
    hz.symm.trans (L.form _ hm)
  let g := fun t : ℝ => (t • v.1,v.2)
  have h1 : g 1 = v := by simp [g]
  have hg : Tendsto g (𝓝[<] 1) (𝓝 v) := by
    rw [← h1]
    exact (show Continuous g by unfold g; fun_prop).continuousWithinAt
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure (show f _ ≤ _ from hz.le),?_⟩
  have hv := (L.e.symm.continuousAt ht).tendsto.comp hg
  rw [show L.e.symm v = _ from L.e.left_inv hm] at hv
  apply mem_closure_of_tendsto hv
  filter_upwards [hg (L.e.open_target.mem_nhds ht),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t h ht1 ht0
  change f (L.e.symm (g t)) ≤ f p - ε → False
  rw [L.form _ (L.e.map_target h), L.e.right_inv h]
  change f p - ‖t • v.1‖^2 + ‖v.2‖^2 ≤ _ → False
  change 0 < t at ht0
  change t < 1 at ht1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht0,mul_pow]
  have hp : 0 < ‖v.1‖^2 := by linarith [I.pos,sq_nonneg ‖v.2‖]
  intro hle
  nlinarith [mul_pos (show 0 < 1-t^2 by nlinarith) hp]

lemma footFramed : framed D.A.body (foot I D) := by
  refine ⟨I.dim,?_,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    have h : D.A.i (foot I D z) ∈ D.A.i '' boundary D.A.body.smooth := by
      rw [D.A.face,foot_eq]
      exact Or.inr (levelFrontier I (member I.pos I.block.fits _) (wallHeight I z))
    exact (D.A.emb.injective.mem_set_image).mp h
  · apply D.A.emb.of_comp_iff.mp
    rw [show D.A.i ∘ foot I D = attach L ε ∘ wall from funext (foot_eq I D)]
    apply I.block.embedding.comp
    have hw : IsEmbedding (incl (k := k) (q := q)) :=
      IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
    exact hw.of_comp_iff.mp (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)
  · intro z m s b x _
    rw [D.A.induced _ m s (foot I D ∘ b) x rfl,← Function.comp_assoc,
      show D.A.i ∘ foot I D = attach L ε ∘ wall from funext (foot_eq I D)]
    exact blockTest I (r := wall)

def base (x : D.A.body.X) : unionSet L ε :=
  ⟨D.A.i x, Or.inl (mem_of_mem_of_subset (mem_range_self x) D.A.image.subset)⟩

def piece (L : LocalModel S f p k q) (ε : ℝ) (z : Handle k q) : unionSet L ε :=
  ⟨attach L ε z, Or.inr (mem_range_self z)⟩

include I in
lemma closedBase : IsClosedEmbedding (base D) := by
  apply IsClosedEmbedding.of_comp (show IsEmbedding (Subtype.val : unionSet L ε → M) from .subtypeVal)
  change IsClosedEmbedding D.A.i
  refine ⟨D.A.emb,?_⟩
  rw [D.A.image]
  exact isClosed_le (scalarCont I.smooth) continuous_const

include I in
lemma closedPiece : IsClosedEmbedding (piece L ε) := by
  let := S.topologicalManifold.hausdorff
  apply IsClosedEmbedding.of_comp (show IsEmbedding (Subtype.val : unionSet L ε → M) from .subtypeVal)
  exact ⟨I.block.embedding,I.block.compact.isClosed⟩

def push (H : unionSet L ε ≃ₜ D.W.body.X) : Pushout D.A.body D.W.body (foot I D) where
  old := H ∘ base D
  block := H ∘ piece L ε
  oldEmb := H.isEmbedding.comp (closedBase I D).isEmbedding
  blockEmb := H.isEmbedding.comp (closedPiece I).isEmbedding
  meet := by
    intro x z
    rw [Function.comp_apply,Function.comp_apply,H.injective.eq_iff,Subtype.ext_iff]
    change D.A.i x = attach L ε z ↔ _
    constructor
    · intro h
      have hx : D.A.i x ∈ sublevel f (f p - ε) := mem_of_mem_of_subset (mem_range_self x) D.A.image.subset
      rw [h] at hx
      obtain ⟨w,rfl⟩ := (I.block.wallEq z).mp (le_antisymm hx (I.block.bounds z).1)
      exact ⟨w,D.A.emb.injective ((foot_eq I D w).trans h.symm),rfl⟩
    · rintro ⟨w,rfl,rfl⟩
      exact foot_eq I D w
  quotientMap := by
    have h₁ := H.isClosedEmbedding.comp (closedBase I D)
    have h₂ := H.isClosedEmbedding.comp (closedPiece I)
    apply (isClosedMap_sumElim.mpr ⟨h₁.isClosedMap,h₂.isClosedMap⟩).isQuotientMap
      (continuous_sum_dom.mpr ⟨h₁.continuous,h₂.continuous⟩)
    intro y
    obtain ⟨x,rfl⟩ := H.surjective y
    rcases x.property with hx | ⟨z,hz⟩
    · rw [← D.A.image] at hx
      obtain ⟨w,hw⟩ := hx
      exact ⟨.inl w,congrArg H (Subtype.ext hw)⟩
    · exact ⟨.inr z,congrArg H (Subtype.ext hz)⟩

section Patch
variable {X : Type v} {Y : Type w} {Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {i : X → M} {j : Y → M} {a₁ : Z → X} {a₂ : Z → Y}
  {U V : Set M}

lemma extend (hi : IsEmbedding i) (hj : IsEmbedding j)
    (ha : IsOpenEmbedding a₁) (hb : IsOpenEmbedding a₂)
    (hU : IsClosed U) (sub : U ⊆ V)
    (ra : ∀ x, x ∈ range a₁ ↔ i x ∈ V)
    (outside : ∀ x, i x ∉ V → i x ∈ range j)
    (agree : ∀ z, i (a₁ z) ∉ U → j (a₂ z) = i (a₁ z)) :
    ∃ F : X → Y, Continuous F ∧ (∀ z, F (a₁ z) = a₂ z) ∧ ∀ x, i x ∉ U → j (F x) = i x := by
  have ex (x : X) : ∃ y : Y, (∀ z, a₁ z = x → y = a₂ z) ∧ (i x ∉ U → j y = i x) := by
    by_cases h : i x ∈ V
    · obtain ⟨z,rfl⟩ := (ra x).mpr h
      exact ⟨a₂ z,fun t e => congrArg a₂ (ha.injective e).symm,agree z⟩
    obtain ⟨y,hy⟩ := outside x h
    exact ⟨y,fun t e => (h ((ra x).mp ⟨t,e⟩)).elim,fun _ => hy⟩
  choose F hF using ex
  have e : F ∘ a₁ = a₂ := funext fun z => (hF _).1 z rfl
  refine ⟨F,continuous_iff_continuousAt.mpr ?_,fun z => (hF _).1 z rfl,fun x => (hF x).2⟩
  intro x
  by_cases h : i x ∈ V
  · obtain ⟨z,rfl⟩ := (ra x).mpr h
    apply ha.continuousAt_iff.mp
    rw [e]
    exact hb.continuous.continuousAt
  apply hj.isInducing.continuousAt_iff.mpr
  apply hi.continuous.continuousAt.congr
  filter_upwards [(hU.isOpen_compl.preimage hi.continuous).mem_nhds
    (show x ∈ i ⁻¹' Uᶜ from fun hu => h (sub hu))] with y hy
  exact ((hF y).2 hy).symm

lemma glue (hi : IsEmbedding i) (hj : IsEmbedding j)
    (ha : IsOpenEmbedding a₁) (hb : IsOpenEmbedding a₂)
    (hU : IsClosed U) (sub : U ⊆ V)
    (ra : ∀ x, x ∈ range a₁ ↔ i x ∈ V) (rb : ∀ y, y ∈ range a₂ ↔ j y ∈ V)
    (out : ∀ z ∉ V, z ∈ range i ↔ z ∈ range j)
    (agree : ∀ z, i (a₁ z) ∉ U → j (a₂ z) = i (a₁ z))
    (back : ∀ z, j (a₂ z) ∉ U → i (a₁ z) = j (a₂ z)) :
    ∃ H : X ≃ₜ Y, (∀ z, H (a₁ z) = a₂ z) ∧ ∀ x, i x ∉ U → j (H x) = i x := by
  obtain ⟨F,hF,ef,ff⟩ := extend hi hj ha hb hU sub ra
    (fun x hx => (out _ hx).mp (mem_range_self x)) agree
  obtain ⟨G,hG,eg,gg⟩ := extend hj hi hb ha hU sub rb
    (fun y hy => (out _ hy).mpr (mem_range_self y)) back
  refine ⟨⟨⟨F,G,?_,?_⟩,hF,hG⟩,ef,ff⟩
  · intro x
    by_cases h : i x ∈ V
    · obtain ⟨z,rfl⟩ := (ra x).mpr h
      rw [ef,eg]
    have e := ff x (mt (@sub _) h)
    exact hi.injective ((gg _ (by rw [e]; exact mt (@sub _) h)).trans e)
  · intro y
    by_cases h : j y ∈ V
    · obtain ⟨z,rfl⟩ := (rb y).mpr h
      rw [eg,ef]
    have e := gg y (mt (@sub _) h)
    exact hj.injective ((ff _ (by rw [e]; exact mt (@sub _) h)).trans e)
end Patch

structure Part (S : Manifold n a M) (X : Type v) [TopologicalSpace X] where
  i : X → M
  emb : IsEmbedding i
  plots : Plots X
  test : ∀ z, matchesAt plots (charts S) i z

def dom {A : Set M} (B : Domain S A) : Part S B.body.X :=
  ⟨B.i,B.emb,charts B.body.smooth,B.induced⟩

def diskPart (I : Input L ε d) : Part S (Handle k q) :=
  ⟨attach L ε,I.block.embedding,handlePlots k q,fun _ _ _ _ _ _ => blockTest I (r := id)⟩

section
variable {X : Type v} [TopologicalSpace X] {Z : Type} [TopologicalSpace Z]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma productChart (L : LocalModel S f p k q) (B : Part S X)
    {i : Z → E} (hi : IsEmbedding i) (g : E → Space k q) (h : Space k q → E)
    (fg : ∀ z, g (i z) ∈ L.e.target ∧ h (g (i z)) = i z)
    (sg : ∀ z, ∃ U, IsOpen U ∧ i z ∈ U ∧ ContDiffOn ℝ ∞ g U)
    (sh : ∀ z, ∃ V, IsOpen V ∧ g (i z) ∈ V ∧ ContDiffOn ℝ ∞ h V)
    (j : Z → X) (ej : ∀ z, B.i (j z) = L.e.symm (g (i z)))
    (op : IsOpen (range j)) : openProduct (ambient i) B.plots j := by
  have src (z : Z) : B.i (j z) ∈ L.e.source := by
    rw [ej]; exact L.e.map_target (fg z).1
  have eq (z : Z) : L.e (B.i (j z)) = g (i z) := by
    rw [ej,L.e.right_inv (fg z).1]
  have inv (z : Z) : h (L.e (B.i (j z))) = i z := by rw [eq,(fg z).2]
  have cj : Continuous j := by
    apply B.emb.isInducing.continuous_iff.mpr
    rw [show B.i ∘ j = L.e.symm ∘ g ∘ i from funext ej]
    refine continuous_iff_continuousAt.mpr fun z => ?_
    obtain ⟨U,ho,hz,hg⟩ := sg z
    exact (L.e.symm.continuousAt (fg z).1).comp (f := g ∘ i)
      ((hg.continuousOn.continuousAt (ho.mem_nhds hz)).comp hi.continuous.continuousAt)
  constructor
  · refine ⟨IsEmbedding.mk' _ ?_ ?_,op⟩
    · intro z w e
      apply hi.injective
      rw [← inv z,e,inv]
    intro z
    apply le_antisymm _ (tendsto_iff_comap.mp (cj.continuousAt (x := z)))
    obtain ⟨V,ho,hz,hh⟩ := sh z
    rw [← eq] at hz
    have t := ((hh.continuousOn.continuousAt (ho.mem_nhds hz)).comp (f := L.e ∘ B.i)
      ((L.e.continuousAt (src z)).comp B.emb.continuous.continuousAt)).tendsto.comp
        (tendsto_comap (f := j) (x := 𝓝 (j z)))
    have e : (h ∘ L.e ∘ B.i) ∘ j = i := funext inv
    change Tendsto ((h ∘ L.e ∘ B.i) ∘ j) _ (𝓝 (h (L.e (B.i (j z))))) at t
    rw [e,inv] at t
    exact hi.isInducing.tendsto_nhds_iff.mpr t
  intro z m s b x _
  rw [B.test _ m s (j ∘ b) x rfl]
  obtain ⟨U,ho,hz,hg⟩ := sg (b x)
  obtain ⟨V,hv,hy,hh⟩ := sh (b x)
  rw [← eq] at hy
  constructor
  · intro H
    have cb : ContinuousAt b x := hi.isInducing.continuousAt_iff.mpr (ambientContinuous H)
    apply (euclideanTest ((B.emb.continuous.comp cj).continuousAt.comp cb) (src (b x))).mpr
    exact transfer H ho hz hg (Eventually.of_forall fun y => (eq (b y)).symm)
  · intro H
    exact transfer ((euclideanTest H.1 (src (b x))).mp H) hv hy hh
      (Eventually.of_forall fun y => inv (b y))
end

abbrev Triple (k q : ℕ) := V k × V q × Plane
def unpack (z : Triple k q) : Space k q × Plane := ((z.1,z.2.1),-z.2.2)
def decode (ε : ℝ) (w : Space k q) : Triple k q :=
  ((directions w).1,(directions w).2,-normals ε w)
def point (L : LocalModel S f p k q) (ε : ℝ) (z : Rim k q) (t : Plane) :=
  L.e.symm (polar ε ((z.1.val,z.2.val),-t))

lemma negSquare {t : Plane} {r : ℝ} : -t ∈ square r ↔ t ∈ square r := by
  simp [square]

lemma positive (C : Cut L ε) {t : Plane} (ht : t ∈ square C.r) :
    0 < ε + ε/4 + (-t).2 - (-t).1 ∧ 0 < ε/4 + (-t).2 := by
  obtain ⟨h₁,h₂⟩ := negSquare.mpr ht
  rw [abs_lt] at h₁ h₂
  constructor <;> linarith [C.thin,C.small,C.pos]

lemma polarEq (C : Cut L ε) (z : Rim k q) {t : Plane} (ht : t ∈ square C.r) :
    let v := polar ε ((z.1.val,z.2.val),-t)
    v ∈ L.e.target ∧ decode ε v = (z.1.val,z.2.val,t) := by
  obtain ⟨hx,hy⟩ := positive C ht
  have e : normals ε (polar ε ((z.1.val,z.2.val),-t)) = -t := by
    simp only [normals,polar,scale_sq hx.le,scale_sq hy.le,z.1.property,z.2.property]
    apply Prod.ext <;> dsimp <;> ring
  refine ⟨C.fits _ (e.symm ▸ negSquare.mpr ht),?_⟩
  dsimp only [decode]
  rw [e,neg_neg]
  exact Prod.ext (normalize_sqrt hx _ z.1.property)
    (Prod.ext (normalize_sqrt hy _ z.2.property) rfl)

lemma pointEq (C : Cut L ε) (z : Rim k q) {t : Plane} (ht : t ∈ square C.r) :
    point L ε z t ∈ L.e.source ∧ -normals ε (L.e (point L ε z t)) = t := by
  obtain ⟨h,e⟩ := polarEq C z ht
  refine ⟨L.e.map_target h,?_⟩
  unfold point
  rw [L.e.right_inv h]
  exact congrArg (fun a : Triple k q => a.2.2) e

lemma recover (C : Cut L ε) {x : M} (hx : x ∈ zone L ε C.r) :
    ∃ z : Rim k q, point L ε z (-normals ε (L.e x)) = x := by
  let w := L.e x
  have h := positive C (negSquare.mpr hx.2)
  rw [neg_neg] at h
  simp only [normals] at h
  have hx' : 0 < ‖w.1‖^2 := by unfold w; linarith
  have hy' : 0 < ‖w.2‖^2 := by unfold w; linarith
  have ax : w.1 ≠ 0 := by intro e; simp [e] at hx'
  have ay : w.2 ≠ 0 := by intro e; simp [e] at hy'
  refine ⟨(⟨_,normDir w.1 hx'⟩,⟨_,normDir w.2 hy'⟩),?_⟩
  unfold point
  rw [neg_neg]
  refine Eq.trans (congrArg L.e.symm ?_) (L.e.left_inv hx.1)
  change polar ε (directions w,normals ε w) = w
  simp only [polar,normals,directions,
    show ε + ε/4 + (‖w.2‖^2 - ε/4) - (ε - ‖w.1‖^2 + ‖w.2‖^2) = ‖w.1‖^2 by ring,
    show ε/4 + (‖w.2‖^2 - ε/4) = ‖w.2‖^2 by ring,
    Real.sqrt_sq (norm_nonneg _),smul_inv_smul₀ (norm_ne_zero_iff.mpr ax),
    smul_inv_smul₀ (norm_ne_zero_iff.mpr ay),Prod.mk.eta]

lemma squareOpen (r : ℝ) : IsOpen (square r) :=
  (isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const)

lemma zoneOpen (L : LocalModel S f p k q) (ε r : ℝ) : IsOpen (zone L ε r) :=
  ((show Continuous (normals (k := k) (q := q) ε) by unfold normals; fun_prop).comp_continuousOn
    L.e.continuousOn).isOpen_inter_preimage L.e.open_source (squareOpen r)

lemma polarOn (C : Cut L ε) :
    ContDiffOn ℝ ∞ (polar (k := k) (q := q) ε ∘ unpack)
      {z : Triple k q | z.2.2 ∈ square C.r} := by
  intro z hz
  have h := positive C hz
  exact ((polarSmooth (unpack z) h.1 h.2).comp z
    (show ContDiffAt ℝ ∞ unpack z by unfold unpack; fun_prop)).contDiffWithinAt

lemma decodeOn (C : Cut L ε) :
    ContDiffOn ℝ ∞ (decode (k := k) (q := q) ε) {w | normals ε w ∈ square C.r} := by
  intro w hw
  have h := positive C (negSquare.mpr hw)
  rw [neg_neg] at h
  simp only [normals] at h
  have ax : w.1 ≠ 0 := by intro e; simp [e] at h
  have ay : w.2 ≠ 0 := by intro e; simp [e] at h
  have sx : ContDiffAt ℝ ∞ (@Prod.fst (V k) (V q)) w := contDiffAt_fst
  have sy : ContDiffAt ℝ ∞ (@Prod.snd (V k) (V q)) w := contDiffAt_snd
  exact ((((sx.norm ℝ ax).inv (norm_ne_zero_iff.mpr ax)).smul sx).prodMk
    ((((sy.norm ℝ ay).inv (norm_ne_zero_iff.mpr ay)).smul sy).prodMk
      (((contDiffAt_const.sub (sx.norm_sq ℝ)).add (sy.norm_sq ℝ)).prodMk
        ((sy.norm_sq ℝ).sub contDiffAt_const)).neg)).contDiffWithinAt

def seamIncl {T : Set Plane} (z : Rim k q × T) : Triple k q :=
  (z.1.1.val,z.1.2.val,z.2.val)

lemma seamEmbedding {T : Set Plane} : IsEmbedding (seamIncl (k := k) (q := q) (T := T)) :=
  (Homeomorph.prodAssoc _ _ _).isEmbedding.comp
    ((IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).prodMap IsEmbedding.subtypeVal)

lemma seamChart (C : Cut L ε) {X : Type v} [TopologicalSpace X] (B : Part S X)
    (T : Set Plane) (sub : T ⊆ square C.r)
    (shape : ∀ x ∈ zone L ε C.r, x ∈ range B.i ↔ -normals ε (L.e x) ∈ T) :
    ∃ j : Rim k q × T → X, openProduct (seamPlots k q T) B.plots j ∧
      (∀ z, B.i (j z) = point L ε z.1 z.2.val) ∧ ∀ x, x ∈ range j ↔ B.i x ∈ zone L ε C.r := by
  have hz (z : Rim k q × T) : point L ε z.1 z.2.val ∈ zone L ε C.r := by
    obtain ⟨h,e⟩ := pointEq C z.1 (sub z.2.property)
    exact ⟨h,negSquare.mp (e.symm ▸ sub z.2.property)⟩
  have ex (z : Rim k q × T) : ∃ y, B.i y = point L ε z.1 z.2.val := by
    apply (shape _ (hz z)).mpr
    rw [(pointEq C z.1 (sub z.2.property)).2]
    exact z.2.property
  choose j ej using ex
  have ran (x : X) : x ∈ range j ↔ B.i x ∈ zone L ε C.r := by
    constructor
    · rintro ⟨z,rfl⟩
      rw [ej]; exact hz z
    intro h
    obtain ⟨z,ez⟩ := recover C h
    exact ⟨(z,⟨_,(shape _ h).mp (mem_range_self x)⟩),B.emb.injective ((ej _).trans ez)⟩
  refine ⟨j,?_,ej,ran⟩
  apply productChart L B seamEmbedding (polar ε ∘ unpack) (decode ε)
    (fun z => polarEq C z.1 (sub z.2.property)) _ _ j ej
  · rw [show range j = B.i ⁻¹' zone L ε C.r from Set.ext ran]
    exact (zoneOpen L ε C.r).preimage B.emb.continuous
  · exact fun z => ⟨_,(squareOpen C.r).preimage (continuous_snd.comp continuous_snd),
      sub z.2.property,polarOn C⟩
  · intro z
    refine ⟨_,(squareOpen C.r).preimage (show Continuous (normals (k := k) (q := q) ε) by
      unfold normals; fun_prop),?_,decodeOn C⟩
    apply negSquare.mp
    rw [show -normals ε ((polar ε ∘ unpack) (seamIncl z)) = z.2.val from
      congrArg (fun a : Triple k q => a.2.2) (polarEq C z.1 (sub z.2.property)).2]
    exact sub z.2.property

def supportSet (C : Cut L ε) : Set M :=
  {x | x ∈ L.e.source ∧ |(normals ε (L.e x)).1| ≤ C.s/2 ∧
    |(normals ε (L.e x)).2| ≤ C.s/2}

lemma supportSub (C : Cut L ε) : supportSet C ⊆ zone L ε C.s :=
  fun _ h => ⟨h.1,h.2.1.trans_lt (by linarith [C.pos]),h.2.2.trans_lt (by linarith [C.pos])⟩

lemma zoneSub {r t : ℝ} (h : r ≤ t) : zone L ε r ⊆ zone L ε t :=
  fun _ hx => ⟨hx.1,hx.2.1.trans_le h,hx.2.2.trans_le h⟩

lemma supportClosed (C : Cut L ε) : IsClosed (supportSet C) := by
  let := S.topologicalManifold.hausdorff
  let := compactDirections k q
  let T := {t : Plane | |t.1| ≤ C.s/2 ∧ |t.2| ≤ C.s/2}
  have ct : IsCompact T := by
    rw [show T = Icc (-(C.s/2)) (C.s/2) ×ˢ Icc (-(C.s/2)) (C.s/2) by
      ext; simp only [T,mem_ofPred_eq,mem_prod,mem_Icc,abs_le]]
    exact isCompact_Icc.prod isCompact_Icc
  let := isCompact_iff_compactSpace.mp ct
  let j : Rim k q × T → M := fun z => point L ε z.1 z.2.val
  have sub : T ⊆ square C.r := fun _ h => ⟨h.1.trans_lt (by linarith [C.small,C.pos]),
    h.2.trans_lt (by linarith [C.small,C.pos])⟩
  have cj : Continuous j := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (L.e.symm.continuousAt (polarEq C z.1 (sub z.2.property)).1).comp
      (f := (polar ε ∘ unpack) ∘ seamIncl)
      (((polarOn C).continuousOn.continuousAt
        (((squareOpen C.r).preimage (continuous_snd.comp continuous_snd)).mem_nhds
          (show (seamIncl z).2.2 ∈ square C.r from sub z.2.property))).comp
            seamEmbedding.continuous.continuousAt)
  suffices range j = supportSet C from this ▸ (isCompact_range cj).isClosed
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨h,e⟩ := pointEq C z.1 (sub z.2.property)
    have ht : -normals ε (L.e (j z)) ∈ T := e.symm ▸ z.2.property
    exact ⟨h,by simpa [T] using ht⟩
  · intro h
    obtain ⟨z,e⟩ := recover C (zoneSub C.small.le (supportSub C h))
    exact ⟨(z,⟨-normals ε (L.e x),by simpa [T] using h.2⟩),e⟩

def raw (L : LocalModel S f p k q) (ε : ℝ) : Part S (unionSet L ε) :=
  ⟨Subtype.val,.subtypeVal,fun s b x => charts S s (Subtype.val ∘ b) x,fun _ _ _ _ _ _ => Iff.rfl⟩

abbrev rounded (C : Cut L ε) := Corners.rounded (fun w => -C.graph.φ (-w)) C.r

lemma roundedShape (D : Stages L ε C) (x : M) (hx : x ∈ zone L ε C.r) :
    x ∈ range (dom D.W).i ↔ -normals ε (L.e x) ∈ rounded C := by
  change x ∈ range D.W.i ↔ _
  rw [D.W.image,(C.inside x hx).1]
  simp only [rounded,Corners.rounded,mem_ofPred_eq,negSquare,hx.2,true_and,Prod.fst_neg,
    Prod.snd_neg,neg_sub_neg,neg_sub,psi]
  ring_nf
  constructor <;> intro h <;> linarith

include I in
lemma rawShape (C : Cut L ε) (x : M) (hx : x ∈ zone L ε C.r) :
    x ∈ range (raw L ε).i ↔ -normals ε (L.e x) ∈ angle C.r := by
  change x ∈ range (Subtype.val : unionSet L ε → M) ↔ _
  rw [Subtype.range_val,union_iff I.pos I.block hx.1]
  simp only [angle,mem_ofPred_eq,negSquare,hx.2,true_and,Prod.fst_neg,Prod.snd_neg,
    neg_nonneg]
  simp only [normals]
  exact or_congr (by constructor <;> intro h <;> linarith [L.form x hx.1]) (sub_nonpos.symm)

lemma fixedBack (C : Cut L ε) (z : angle C.r) (h : (C.graph.change z).val ∉ square (C.s/2)) :
    (C.graph.change z).val = z.val := by
  let w := C.graph.change z
  have hw : w.val ∈ angle C.r := by
    refine ⟨w.property.1,?_⟩
    by_contra! hn
    have hs := w.property.2
    have hb := C.graph.bounds (-(w.val.1 - w.val.2))
    have big : C.s/2/4 ≤ |-(w.val.1 - w.val.2)| := by
      by_contra! sm
      apply h
      change w.val ∈ square (C.s/2)
      constructor <;> rw [abs_lt] <;> constructor <;> linarith [C.pos]
    dsimp only at hs
    rw [hb.2.2.2 big] at hs
    rcases le_total 0 (-(w.val.1 - w.val.2)) with hh|hh
    · rw [abs_of_nonneg hh] at hs; linarith
    · rw [abs_of_nonpos hh] at hs; linarith
  have e : C.graph.change ⟨w.val,hw⟩ = C.graph.change z :=
    Subtype.ext (C.graph.fixed _ h)
  exact congrArg Subtype.val (C.graph.change.injective e)

lemma pointOff (C : Cut L ε) (z : Rim k q) {t : Plane} (ht : t ∈ square C.r)
    (h : point L ε z t ∉ supportSet C) : t ∉ square (C.s/2) := by
  obtain ⟨hx,he⟩ := pointEq C z ht
  intro hh
  rw [← he,negSquare] at hh
  exact h ⟨hx,hh.1.le,hh.2.le⟩

structure Surgery (D : Stages L ε C) where
  chart : Rim k q × rounded C → D.W.body.X
  prod : openProduct (seamPlots k q (rounded C)) (charts D.W.body.smooth) chart
  eq : ∀ z, D.W.i (chart z) = point L ε z.1 z.2.val
  H : unionSet L ε ≃ₜ D.W.body.X
  onChart : ∀ (x : unionSet L ε) (z : Rim k q) (t : angle C.r),
    x.val = point L ε z t.val → H x = chart (z,C.graph.change t)
  fixed : ∀ x, x.val ∉ supportSet C → D.W.i (H x) = x.val

include I in
lemma surgery : Nonempty (Surgery D) := by
  obtain ⟨a,ha,ea,ra⟩ := seamChart C (raw L ε) (angle C.r) (fun _ h => h.1) (rawShape I C)
  obtain ⟨b,hb,eb,rb⟩ := seamChart C (dom D.W) (rounded C) (fun _ h => h.1) (roundedShape D)
  let E := (Homeomorph.refl (Rim k q)).prodCongr C.graph.change
  have re (y : D.W.body.X) : y ∈ range (b ∘ E) ↔ D.W.i y ∈ zone L ε C.r := by
    rw [range_comp,E.surjective.range_eq,image_univ]; exact rb y
  have out (x : M) (hx : x ∉ zone L ε C.r) :
      x ∈ range (Subtype.val : unionSet L ε → M) ↔ x ∈ range D.W.i := by
    rw [Subtype.range_val,D.W.image]
    exact (C.outside x (fun h => hx (zoneSub C.small.le h))).1.symm
  obtain ⟨H,hH,hf⟩ := glue (show IsEmbedding (Subtype.val : unionSet L ε → M) from .subtypeVal)
    D.W.emb ha.1 (hb.1.comp E.isOpenEmbedding) (supportClosed C)
    ((supportSub C).trans (zoneSub C.small.le)) ra re out (by
      intro z
      change (raw L ε).i (a z) ∉ _ → (dom D.W).i (b (E z)) = (raw L ε).i (a z)
      rw [ea,eb]
      intro h
      exact congrArg (point L ε z.1) (C.graph.fixed z.2 (pointOff C z.1 z.2.property.1 h))) (by
      intro z
      change (dom D.W).i (b (E z)) ∉ _ → (raw L ε).i (a z) = (dom D.W).i (b (E z))
      rw [ea,eb]
      intro h
      exact congrArg (point L ε z.1) (fixedBack C z.2
        (pointOff C z.1 (C.graph.change z.2).property.1 h)).symm)
  refine ⟨b,hb,eb,H,?_,hf⟩
  intro x z t h
  have e : x = a (z,t) := Subtype.ext (h.trans (ea (z,t)).symm)
  rw [e]
  exact hH (z,t)

lemma height {x : M} (hx : x ∈ L.e.source) :
    (-normals ε (L.e x)).1 = f p - ε - f x := by
  rw [L.form x hx]
  simp only [normals,Prod.fst_neg]
  ring

lemma leftShape (D : Stages L ε C) (x : M) (hx : x ∈ zone L ε C.r) :
    x ∈ range (dom D.A).i ↔ -normals ε (L.e x) ∈ leftHalf C.r := by
  change x ∈ range D.A.i ↔ _
  rw [D.A.image]
  change f x ≤ _ ↔ _ ∧ _
  rw [negSquare, and_iff_right hx.2,height hx.1,sub_nonneg]

lemma rightShape (C : Cut L ε) (x : M) (hx : x ∈ zone L ε C.r) :
    x ∈ range (diskPart I).i ↔ -normals ε (L.e x) ∈ quadrant C.r := by
  change x ∈ range (attach L ε) ↔ _
  rw [range_iff I.pos I.block.fits hx.1]
  simp only [quadrant,mem_ofPred_eq,negSquare,hx.2,true_and]
  simp only [normals,region,mem_ofPred_eq,Prod.fst_neg,Prod.snd_neg]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

open private SmoothManifolds.model_inverse_preserves_interior from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Boundary

include I in
lemma modelInterior {x : M} (hx : x ∈ L.e.source) : x ∉ boundary S := by
  obtain ⟨c,hc,sub,U,g,h,ho,hg,hh,eg,eh⟩ := L.smooth
  let E : Space k q ≃L[ℝ] ModelData.Euclidean n := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Space,V,ModelData.Euclidean,Module.finrank_prod,I.dim])
  let y : ModelData.ModelSpace n .euclidean := ⟨E (L.e x),mem_univ _⟩
  have he : E.symm y.val = L.e x := E.symm_apply_apply _
  have ht : E.symm y.val ∈ L.e.target := he.symm ▸ L.e.map_source hx
  have eq : (h ∘ E.symm) y.val = (c x).val := by
    rw [Function.comp_apply,he,eh _ (L.e.map_source hx),L.e.left_inv hx]
  intro hb
  apply (mem_modelFace_iff_not_mem_interior _).mp
    ((intrinsicBoundary_iff_chart S c hc x (sub hx)).mp hb)
  apply SmoothManifolds.model_inverse_preserves_interior y (c x)
    (((hh.contDiffAt (L.e.open_target.mem_nhds ht)).differentiableAt (by simp)).comp
      y.val E.symm.differentiableAt)
    (E.differentiableAt.comp _ ((hg.contDiffAt (ho.mem_nhds (eg _ hx).1)).differentiableAt
      (by simp))) eq
  · filter_upwards [((E.symm.continuous.comp continuous_subtype_val).continuousAt
      (x := y)).preimage_mem_nhds (L.e.open_target.mem_nhds ht)] with z hz
    change E (g (h (E.symm z.val))) = z.val
    change E.symm z.val ∈ L.e.target at hz
    rw [eh _ hz,(eg _ (L.e.map_target hz)).2,L.e.right_inv hz,E.apply_symm_apply]
  · filter_upwards [((E.symm.continuous.comp continuous_subtype_val).continuousAt
      (x := y)).preimage_mem_nhds (L.e.open_target.mem_nhds ht)] with z hz
    change E.symm z.val ∈ L.e.target at hz
    rw [Function.comp_apply,eh _ hz]
    exact (c _).property
  · change y.val ∈ interior (univ : Set (ModelData.Euclidean n))
    simp

include I in
lemma leftFace (x : D.A.body.X) (z : Rim k q) (t : leftHalf C.r)
    (e : D.A.i x = point L ε z t.val) :
    x ∈ boundary D.A.body.smooth ↔ t.val.1 = 0 := by
  have ht := pointEq C z t.property.1
  rw [← e] at ht
  have hh := height (ε := ε) ht.1
  rw [ht.2] at hh
  rw [← D.A.emb.injective.mem_set_image,D.A.face]
  constructor
  · rintro (h|h)
    · exact (modelInterior I ht.1 h.2).elim
    by_contra hn
    have hh' : f (D.A.i x) < f p - ε := by linarith [lt_of_le_of_ne t.property.2 (Ne.symm hn)]
    apply h.2
    exact mem_interior_iff_mem_nhds.mpr
      (mem_of_superset ((isOpen_lt (scalarCont I.smooth) (continuous_const (y := f p - ε))).mem_nhds hh')
        (show {x | f x < f p - ε} ⊆ sublevel f (f p - ε) from fun y hy => show f y ≤ f p - ε from le_of_lt hy))
  · intro h
    exact Or.inr (levelFrontier I ht.1 (by linarith))

lemma centerEq (C : Cut L ε) (z : Rim k q) :
    point L ε z (0,0) = attach L ε (wall (rim z)) := by
  have he : 0 < ε := C.pos.trans (C.small.trans C.below)
  simp only [point,attach,scale,incl,wall,rim,polar,Prod.fst_neg,Prod.snd_neg,neg_zero,
    add_zero,sub_zero,scale_sq (show 0 ≤ ε/4 by positivity),z.2.property,one_pow,mul_one]

variable {D} (R : Surgery D)
include I R in
lemma rounding : ∃ P : Rounding (push I D R.H),
    ∀ x, R.H x ∈ P.zone ↔ x.val ∈ zone L ε C.s := by
  obtain ⟨l,hl,el,_⟩ := seamChart C (dom D.A) (leftHalf C.r) (fun _ h => h.1) (leftShape D)
  obtain ⟨r,hr,er,_⟩ := seamChart C (diskPart I) (quadrant C.r) (fun _ h => h.1) (rightShape I C)
  have eq (z : Rim k q × quadrant C.r) :
      -normals ε (L.e (attach L ε (r z))) = z.2.val := by
    have h := (pointEq C z.1 z.2.property.1).2
    rw [← er z] at h
    exact h
  let P : Rounding (push I D R.H) := {
    radius := C.r
    support := C.s
    pos := C.pos
    small := C.small
    graph := fun w => -C.graph.φ (-w)
    smooth := (C.graph.smooth.comp contDiff_id.neg).neg
    domain := rounded C
    shape := rfl
    change := C.graph.change
    fixed := fun z h => C.graph.fixed z fun hh => h
      ⟨hh.1.trans (by linarith [C.pos]),hh.2.trans (by linarith [C.pos])⟩
    chart := R.chart
    product := R.prod
    left := l
    right := r
    leftProduct := hl
    rightProduct := hr
    leftFace := fun z => leftFace I D _ _ _ (el z)
    rightWall := by
      intro z
      rw [← I.block.wallEq,← eq z,height (member I.pos I.block.fits _),sub_eq_zero,eq_comm]
    rightFree := by
      intro z
      rw [← eq z]
      change ‖(r z).2.val‖ = 1 ↔ -(‖(L.e (attach L ε (r z))).2‖^2 - ε/4) = 0
      rw [neg_eq_zero,sub_eq_zero,free_iff I.pos I.block.fits]
    center := by
      intro z hz
      apply I.block.embedding.injective
      exact (er z).trans (by rw [hz,centerEq C])
    oldChart := fun z => R.onChart (base D (l z)) z.1 _ (el z)
    blockChart := fun z => R.onChart (piece L ε (r z)) z.1 _ (er z) }
  refine ⟨P,fun x => ?_⟩
  constructor
  · rintro ⟨⟨z,t⟩,ht,h⟩
    let u := C.graph.change.symm t
    change u.val ∈ square C.s at ht
    change R.chart (z,t) = R.H x at h
    have hu := pointEq C z u.property.1
    have hm : point L ε z u.val ∈ unionSet L ε := by
      have hzone : point L ε z u.val ∈ zone L ε C.r :=
        ⟨hu.1,negSquare.mp (hu.2.symm ▸ u.property.1)⟩
      have he := (rawShape I C _ hzone).mpr (hu.2.symm ▸ u.property)
      exact (show point L ε z u.val ∈ range (Subtype.val : unionSet L ε → M) from he) |>
        fun hh => by rwa [Subtype.range_val] at hh
    have he := R.onChart ⟨_,hm⟩ z u rfl
    rw [show C.graph.change u = t from C.graph.change.apply_symm_apply t,h] at he
    rw [← R.H.injective he]
    exact ⟨hu.1,negSquare.mp (hu.2.symm ▸ ht)⟩
  · intro hx
    have h := zoneSub C.small.le hx
    obtain ⟨z,ez⟩ := recover C h
    let t : angle C.r := ⟨_,(rawShape I C _ h).mp ⟨x,rfl⟩⟩
    refine ⟨(z,C.graph.change t),?_,(R.onChart x z t ez.symm).symm⟩
    change (C.graph.change.symm (C.graph.change t)).val ∈ square C.s
    rw [Homeomorph.symm_apply_apply]
    exact negSquare.mpr hx.2

lemma germTest {X : Type v} [TopologicalSpace X] (B : Part S X) (i : X → unionSet L ε)
    (ei : ∀ x, (i x).val = B.i x) (x : X) (hx : (i x).val ∉ zone L ε C.s)
    (R : Surgery D) : matchesAt B.plots (charts D.W.body.smooth) (R.H ∘ i) x := by
  intro m s b y e
  rw [B.test _ m s b y rfl,D.W.induced _ m s ((R.H ∘ i) ∘ b) y rfl]
  let F := D.W.i ∘ R.H ∘ i ∘ b
  have hc : ContinuousAt (B.i ∘ b) y ↔ ContinuousAt F y := by
    rw [B.emb.isInducing.continuousAt_iff.symm]
    have emb : IsEmbedding i := by
      apply (show IsEmbedding (Subtype.val : unionSet L ε → M) from .subtypeVal).of_comp_iff.mp
      rw [show Subtype.val ∘ i = B.i from funext ei]
      exact B.emb
    exact (D.W.emb.comp (R.H.isEmbedding.comp emb)).isInducing.continuousAt_iff
  have he (h : ContinuousAt (B.i ∘ b) y) : B.i ∘ b =ᶠ[𝓝 y] F := by
    have hm : (B.i ∘ b) y ∉ supportSet C := by
      rw [Function.comp_apply,e,← ei]
      exact fun h => hx (supportSub C h)
    filter_upwards [h.preimage_mem_nhds ((supportClosed C).isOpen_compl.mem_nhds hm)] with z hz
    exact (ei (b z)).symm.trans (R.fixed _ (by rw [ei]; exact hz)).symm
  have aux {g h : s → M} (eq : g =ᶠ[𝓝 y] h) (H : charts S s g y) : charts S s h y := by
    refine ⟨H.1.congr eq,fun c hc hcy => ?_⟩
    rw [← eq.eq_of_nhds] at hcy
    obtain ⟨U,ho,hy,G,hG,eG⟩ := H.2 c hc hcy
    exact ⟨U,ho,hy,G,hG,eG.trans (eq.fun_comp (fun z => (c z).val))⟩
  exact ⟨fun H => aux (he H.1) H,fun H => aux (he (hc.mpr H.1)).symm H⟩

abbrev Rad (k q : ℕ) := V k × V q × ℝ
def wallIncl (z : Wall k q) : Space k q := (z.1.val,z.2.val)
def radialIn (σ : ℝ) (u : Rad k q) : Space k q := ((1 + σ*u.2.2) • u.1,u.2.1)
def radialOut (σ : ℝ) (w : Space k q) : Rad k q :=
  (‖w.1‖⁻¹ • w.1,w.2,σ*(‖w.1‖ - 1))

lemma radialInv (σ : ℝ) (hσ : σ^2 = 1) (w : Wall k q) (t : ℝ) (ht : 0 < 1 + σ*t) :
    radialOut σ (radialIn σ (w.1.val,w.2.val,t)) = (w.1.val,w.2.val,t) := by
  simp only [radialOut,radialIn,norm_smul,Real.norm_eq_abs,abs_of_pos ht,w.1.property,
    mul_one,inv_smul_smul₀ ht.ne']
  congr 2
  linear_combination t * hσ

lemma radialSmooth (σ : ℝ) :
    ContDiffOn ℝ ∞ (radialOut (k := k) (q := q) σ) {w | w.1 ≠ 0} := by
  intro w h
  have hx : ContDiffAt ℝ ∞ (@Prod.fst (V k) (V q)) w := contDiffAt_fst
  have hn := hx.norm ℝ h
  exact (((hn.inv (norm_ne_zero_iff.mpr h)).smul hx).prodMk
    (contDiffAt_snd.prodMk (contDiffAt_const.mul (hn.sub contDiffAt_const)))).contDiffWithinAt

def ray (L : LocalModel S f p k q) (ε : ℝ) (w : Wall k q) (t : ℝ) :=
  L.e.symm (scale ε ((1+t) • w.1.val,w.2.val))

structure Window (C : Cut L ε) where
  U : Set (Wall k q)
  r : ℝ
  op : IsOpen U
  pos : 0 < r
  small : r < 1
  inner : ∀ z ∈ U, ‖z.2.val‖ < 1
  fits : ∀ z ∈ U, ∀ t : ℝ, |t| < r →
    scale ε ((1+t) • z.1.val,z.2.val) ∈ L.e.target
  off : ∀ z ∈ U, ∀ t : ℝ, |t| < r → ray L ε z t ∉ supportSet C

include I in
lemma window (C : Cut L ε) (z : Wall k q) (h : attach L ε (wall z) ∉ zone L ε C.s) :
    ∃ W : Window C, z ∈ W.U := by
  have hm := member I.pos I.block.fits (wall z)
  have hi : ‖z.2.val‖ < 1 := by
    apply lt_of_le_of_ne z.2.property
    intro he
    apply h
    have h₁ := height (ε := ε) hm
    rw [wallHeight I,sub_self] at h₁
    have h₂ := (free_iff I.pos I.block.fits (wall z)).mpr he
    refine ⟨hm,negSquare.mp ⟨by rw [h₁,abs_zero]; exact C.pos,?_⟩⟩
    simp only [Prod.snd_neg,normals,h₂,sub_self,neg_zero,abs_zero]
    exact C.pos
  let G : Wall k q × ℝ → Space k q := fun w => scale ε ((1+w.2) • w.1.1.val,w.1.2.val)
  have cg : Continuous G := (scaleSmooth I.pos).continuous.comp (by fun_prop)
  have ge : G (z,0) = scale ε (incl (wall z)) := by simp [G,incl,wall]
  have ht : G (z,0) ∈ L.e.target := ge.symm ▸ I.block.fits (inside I.pos (wall z))
  have hs : (L.e.symm ∘ G) (z,0) ∉ supportSet C := by
    rw [Function.comp_apply,ge]
    exact fun a => h (supportSub C a)
  have H := inter_mem (cg.continuousAt.preimage_mem_nhds (L.e.open_target.mem_nhds ht))
    (((L.e.symm.continuousAt ht).comp cg.continuousAt).preimage_mem_nhds
      ((supportClosed C).isOpen_compl.mem_nhds hs))
  obtain ⟨u,v,hu,hz,hv,h0,sub⟩ := mem_nhds_prod_iff'.mp H
  obtain ⟨r,hr,subr⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds h0)
  have aux (w : Wall k q) (hw : w ∈ u) (t : ℝ) (ht : |t| < min r (1/2)) :=
    sub (show (w,t) ∈ u ×ˢ v from ⟨hw,subr (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero]; exact (lt_min_iff.mp ht).1)⟩)
  exact ⟨⟨u ∩ {w | ‖w.2.val‖ < 1},min r (1/2),hu.inter (isOpen_lt (by fun_prop) continuous_const),
    by positivity,lt_of_le_of_lt (min_le_right _ _) (by norm_num),fun _ h => h.2,
    fun w hw t ht => (aux w hw.1 t ht).1,fun w hw t ht => (aux w hw.1 t ht).2⟩,hz,hi⟩

variable (W : Window C)

def tube := {v : Space k q | ∃ w ∈ W.U, ∃ t : ℝ, |t| < W.r ∧
  v = ((1+t) • w.1.val,w.2.val)}

lemma rayNorm {w : Wall k q} {t : ℝ} (ht : |t| < W.r) :
    ‖(1+t) • w.1.val‖ = 1+t := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith [(abs_lt.mp ht).1,W.small]),
    w.1.property,mul_one]

lemma tubeOpen : IsOpen (tube W) := by
  have emb : IsEmbedding (wallIncl (k := k) (q := q)) :=
    IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  obtain ⟨V,hV,eV⟩ := emb.isInducing.isOpen_iff.mp W.op
  let F : Space k q → Space k q := fun w => (‖w.1‖⁻¹ • w.1,w.2)
  let A := {v : Space k q | |‖v.1‖ - 1| < W.r ∧ ‖v.2‖ < 1}
  have nz (v : Space k q) (hv : v ∈ A) : v.1 ≠ 0 := by
    intro e
    have hh := (abs_lt.mp hv.1).1
    rw [e,norm_zero] at hh
    linarith [W.small]
  have ca : ContinuousOn F A :=
    (((continuous_fst.norm.continuousOn.inv₀ (fun v hv => norm_ne_zero_iff.mpr (nz v hv))).smul
        continuous_fst.continuousOn).prodMk continuous_snd.continuousOn)
  suffices tube W = A ∩ F ⁻¹' V by
    rw [this]
    exact ca.isOpen_inter_preimage
      ((isOpen_lt (show Continuous (fun v : Space k q => |‖v.1‖ - 1|) by fun_prop) continuous_const).inter
        (isOpen_lt (show Continuous (fun v : Space k q => ‖v.2‖) by fun_prop) continuous_const)) hV
  ext v
  constructor
  · rintro ⟨w,hw,t,ht,rfl⟩
    have h := rayNorm W (w := w) ht
    refine ⟨⟨by simpa only [h,add_sub_cancel_left] using ht,W.inner w hw⟩,?_⟩
    rw [← eV] at hw
    change F _ ∈ V
    unfold F
    dsimp only
    rw [h,inv_smul_smul₀ (by linarith [(abs_lt.mp ht).1,W.small] : (1+t) ≠ 0)]
    exact hw
  · rintro ⟨hv,h⟩
    let w : Wall k q := (⟨_,normDir v.1 (sq_pos_of_pos (norm_pos_iff.mpr (nz v hv)))⟩,⟨v.2,hv.2.le⟩)
    refine ⟨w,by rw [← eV]; exact h,‖v.1‖-1,hv.1,?_⟩
    simp only [w,show 1 + (‖v.1‖ - 1) = ‖v.1‖ by ring,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr (nz v hv)),Prod.mk.eta]

def bandIncl {U : Set (Wall k q)} {T : Set ℝ} (p : U × T) : Rad k q :=
  (p.1.val.1.val,p.1.val.2.val,p.2.val)

lemma bandEmbedding {U : Set (Wall k q)} {T : Set ℝ} :
    IsEmbedding (bandIncl (U := U) (T := T)) :=
  (Homeomorph.prodAssoc _ _ _).isEmbedding.comp
    (((IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).comp
      IsEmbedding.subtypeVal).prodMap IsEmbedding.subtypeVal)

include I in
lemma bandChart {X : Type v} [TopologicalSpace X] (B : Part S X)
    (σ : ℝ) (hs : σ = 1 ∨ σ = -1) (T : Set ℝ) (sub : ∀ t ∈ T, |t| < W.r)
    (shape : ∀ w ∈ W.U, ∀ t : ℝ, |t| < W.r → (ray L ε w t ∈ range B.i ↔ σ*t ∈ T)) :
    ∃ j : W.U × T → X, openProduct (ambient bandIncl) B.plots j ∧
      ∀ z, B.i (j z) = ray L ε z.1.val (σ*z.2.val) := by
  have sq : σ^2 = 1 := by rcases hs with rfl|rfl <;> norm_num
  have mul (t : ℝ) : σ*(σ*t) = t := by rw [← mul_assoc,← pow_two,sq,one_mul]
  have lt (t : ℝ) (ht : t ∈ T) : |σ*t| < W.r := by
    rcases hs with rfl|rfl <;> simpa using sub t ht
  have ex (z : W.U × T) : ∃ x, B.i x = ray L ε z.1.val (σ*z.2.val) :=
    (shape _ z.1.property _ (lt _ z.2.property)).mpr (by rw [mul]; exact z.2.property)
  choose j ej using ex
  let g := scale (k := k) (q := q) ε ∘ radialIn σ
  let h := radialOut (k := k) (q := q) σ ∘ unscale ε
  have fit (z : W.U × T) : g (bandIncl z) ∈ L.e.target :=
    W.fits _ z.1.property _ (lt _ z.2.property)
  refine ⟨j,?_,ej⟩
  apply productChart L B bandEmbedding g h _ _ _ j ej
  · let A := {x : M | x ∈ L.e.source ∧ unscale ε (L.e x) ∈ tube W}
    have op : IsOpen A := ((unscaleSmooth I.pos).continuous.comp_continuousOn
      L.e.continuousOn).isOpen_inter_preimage L.e.open_source (tubeOpen W)
    suffices range j = B.i ⁻¹' A by rw [this]; exact op.preimage B.emb.continuous
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      change B.i (j z) ∈ A
      rw [ej]
      have ht := W.fits _ z.1.property _ (lt _ z.2.property)
      refine ⟨L.e.map_target ht,z.1.val,z.1.property,_,lt _ z.2.property,?_⟩
      unfold ray
      rw [L.e.right_inv ht,unscale_scale I.pos]
    · rintro ⟨hx,w,hw,t,ht,e⟩
      have he : ray L ε w t = B.i x := by
        unfold ray
        rw [← e,scale_unscale I.pos,L.e.left_inv hx]
      have hm := (shape w hw t ht).mp (by rw [he]; exact mem_range_self x)
      refine ⟨(⟨w,hw⟩,⟨σ*t,hm⟩),B.emb.injective ?_⟩
      rw [ej]
      dsimp only
      rw [mul,he]
  · intro z
    refine ⟨fit z,?_⟩
    unfold g h
    rw [Function.comp_apply,Function.comp_apply,unscale_scale I.pos]
    exact radialInv σ sq z.1.val z.2.val (by linarith [(abs_lt.mp (lt _ z.2.property)).1,W.small])
  · intro z
    exact ⟨univ,isOpen_univ,mem_univ _,((scaleSmooth I.pos).comp
      (show ContDiff ℝ ∞ (radialIn (k := k) (q := q) σ) by unfold radialIn; fun_prop)).contDiffOn⟩
  · intro z
    have op : IsOpen {w : Space k q | w.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
    refine ⟨_,op.preimage (unscaleSmooth I.pos).continuous,?_,
      (radialSmooth σ).comp (unscaleSmooth I.pos).contDiffOn (fun _ h => h)⟩
    change (unscale ε (scale ε _)).1 ≠ 0
    rw [unscale_scale I.pos]
    apply norm_ne_zero_iff.mp
    rw [show ‖(radialIn σ (bandIncl z)).1‖ = _ from rayNorm W (w := z.1.val) (lt _ z.2.property)]
    change 1 + σ*z.2.val ≠ 0
    linarith [(abs_lt.mp (lt _ z.2.property)).1,W.small]

include I in
lemma raySides (w : Wall k q) (hw : w ∈ W.U) (t : ℝ) (ht : |t| < W.r) :
    (ray L ε w t ∈ sublevel f (f p - ε) ↔ 0 ≤ t) ∧
    (ray L ε w t ∈ range (attach L ε) ↔ t ≤ 0) := by
  have htgt := W.fits w hw t ht
  have hx : ray L ε w t ∈ L.e.source := L.e.map_target htgt
  have hc : L.e (ray L ε w t) = scale ε ((1+t) • w.1.val,w.2.val) := L.e.right_inv htgt
  have rn := rayNorm W (w := w) ht
  constructor
  · change f _ ≤ _ ↔ _
    rw [L.form _ hx,hc]
    let y := Real.sqrt (ε/4) • w.2.val
    have hpos : 0 < ε + ‖y‖^2 := by linarith [I.pos,sq_nonneg ‖y‖]
    change f p - ‖Real.sqrt (ε + ‖y‖^2) • ((1+t) • w.1.val)‖^2 + ‖y‖^2 ≤ _ ↔ _
    rw [scale_sq hpos.le,rn]
    have eq : f p - (ε + ‖y‖^2) * (1+t)^2 + ‖y‖^2 ≤ f p - ε ↔
        (ε + ‖y‖^2) ≤ (ε + ‖y‖^2) * (1+t)^2 := by constructor <;> intro h <;> linarith
    rw [eq,le_mul_iff_one_le_right hpos]
    constructor <;> intro h <;> nlinarith [(abs_lt.mp ht).1,W.small]
  · rw [range_iff I.pos I.block.fits hx,hc,scale_mem I.pos]
    simp only [rn,w.2.property,and_true]
    constructor <;> intro h <;> linarith

lemma rayZero (L : LocalModel S f p k q) (ε : ℝ) (w : Wall k q) :
    ray L ε w 0 = attach L ε (wall w) := by simp [ray,attach,wall,incl]

lemma signedWall (z : Wall k q) (hz : attach L ε (wall z) ∉ zone L ε C.s) :
    signedPatch (push I D R.H) z := by
  obtain ⟨W,hw⟩ := window I C z hz
  have sub (t : ℝ) (ht : t ∈ Ico 0 W.r) : |t| < W.r := by
    rw [abs_of_nonneg ht.1]; exact ht.2
  obtain ⟨j,hj,ej⟩ := bandChart I W (dom D.W) 1 (.inl rfl) (Ioo (-W.r) W.r)
    (fun _ h => abs_lt.mpr h) (by
      intro w hw t ht
      rw [one_mul,iff_true_intro (show t ∈ Ioo (-W.r) W.r from abs_lt.mp ht),iff_true]
      change _ ∈ range D.W.i
      rw [D.W.image]
      apply C.larger
      have h := raySides I W w hw t ht
      exact (le_total 0 t).imp h.1.mpr h.2.mpr)
  obtain ⟨l,hl,el⟩ := bandChart I W (dom D.A) 1 (.inl rfl) (Ico 0 W.r) sub (by
    intro w hw t ht
    change _ ∈ range D.A.i ↔ _
    rw [D.A.image,(raySides I W w hw t ht).1,one_mul,mem_Ico,and_iff_left (abs_lt.mp ht).2])
  obtain ⟨b,hb,eb⟩ := bandChart I W (diskPart I) (-1) (.inr rfl) (Ico 0 W.r) sub (by
    intro w hw t ht
    change _ ∈ range (attach L ε) ↔ _
    rw [(raySides I W w hw t ht).2,neg_one_mul,mem_Ico,and_iff_left
      (show -t < W.r by linarith [(abs_lt.mp ht).1]),neg_nonneg])
  change ∀ a, D.W.i (j a) = _ at ej
  change ∀ a, D.A.i (l a) = _ at el
  change ∀ a, attach L ε (b a) = _ at eb
  simp only [one_mul] at ej el
  simp only [neg_one_mul] at eb
  refine ⟨W.U,W.r,W.op,hw,W.pos,fun _ h => W.inner _ h,j,l,b,hj,hl,hb,?_,?_⟩
  · intro a ha
    constructor
    · apply D.A.emb.injective
      rw [el,ha,rayZero,foot_eq]
    · apply I.block.embedding.injective
      rw [eb,ha,neg_zero,rayZero]
  intro a t ht
  constructor
  · apply D.W.emb.injective
    change D.W.i (j _) = D.W.i (R.H (base D (l a)))
    rw [ej,R.fixed]
    · change ray L ε a.1.val t.val = D.A.i (l a)
      rw [el,ht]
    · change D.A.i (l a) ∉ _
      rw [el]
      exact W.off _ a.1.property _ (sub _ a.2.property)
  intro s hs
  apply D.W.emb.injective
  change D.W.i (j _) = D.W.i (R.H (piece L ε (b a)))
  rw [ej,R.fixed]
  · change ray L ε a.1.val s.val = attach L ε (b a)
    rw [eb,ht,hs]
  · change attach L ε (b a) ∉ _
    rw [eb]
    exact W.off _ a.1.property _ (by rw [abs_neg]; exact sub _ a.2.property)

lemma build (I : Input L ε d) (D : Stages L ε C) : Nonempty (Attached L ε D) := by
  obtain ⟨R⟩ := surgery I D
  obtain ⟨P,hP⟩ := rounding I R
  let step : Attachment D.A.body D.W.body (foot I D) := {
    toPushout := push I D R.H
    foot := footFramed I D
    rounding := P
    original := fun x hx _ => germTest (dom D.A) (base D) (fun _ => rfl) x
      (mt (hP _).mpr hx) R
    added := fun z hz _ => germTest (diskPart I) (piece L ε) (fun _ => rfl) z
      (mt (hP _).mpr hz) R
    glue := by
      intro z hz
      apply signedWall I R z
      rw [← foot_eq I D]
      exact mt (hP (base D (foot I D z))).mpr hz }
  refine ⟨foot I D,foot_eq I D,step,?_,?_⟩
  · intro x hx
    exact ⟨R.fixed (base D x) (fun h => hx (supportSub C h)),mt (hP (base D x)).mp hx⟩
  · intro z hz
    exact R.fixed (piece L ε z) (fun h => hz (supportSub C h))

end Gluing

theorem attachment : attachmentResult.{u} := by
  intro n k q a M _ S f p L ε d I C _ D
  exact Gluing.build I D

end JointTopology.SmoothHandle
