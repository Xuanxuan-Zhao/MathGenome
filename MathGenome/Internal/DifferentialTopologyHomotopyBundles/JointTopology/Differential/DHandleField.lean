import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DHandleField
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHandleBlock
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Flow
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.SmoothHandle
open SmoothManifolds MorseData HandleData HandleBlock Set Topology Filter
  TangentBundleData VectorFieldData MaximalFlowData BundleOperationsData
open scoped ContDiff
universe u
variable {n k q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {f : M → ℝ} {p : M}
  {L : LocalModel S f p k q} {ε d : ℝ} {C : Cut L ε}
set_option maxHeartbeats 800000
namespace Field
lemma zoneOpen (L : LocalModel S f p k q) (ε r : ℝ) : IsOpen (zone L ε r) := by
  apply L.e.isOpen_inter_preimage (s := normals ε ⁻¹' square r)
  exact ((isOpen_lt (continuous_fst.abs) continuous_const).inter
    (isOpen_lt (continuous_snd.abs) continuous_const)).preimage (by unfold normals; fun_prop)

lemma zoneClosure {r s : ℝ} (hr : s < r)
    (fit : ∀ w : Space k q, normals ε w ∈ square r → w ∈ L.e.target) :
    closure (zone L ε s) ⊆ zone L ε r := by
  let := S.topologicalManifold.hausdorff
  let A := {w : Space k q | |(normals ε w).1| ≤ s ∧ |(normals ε w).2| ≤ s}
  have hc : IsClosed A := by
    have h : Continuous (normals (k := k) (q := q) ε) := by unfold normals; fun_prop
    exact (isClosed_le h.fst.abs continuous_const).inter (isClosed_le h.snd.abs continuous_const)
  have ha : IsCompact A := by
    refine (isCompact_closedBall (0 : Space k q) (2*s+2*|ε|+1)).of_isClosed_subset hc ?_
    intro w hw
    obtain ⟨h₁,h₂⟩ := hw
    unfold normals at h₁ h₂
    simp only at h₁ h₂
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    obtain ⟨u,v⟩ := abs_le.mp h₁
    obtain ⟨j,l⟩ := abs_le.mp h₂
    constructor <;> nlinarith [le_abs_self ε,abs_nonneg ε,sq_nonneg (‖w.1‖-1),
      sq_nonneg (‖w.2‖-1)]
  have hs (w) (h : w ∈ A) : normals ε w ∈ square r :=
    ⟨h.1.trans_lt hr,h.2.trans_lt hr⟩
  have ht : A ⊆ L.e.target := fun w h => fit w (hs w h)
  refine (closure_minimal ?_ (ha.image_of_continuousOn
    (L.e.symm.continuousOn.mono ht)).isClosed).trans ?_
  · rintro x ⟨hx,h₁,h₂⟩
    exact ⟨_,⟨h₁.le,h₂.le⟩,L.e.left_inv hx⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact ⟨L.e.map_target (ht hw),by rw [L.e.right_inv (ht hw)]; exact hs w hw⟩

def core (L : LocalModel S f p k q) (ε : ℝ) (C : Cut L ε) :=
  closure (zone L ε C.s) ∪ free L ε

lemma coreGood (I : Input L ε d) (C : Cut L ε) :
    IsClosed (core L ε C) ∧ core L ε C ⊆ {x | x ∈ L.e.source ∧ (L.e x).2 ≠ 0} := by
  refine ⟨isClosed_closure.union (free_closed L I.block),?_⟩
  rintro x (hx|⟨z,hz,rfl⟩)
  · obtain ⟨h,h'⟩ := zoneClosure C.small C.fits hx
    refine ⟨h,fun he => ?_⟩
    have h2 : |‖(L.e x).2‖^2 - ε/4| < C.r := h'.2
    rw [he,norm_zero] at h2
    linarith [(abs_lt.mp h2).1,C.thin]
  · refine ⟨member I.pos I.block.fits z,fun he => ?_⟩
    have h := (free_iff I.pos I.block.fits z).mpr hz
    rw [he,norm_zero] at h
    linarith [I.pos]

def defining (C : Cut L ε) (x : M) (r : M → ℝ) :=
  ∀ᶠ y in 𝓝 x, (y ∈ C.K ↔ 0 ≤ r y) ∧ (y ∈ frontier C.Y ↔ r y = 0)

lemma lowerCases (I : Input L ε d) {x} (hx : x ∈ frontier C.Y)
    (rise : ∀ᶠ y in 𝓝 x, ∃ᶠ z in 𝓝 y, f y < f z) :
    defining C x (fun y => f y - (f p - ε)) ∨
    (x ∈ core L ε C ∧
     (defining C x (fun y => ‖(L.e y).2‖^2 - ε/4) ∨ defining C x (psi L ε C.graph.φ))) := by
  rw [C.lower] at hx
  obtain ⟨hy,hk⟩ := hx
  have hs := C.smaller hk
  have hf := scalarCont I.smooth
  have ht := hf.continuousAt.eventually (gt_mem_nhds (C.strict x hy))
  by_cases h : x ∈ closure (zone L ε C.s)
  · refine Or.inr ⟨Or.inl h,Or.inr ?_⟩
    filter_upwards [(zoneOpen L ε C.r).mem_nhds (zoneClosure C.small C.fits h)] with y hy'
    obtain ⟨ha,hb⟩ := C.inside y hy'
    rw [C.lower,mem_inter_iff,ha,hb,le_antisymm_iff]
    exact ⟨Iff.rfl,Iff.rfl⟩
  have ho := isClosed_closure.isOpen_compl.mem_nhds h
  by_cases hr : x ∈ range (attach L ε)
  · obtain ⟨z,rfl⟩ := hr
    have hz := member I.pos I.block.fits z
    have h1 := shell_radius I.pos I.block hz hs
    have h2 := (inside I.pos z).1
    rw [← coords I.pos I.block.fits] at h2
    have he := le_antisymm h2 h1
    have ha : f p - ε < f (attach L ε z) := by
      refine (I.block.bounds z).1.lt_of_ne fun heq => h (subset_closure ⟨hz,?_⟩)
      have e := L.form _ hz
      simp only [square,mem_ofPred_eq,normals,he]
      constructor <;> rw [abs_lt] <;> constructor <;> linarith [C.pos]
    refine Or.inr ⟨Or.inr ⟨z,(free_iff I.pos I.block.fits z).mp he,rfl⟩,Or.inl ?_⟩
    filter_upwards [ho,ht,L.e.open_source.mem_nhds hz,
      hf.continuousAt.eventually (lt_mem_nhds ha)] with y hn hb he' ha'
    obtain ⟨hu,hk'⟩ := C.outside y (fun h => hn (subset_closure h))
    obtain ⟨_,hs',_⟩ := I.sharp.localShape y he' hb
    rw [C.lower,mem_inter_iff,hu,hk',hs',union_iff I.pos I.block he']
    change f p - ε < f y at ha'
    simp only [normals,not_le.mpr ha',false_or]
    have hh : 0 ≤ ε - ‖(L.e y).1‖^2 + ‖(L.e y).2‖^2 := by linarith [L.form y he']
    simp only [hh,true_and,sub_nonpos,sub_nonneg,le_antisymm_iff]
  · left
    let := S.topologicalManifold.hausdorff
    filter_upwards [rise,ho,ht,I.block.compact.isClosed.isOpen_compl.mem_nhds hr] with y hrise hn hb hr'
    obtain ⟨hu,hk'⟩ := C.outside y (fun h => hn (subset_closure h))
    have eq : y ∈ shell L ε ↔ f p - ε ≤ f y := by
      refine ⟨fun h => (I.sharp.regular y h).1.1,fun h => ?_⟩
      rcases h.eq_or_lt with e|e
      · rw [shell,mem_closure_iff_frequently]
        apply (hrise.and_eventually ((hf.continuousAt.eventually (gt_mem_nhds hb)).and
          (I.block.compact.isClosed.isOpen_compl.eventually_mem hr'))).mono
        intro w hw
        exact ⟨hw.2.1.le,fun h => h.elim (not_le.mpr (e.trans_lt hw.1)) hw.2.2⟩
      · exact subset_closure ⟨hb.le,fun h => h.elim (not_le.mpr e) hr'⟩
    rw [C.lower,mem_inter_iff,hk',hu,eq]
    simp only [unionSet,mem_union,sublevel,mem_ofPred_eq,show y ∉ range (attach L ε) from hr',
      or_false,sub_nonneg,true_and,sub_nonpos,le_antisymm_iff]

open private euclideanInteriorChart euclideanInteriorChart_source from
  MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products

variable {U : Set M}
def restrictChart (o : IsOpen U) (h : Nonempty U) (c : ModelChart n a M) :=
  (euclideanInteriorChart c).subtypeRestr (s := ⟨U,o⟩) h

structure Induced (S : Manifold n a M) (U : Set M) where
  o : IsOpen U
  E : Manifold n .euclidean U
  mem : ∀ h c, c ∈ S.smoothStructure.val → restrictChart o h c ∈ E.smoothStructure.val
  source : ∀ h c, c ∈ S.smoothStructure.val → ∀ x : U, x.val ∈ c.source →
    x ∈ (restrictChart o h c).source

lemma inducedExists (o : IsOpen U) (hd : Disjoint U (boundary S)) :
    Nonempty (Induced S U) := by
  let := S.topologicalManifold.hausdorff
  let := S.topologicalManifold.secondCountable
  let A := {e | ∃ h c, c ∈ S.smoothStructure.val ∧ e = restrictChart o h c}
  have hs (h) (c) (hc : c ∈ S.smoothStructure.val) (x : U) (hx : x.val ∈ c.source) :
      x ∈ (restrictChart o h c).source := by
    rw [restrictChart,OpenPartialHomeomorph.subtypeRestr_source,mem_preimage,
      euclideanInteriorChart_source]
    refine ⟨hx,?_⟩
    by_contra hn
    exact disjoint_left.mp hd x.property ((intrinsicBoundary_iff_chart S c hc x.val hx).mpr
      ((mem_modelFace_iff_not_mem_interior (c x.val)).mpr hn))
  have tr (h j) (c d) (hc : c ∈ S.smoothStructure.val) (hd : d ∈ S.smoothStructure.val)
      (x : U) (hx : x ∈ (restrictChart o h c).source) (hy : x ∈ (restrictChart o j d).source) :
      ChartContDiffAt (⊤ : ℕ∞) (restrictChart o h c) (restrictChart o j d) id x := by
    simp only [restrictChart,OpenPartialHomeomorph.subtypeRestr_source,mem_preimage,
      euclideanInteriorChart_source,mem_inter_iff,mem_ofPred_eq] at hx hy
    exact LocalCoordinateExtension.precomp (h := (Subtype.val : U → M))
      (chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 c hc d hd) hx.1 hy.1)
      continuousAt_subtype_val rfl
  have hA : IsContDiffAtlas (⊤ : ℕ∞) A := by
    constructor
    · intro x
      obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x.val
      exact ⟨_,⟨⟨x⟩,c,hc,rfl⟩,hs ⟨x⟩ c hc x hx⟩
    · rintro _ ⟨h,c,hc,rfl⟩ _ ⟨j,d,hd,rfl⟩
      exact contDiffCompatible_of_germs (tr h j c d hc hd) (tr j h d c hd hc)
  exact ⟨⟨o,⟨⟨inferInstance,inferInstance,_,hA.1⟩,⟨_,maximalExtension_isMaximal hA⟩⟩,
    fun h c hc => subset_maximalExtension hA ⟨h,c,hc,rfl⟩,hs⟩⟩


variable (J : Induced S U)
lemma Induced.plots (z : U) : matchesAt (charts J.E) (charts S) Subtype.val z := by
  intro m s g x _
  constructor
  · rintro ⟨hg,h⟩
    exact ⟨continuousAt_subtype_val.comp hg,fun c hc hx =>
      h _ (J.mem ⟨z⟩ c hc) (J.source ⟨z⟩ c hc _ hx)⟩
  rintro ⟨hg,h⟩
  have hg' : ContinuousAt g x := tendsto_subtype_rng.mpr hg
  refine ⟨hg',?_⟩
  intro e he hx
  obtain ⟨c,hc,hy⟩ := S.smoothStructure.property.1.1 (g x).val
  have tr := chartContDiffAt_of_compatible
    (J.E.smoothStructure.property.1.2 _ (J.mem ⟨z⟩ c hc) e he)
    (J.source ⟨z⟩ c hc _ hy) hx
  have pre : LocalCoordinateExtension (⊤ : ℕ∞) (fun y : s => (c (g y).val).val)
      (fun y => (e (g y)).val) x :=
    LocalCoordinateExtension.precomp (h := g) tr hg' rfl
  exact pre.comp (ι := Subtype.val) (h c hc hy)

lemma Induced.extendsAt (h : Nonempty U) {c : ModelChart n a M} {g : Euclidean n → ℝ}
    {x : U} (he : IsChartExtension S f x.val c g) :
    IsChartExtension J.E (f ∘ Subtype.val) x (restrictChart J.o h c) g := by
  obtain ⟨hc,hx,W,ho,hw,hs,he⟩ := he
  exact ⟨J.mem h c hc,J.source h c hc x hx,W,ho,hw,hs,he.comp_tendsto continuousAt_subtype_val⟩

open FrameData
lemma Induced.pull {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {v : M → V}
    {x : U} (hv : VectorSmoothAt S.smoothStructure.val v x.val) :
    VectorSmoothAt J.E.smoothStructure.val (v ∘ Subtype.val) x := by
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x.val
  obtain ⟨W,ho,hw,g,hs,he⟩ := hv.2 c hc hx
  exact BundleOperations.vectorSmoothAt_of_chart J.E _ x _ (J.mem ⟨x⟩ c hc)
    (J.source ⟨x⟩ c hc x hx) W ho hw g hs (he.comp_tendsto continuousAt_subtype_val)

lemma Induced.smooth (hf : IsSmoothReal S f) : IsSmoothReal J.E (f ∘ Subtype.val) :=
  fun x => (scalarContDiffAt_iff _ _ _ _).mpr (J.pull (v := f) (x := x)
    ((scalarContDiffAt_iff _ _ _ _).mp (hf x.val)))


def radius (L : LocalModel S f p k q) (ε : ℝ) (x : M) := ‖(L.e x).2‖^2 - ε/4

lemma patches (I : Input L ε d) (C : Cut L ε) (h : Nonempty U)
    (reg : ∀ x : U, ¬ IsCritical S f x.val) :
    ∃ (b : U → ℝ) (ι : Type u) (P : ι → Patch J.E (f ∘ Subtype.val)),
      IsSmoothReal J.E b ∧ (∀ x ∈ tsupport b, x.val ∈ L.e.source ∧ (L.e x.val).2 ≠ 0) ∧
      LocallyFinite (fun i => tsupport (P i).weight) ∧
      (∀ x, b x + ∑ᶠ i, (P i).weight x = 1) ∧
      ∀ x : U, x.val ∈ core L ε C → b x = 1 ∧ ∀ i, x ∉ tsupport (P i).weight := by
  classical
  choose c g v W ho hw hv using fun x : U => regularPatch I.smooth x.val (reg x)
  let A : Option U → Set U
    | none => Subtype.val ⁻¹' {x | x ∈ L.e.source ∧ (L.e x).2 ≠ 0}
    | some i => Subtype.val ⁻¹' (W i \ core L ε C)
  have op : ∀ i, IsOpen (A i) := by
    rintro (_|i)
    · exact (L.e.isOpen_inter_preimage (isOpen_ne_fun continuous_snd continuous_const)).preimage
        continuous_subtype_val
    · exact ((ho i).sdiff (coreGood I C).1).preimage continuous_subtype_val
  have cov (x : U) : ∃ i, x ∈ A i := by
    by_cases hx : x.val ∈ core L ε C
    · exact ⟨none,(coreGood I C).2 hx⟩
    exact ⟨some x,hw x,hx⟩
  obtain ⟨ρ,sm,_,lf,sum,sub⟩ := Partition.smoothPartition J.E A op cov
  have valid (i : U) (x) (hx : x ∈ tsupport (ρ (some i))) :=
    hv i x.val (sub (some i) hx).1
  let P : U → Patch J.E (f ∘ Subtype.val) := fun i =>
    ⟨restrictChart J.o h (c i),g i,v i,ρ (some i),sm _,fun x hx => by
      dsimp only
      erw [map_smul,smul_eq_mul,inv_mul_cancel₀ (valid i x hx).2],
      fun x hx => ⟨J.extendsAt h (valid i x hx).1,(valid i x hx).2⟩⟩
  have norm (x) := (split_sum ρ lf x).symm.trans (sum x)
  refine ⟨ρ none,U,P,sm _,fun _ hx => sub none hx,lf.comp_injective (Option.some_injective _),
    norm,?_⟩
  intro x hx
  have off (i) : x ∉ tsupport (ρ (some i)) := fun h => (sub _ h).2 hx
  refine ⟨?_,off⟩
  have zero (i) : ρ (some i) x = 0 := by
    by_contra hn
    exact off i (subset_closure hn)
  simpa [zero] using norm x

lemma asField {B : TangentBundleStructure S} (R : TangentRealization B)
    (Z : ∀ x, TangentSpace S x) (sm : smoothSection R Z) :
    ∃ X : SmoothField B, X.val = Z := by
  let := R.space.topology
  let := B.topology
  exact ⟨⟨Z,manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
    R.space.bundle.totalManifold.smoothStructure.property.1.1 (fun x => ⟨x,Z x⟩)
    (fun z => (⟨z.proj,z.snd⟩ : TangentBundleData.TotalSpace S)) sm R.smooth_to_original⟩,rfl⟩

def acts {N : Type u} [TopologicalSpace N] {E : Manifold n .euclidean N}
    {B : TangentBundleStructure E} (X : SmoothField B) (r : N → ℝ) (x : N) (v : ℝ) :=
  ∀ G : SmoothGerm E x, G.val = Germ.ofFun r → (X.val x).val G = v

lemma build (I : Input L ε d) (C : Cut L ε) (reg : ∀ x : U, ¬ IsCritical S f x.val)
    (B : TangentBundleStructure J.E) :
    ∃ X : SmoothField B, (∀ x, acts X (f ∘ Subtype.val) x 1) ∧
      ∀ x : U, x.val ∈ core L ε C →
        ∃ v, 0 < v ∧ acts X (radius L ε ∘ Subtype.val) x v := by
  classical
  cases isEmpty_or_nonempty U with
  | inl he =>
    exact ⟨⟨fun x => 0,fun x => isEmptyElim x⟩,fun x => isEmptyElim x,fun x => isEmptyElim x⟩
  | inr h =>
    obtain ⟨b,ι,P,hb,hsup,hl,hn,hcore⟩ := patches J I C h reg
    obtain ⟨c,hc,hs,W,g,j,hw,sg,sj,hg,hj⟩ := L.smooth
    obtain ⟨R⟩ := TangentResults.tangent.2 J.E B
    let v := fun y => fderiv ℝ j (L.e y) (radial (L.e y))
    let e := restrictChart J.o h c
    let A := fun x : U => b x • liftVector B e (v ∘ Subtype.val) x
    let Y := fun i x => (P i).weight x • liftVector B (P i).c
      (fun z => (P i).velocity ((P i).c z).val) x
    have vanish (i) (x) (hx : x ∉ tsupport (P i).weight) : Y i x = 0 := by
      have hz : (P i).weight x = 0 := by by_contra hn; exact hx (subset_closure hn)
      simp [Y,hz]
    have sa : smoothSection R A := by
      apply weighted R e b hb
      intro x hx
      obtain ⟨hy,ne⟩ := hsup x hx
      exact ⟨J.mem h c hc,J.source h c hc x (hs hy),
        J.pull (v := v) (radialVelocity hc hs hw sg sj hg hy ne)⟩
    have sy (i) : smoothSection R (Y i) :=
      weighted R _ _ (P i).smooth _ fun x hx =>
        ⟨((P i).valid x hx).1.1,((P i).valid x hx).1.2.1,(P i).smoothVelocity hx⟩
    obtain ⟨X,hX⟩ := asField R _ (smoothSum R _ hl A Y sa sy vanish)
    refine ⟨X,?_,?_⟩
    · intro x G hG
      rw [hX]
      change evalAt G (A x + ∑ᶠ i, Y i x) = 1
      rw [map_add,show evalAt G (∑ᶠ i, Y i x) = _ from ordinary P hl B x G hG,← hn x]
      congr 1
      by_cases hz : b x = 0
      · simp [A,hz]
      obtain ⟨hy,ne⟩ := hsup x (subset_closure hz)
      obtain ⟨he,ht⟩ := transport hc hs hw sg sj hg hj hy
        (fun w => f p - ‖w.1‖^2 + ‖w.2‖^2)
        ((contDiff_const.sub (contDiff_fst.norm_sq ℝ)).add (contDiff_snd.norm_sq ℝ))
        (r := f) (fun y hy => (L.form y hy).symm)
      change b x * (liftVector B e (v ∘ Subtype.val) x).val G = b x
      rw [lift_eval B _ (J.extendsAt h he) G hG]
      change b x * fderiv ℝ _ (c x.val).val (v x.val) = b x
      unfold v
      rw [ht,(radial_deriv _ ne (f p) ε).1,mul_one]
    · intro x hx
      obtain ⟨hy,ne⟩ := (coreGood I C).2 hx
      obtain ⟨one,off⟩ := hcore x hx
      obtain ⟨he,ht⟩ := transport hc hs hw sg sj hg hj hy
        (fun w => ‖w.2‖^2 - ε/4) ((contDiff_snd.norm_sq ℝ).sub contDiff_const)
        (r := radius L ε) (fun _ _ => rfl)
      refine ⟨_,(radial_deriv _ ne (f p) ε).2,?_⟩
      intro G hG
      have eq : X.val x = liftVector B e (v ∘ Subtype.val) x := by
        rw [hX]
        simp [A,one,fun i => vanish i x (off i)]
      rw [eq,lift_eval B _ (J.extendsAt h he) G hG]
      exact ht _

section
variable {N : Type u} [TopologicalSpace N] {E : Manifold n .euclidean N}
    {B : TangentBundleStructure E} {X : SmoothField B} {F : CurveFamily N}
    (H : IsMaximalFamily X F)

include H in
lemma along {r : N → ℝ} {y : N} {t v : ℝ} (ht : t ∈ (F.interval y).carrier)
    (ha : acts X r (F.curve y t) v) (he : ∃ c g, IsChartExtension E r (F.curve y t) c g) :
    HasDerivAt (fun s => r (F.curve y s)) v t := by
  obtain ⟨c,g,he⟩ := he
  have ⟨hc,hx,W,ho,hw,hs,heq⟩ := he
  let x := F.curve y t
  have sr := BundleOperations.vectorSmoothAt_of_chart E r x c hc hx W ho hw g hs heq
  let G : SmoothGerm E x := ⟨Germ.ofFun r,(mem_smoothGermAlgebra_iff E x _).mpr
    ⟨r,(scalarContDiffAt_iff _ _ _ _).mpr sr,rfl⟩⟩
  let w := B.fiberCoordinates.equiv c hc x hx (X.val x)
  have eq : liftVector B c (fun _ => w) x = X.val x := by simp [liftVector,w,hc,show x ∈ c.source from hx]
  have ev := lift_eval B (fun _ => w) he G rfl
  rw [eq,ha G rfl] at ev
  rw [ev]
  have hγ := (H y).2.2.1
  have hc' := hγ.1.continuousAt ((F.interval y).isOpen.mem_nhds ht)
  have hg := ((hs.contDiffAt (ho.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
  exact (hg.comp_hasDerivAt t (hγ.2 t ht c hc hx).2).congr_of_eventuallyEq
    (heq.comp_tendsto hc').symm

include H in
lemma rising (g : N → ℝ) (speed : ∀ y t, t ∈ (F.interval y).carrier →
    HasDerivAt (fun s => g (F.curve y s)) 1 t) (y : N) : ∃ᶠ z in 𝓝 y, g y < g z := by
  by_contra hn
  have hle : ∀ᶠ z in 𝓝 y, g z ≤ g y := (not_frequently.mp hn).mono fun _ h => le_of_not_gt h
  have hc := (H y).2.2.1.1.continuousAt ((F.interval y).isOpen.mem_nhds (H y).1)
  have hm : IsLocalMax (fun s => g (F.curve y s)) 0 := by
    change ∀ᶠ s in 𝓝 (0 : ℝ), g (F.curve y s) ≤ g (F.curve y 0)
    rw [(H y).2.1]
    exact hc.eventually (by rwa [(H y).2.1])
  exact one_ne_zero (hm.hasDerivAt_eq_zero (speed y 0 (H y).1))
end

lemma profileSlope {r s : ℝ} (P : Profile r s) {u v : ℝ → ℝ} {t du dv : ℝ}
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) (hu' : 0 < du) (hv' : 0 < dv) :
    ∃ D, 0 < D ∧ HasDerivAt (fun z => u z + v z - P.φ (u z - v z)) D t := by
  have chain {a b : ℝ → ℝ} {x : ℝ} (ha : HasDerivAt a du x) (hb : HasDerivAt b dv x) :
      HasDerivAt (fun z => a z + b z - P.φ (a z - b z))
        (du + dv - deriv P.φ (a x - b x) * (du - dv)) x :=
    (ha.add hb).sub (((P.smooth.differentiable (by simp)) _).hasDerivAt.comp x (ha.sub hb))
  have lin (a d : ℝ) : HasDerivAt (fun z : ℝ => a + z*d) d 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const d).const_add a
  obtain ⟨D,hD,h⟩ := P.inward (u t) (v t) du dv hu' hv'
  have he := h.unique (chain (lin (u t) du) (lin (v t) dv))
  simp only [zero_mul,add_zero] at he
  exact ⟨_,he ▸ hD,chain hu hv⟩

lemma modelExtension {x : U} (hx : x.val ∈ L.e.source)
    (G : Space k q → ℝ) (hG : ContDiff ℝ ∞ G) :
    ∃ c g, IsChartExtension J.E (fun y => G (L.e y.val)) x c g := by
  obtain ⟨c,hc,hs,W,g,j,hw,sg,sj,hg,hj⟩ := L.smooth
  exact ⟨_,_,J.extendsAt ⟨x⟩ (transport hc hs hw sg sj hg hj hx G hG
    (r := fun y => G (L.e y)) (fun _ _ => rfl)).1⟩

lemma psiExtension (C : Cut L ε) {x : U} (hx : x.val ∈ L.e.source) :
    ∃ c g, IsChartExtension J.E (psi L ε C.graph.φ ∘ Subtype.val) x c g := by
  have h1 : ContDiff ℝ ∞ (fun w : Space k q => (normals ε w).1) :=
    (contDiff_const.sub (contDiff_fst.norm_sq ℝ)).add (contDiff_snd.norm_sq ℝ)
  have h2 : ContDiff ℝ ∞ (fun w : Space k q => (normals ε w).2) :=
    (contDiff_snd.norm_sq ℝ).sub contDiff_const
  exact modelExtension J hx _ ((h1.add h2).sub (C.graph.smooth.comp (h1.sub h2)))

lemma away (C : Cut L ε) {x : M} (hx : x ∈ C.K) (hn : x ∉ frontier C.Y) :
    ∀ᶠ y in 𝓝 x, y ∈ C.K ↔ f y ≤ f p + ε := by
  have hc : x ∉ closure C.Y := fun h => hn ⟨h,fun hi =>
    hn (C.lower.symm ▸ (show x ∈ C.Y ∩ C.K from ⟨interior_subset hi,hx⟩))⟩
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
  change y ∈ C.K ↔ y ∈ sublevel f (f p + ε)
  rw [← C.cover,mem_union,or_iff_right (show y ∉ C.Y from fun h => hy (subset_closure h))]

lemma compactPull {A : Set M} (h : IsCompact A) (hs : A ⊆ U) :
    IsCompact ((Subtype.val : U → M) ⁻¹' A) := by
  rw [IsEmbedding.subtypeVal.isCompact_iff,image_preimage_eq_of_subset
    (show A ⊆ range (Subtype.val : U → M) by rwa [Subtype.range_val])]
  exact h

lemma assembleData (I : Input L ε d) (C : Cut L ε) (sub : C.K ⊆ U)
    {B : TangentBundleStructure J.E} {X : SmoothField B} {F : CurveFamily U}
    (H : IsMaximalFamily X F) (norm : ∀ x, acts X (f ∘ Subtype.val) x 1)
    (rad : ∀ x : U, x.val ∈ core L ε C →
        ∃ v, 0 < v ∧ acts X (radius L ε ∘ Subtype.val) x v) :
    Shell.Data J.E F (Subtype.val ⁻¹' C.K) (Subtype.val ⁻¹' frontier C.Y)
      (f ∘ Subtype.val) (f p + ε) := by
  have fs := J.smooth I.smooth
  have speed (y : U) (t) (ht : t ∈ (F.interval y).carrier) :
      HasDerivAt (fun s => f (F.curve y s).val) 1 t :=
    along H ht (norm _) (HandleBlock.extension fs _)
  have face : frontier C.Y ⊆ C.K := by rw [C.lower]; exact inter_subset_right
  have low : frontier C.Y ⊆ C.Y := by rw [C.lower]; exact inter_subset_left
  refine ⟨compactPull C.compact sub,compactPull
    (C.compact.of_isClosed_subset isClosed_frontier face) (face.trans sub),
    preimage_mono face,fun _ hx => C.strict _ (low hx),
    fun _ hx => (I.sharp.regular _ (C.smaller hx)).1.2,fs,scalarCont fs,speed,
    fun _ hx hn => continuousAt_subtype_val.eventually (away C hx hn),?_⟩
  intro y t ht hx
  let x := F.curve y t
  have hrise : ∀ᶠ z in 𝓝 x.val, ∃ᶠ w in 𝓝 z, f z < f w := by
    have hm := J.o.isOpenEmbedding_subtypeVal.map_nhds_eq
    rw [← hm x,eventually_map]
    apply Eventually.of_forall
    intro z
    rw [← hm z,frequently_map]
    exact rising H (f ∘ Subtype.val) speed z
  rcases lowerCases I (C := C) (x := x.val) hx hrise with h|⟨hc,h⟩
  · refine ⟨fun z => f z.val - (f p - ε),1,one_pos,(speed y t ht).sub_const _,
      continuousAt_subtype_val.eventually h,?_⟩
    obtain ⟨e,g,he,hs,W,ho,hw,hg,eq⟩ := HandleBlock.extension fs x
    exact ⟨e,fun w => g w - (f p - ε),he,hs,W,ho,hw,hg.sub contDiffOn_const,
      eq.sub EventuallyEq.rfl⟩
  obtain ⟨v,hv,ha⟩ := rad x hc
  have hs := ((coreGood I C).2 hc).1
  have ext : ∃ e g, IsChartExtension J.E (radius L ε ∘ Subtype.val) x e g :=
    modelExtension J hs (fun w => ‖w.2‖^2 - ε/4) ((contDiff_snd.norm_sq ℝ).sub contDiff_const)
  have dr := along H ht ha ext
  rcases h with h|h
  · exact ⟨_,v,hv,dr,continuousAt_subtype_val.eventually h,ext⟩
  have du : HasDerivAt (fun z => (normals ε (L.e (F.curve y z).val)).1) 1 t := by
    apply ((speed y t ht).sub_const (f p - ε)).congr_of_eventuallyEq
    have ct := continuousAt_subtype_val.comp
      ((H y).2.2.1.1.continuousAt ((F.interval y).isOpen.mem_nhds ht))
    filter_upwards [ct.eventually (L.e.open_source.eventually_mem hs)] with z hz
    change (F.curve y z).val ∈ L.e.source at hz
    simp only [normals,L.form _ hz]
    ring
  obtain ⟨D,hD,hd⟩ := profileSlope C.graph du dr one_pos hv
  exact ⟨psi L ε C.graph.φ ∘ Subtype.val,D,hD,hd,continuousAt_subtype_val.eventually h,
    psiExtension J C hs⟩

end Field

theorem flowDataExists : flowDataType.{u} := by
  intro n k q a M _ S f p L ε d I C _
  let := S.topologicalManifold.hausdorff
  let U := f ⁻¹' Ioo (f p - d) (f p + d) \ {p}
  have ho : IsOpen U := (isOpen_Ioo.preimage (scalarCont I.smooth)).sdiff isClosed_singleton
  have sub : C.K ⊆ U := by
    intro x hx
    have h := C.smaller hx
    obtain ⟨ha,hb⟩ := (I.sharp.regular x h).1
    refine ⟨⟨by linarith [I.small],by linarith [I.small]⟩,?_⟩
    rintro rfl
    have hr := shell_radius I.pos I.block L.center h
    rw [L.zero] at hr
    simp at hr
    linarith [I.pos]
  have reg (x : M) (hx : x ∈ U) := I.regular x ⟨hx.1.1.le,hx.1.2.le⟩
  have hd : Disjoint U (boundary S) := disjoint_left.mpr fun x hx => (reg x hx).1
  obtain ⟨J⟩ := Field.inducedExists ho hd
  obtain ⟨B⟩ := TangentResults.tangent.1 J.E
  obtain ⟨X,norm,rad⟩ := Field.build J I C
    (fun x h => x.property.2 ((reg x.val x.property).2 h)) B
  obtain ⟨F,H⟩ := MaximalFlow.maximal_family_exists J.E B X
  exact ⟨⟨U,ho,sub,hd,J.E,J.plots,B,X,F,H,Field.assembleData J I C sub H norm rad⟩⟩
end JointTopology.SmoothHandle
