import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTubeSignedSmooth
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCollarCompare
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
noncomputable section
namespace JointTopology.BallTube.SignedCorrection
open HandleData SurgeryData Set SmoothManifolds Filter Topology Sharp
open scoped ContDiff
universe u
lemma compactAngle {k q : ℕ} {r t : ℝ} (h : t < r) :
    IsCompact {x : Rim k q × angle r | |x.2.val.1| ≤ t ∧ |x.2.val.2| ≤ t} := by
  have sp (m : ℕ) : CompactSpace (HandleData.Sphere m) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0 : V m) 1
  have := sp k
  have := sp q
  rw [show {x : Rim k q × angle r | |x.2.val.1| ≤ t ∧ |x.2.val.2| ≤ t} =
      univ ×ˢ {p : angle r | |p.val.1| ≤ t ∧ |p.val.2| ≤ t} by ext; simp]
  apply isCompact_univ.prod
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : Subtype.val '' {p : angle r | |p.val.1| ≤ t ∧ |p.val.2| ≤ t} =
      (Icc (-t) t ×ˢ Icc (-t) t) ∩ {p : Plane | 0 ≤ p.1 ∨ 0 ≤ p.2} := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨abs_le.mp hx.1,abs_le.mp hx.2⟩,x.property.2⟩
    · rintro ⟨⟨hx,hy⟩,hp⟩
      have u := abs_le.mpr hx
      have v := abs_le.mpr hy
      exact ⟨⟨p,⟨u.trans_lt h,v.trans_lt h⟩,hp⟩,⟨u,v⟩,rfl⟩
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const continuous_fst).union (isClosed_le continuous_const continuous_snd))

variable {n k q m : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}
  {J : Pushout W Y a} {K : Pushout W Z a}
  (R : Rounding J) (T : Rounding K)
  {s : Set (ModelData.Euclidean m)} {x : s}

lemma embedding : IsOpenEmbedding (sharp R) :=
  R.product.1.comp ((Homeomorph.refl (Rim k q)).prodCongr R.change).isOpenEmbedding

lemma lift {f : s → Y.X} (hc : ContinuousAt f x) (hx : f x ∈ range (sharp R)) :
    ∃ g : s → Patch k q R.radius, ContinuousAt g x ∧ sharp R ∘ g =ᶠ[𝓝 x] f := by
  have : Nonempty (Patch k q R.radius) := ⟨hx.choose⟩
  let g := Function.invFun (sharp R) ∘ f
  have e : sharp R ∘ g =ᶠ[𝓝 x] f := by
    filter_upwards [hc.eventually ((embedding R).isOpen_range.eventually_mem hx)] with y hy
    exact Function.invFun_eq hy
  exact ⟨g,(embedding R).isInducing.continuousAt_iff.mpr (hc.congr e.symm),e⟩

lemma testAt {f : s → Y.X} (hc : ContinuousAt f x) (H : Plane → Plane)
    {g : s → Patch k q R.radius} (eg : sharp R ∘ g =ᶠ[𝓝 x] f) :
    tests R H s f x ↔ ambient (coord H) s g x := by
  refine ⟨fun h => h.2.2 g eg,fun h => ⟨hc,fun hn => (hn ⟨g x,eg.eq_of_nhds⟩).elim,?_⟩⟩
  intro j ej
  obtain ⟨U,ho,hx,G,hG,eG⟩ := h
  have e : g =ᶠ[𝓝 x] j := (eg.trans ej.symm).mono fun _ h => (embedding R).injective h
  exact ⟨U,ho,hx,G,hG,eG.trans (e.fun_comp (coord H))⟩

lemma exterior {f : s → Y.X} (H : Plane → Plane) (hx : f x ∉ range (sharp R)) :
    tests R H s f x ↔ charts Y.smooth s f x :=
  ⟨fun h => h.2.1 hx,fun h => ⟨h.1,fun _ => h,fun g eg => (hx ⟨g x,eg.eq_of_nhds⟩).elim⟩⟩

lemma ambientCongr {r t : ℝ} {g : s → Patch k q r} {j : s → Patch k q t}
    {H G : Plane → Plane} (e : coord H ∘ g =ᶠ[𝓝 x] coord G ∘ j) :
    ambient (coord H) s g x ↔ ambient (coord G) s j x := by
  constructor <;> rintro ⟨U,ho,hx,F,hF,h⟩
  · exact ⟨U,ho,hx,F,hF,h.trans e⟩
  · exact ⟨U,ho,hx,F,hF,h.trans e.symm⟩

def coreRegion (t : ℝ) : Set Y.X :=
  sharp R '' {p | p.2.val ∈ square t}

lemma inside {F : Y.X ≃ₜ Z.X} {t : ℝ} (h : Aligned R T F t) (ht : t ≤ T.radius)
    {p : Patch k q R.radius} (hp : p.2.val ∈ square t) :
    ∃ b : Patch k q T.radius, p.1 = b.1 ∧ p.2.val = b.2.val ∧ F (sharp R p) = sharp T b := by
  let b : Patch k q T.radius := (p.1,⟨p.2.val,
    ⟨hp.1.trans_le ht,hp.2.trans_le ht⟩,p.2.property.2⟩)
  exact ⟨b,rfl,rfl,h p b hp rfl rfl⟩

lemma leftRange (p : Patch k q R.radius) :
    sharp R p ∈ range J.old ↔ 0 ≤ p.2.val.1 := by
  constructor
  · rintro ⟨x,hx⟩
    by_contra hn
    let v : quadrant R.radius := ⟨p.2.val,p.2.property.1,le_of_not_ge hn,
      p.2.property.2.resolve_left hn⟩
    have e : J.old x = J.block (R.right (p.1,v)) := hx.trans (R.blockChart (p.1,v)).symm
    obtain ⟨z,_,hz⟩ := (J.meet _ _).mp e
    exact hn (le_of_eq ((R.rightWall (p.1,v)).mp ⟨z,hz⟩).symm)
  intro h
  let v : leftHalf R.radius := ⟨p.2.val,p.2.property.1,h⟩
  exact ⟨R.left (p.1,v),R.oldChart _⟩

lemma rightRange (p : Patch k q R.radius) :
    sharp R p ∈ range J.block ↔ p.2.val.1 ≤ 0 ∧ 0 ≤ p.2.val.2 := by
  constructor
  · rintro ⟨b,hb⟩
    let D := {v : Patch k q R.radius | v.2.val.1 ≤ 0 ∧ 0 ≤ v.2.val.2}
    have cp : Continuous (fun v : Patch k q R.radius => v.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have cd : IsClosed D := (isClosed_le cp.fst continuous_const).inter
      (isClosed_le continuous_const cp.snd)
    by_contra hn
    have op := (embedding R).isOpenMap _ cd.isOpen_compl
    let j : unitInterval → Handle k q := fun t =>
      (⟨t.val • b.1.val,by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
        exact (mul_le_of_le_one_right t.property.1 b.1.property).trans t.property.2⟩,b.2)
    have cj : Continuous j :=
      ((continuous_subtype_val.smul continuous_const).subtype_mk _).prodMk continuous_const
    have ej : j 1 = b := Prod.ext (Subtype.ext (one_smul ℝ _)) rfl
    have hv : ∀ᶠ t in 𝓝 (1 : unitInterval), J.block (j t) ∈ sharp R '' Dᶜ :=
      (J.blockEmb.continuous.comp cj).continuousAt.eventually
        (op.eventually_mem ⟨p,hn,by simp only [Function.comp_apply,ej,hb]⟩)
    have : NeBot (𝓝[<] (1 : unitInterval)) :=
      nhdsLT_neBot_of_exists_lt ⟨0,zero_lt_one⟩
    obtain ⟨t,⟨v,hd,ev⟩,ht⟩ := ((hv.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := Iio (1 : unitInterval)))).exists
    have hu : 0 ≤ v.2.val.1 := by
      by_contra h
      exact hd ⟨le_of_not_ge h,v.2.property.2.resolve_left h⟩
    obtain ⟨x,hx⟩ := (leftRange R v).mpr hu
    obtain ⟨z,_,hz⟩ := (J.meet _ _).mp (hx.trans ev)
    have h1 : ‖(j t).1.val‖ = 1 := by rw [← hz]; exact z.1.property
    change ‖t.val • b.1.val‖ = 1 at h1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1] at h1
    exact (show t.val < 1 from ht).not_ge
      (h1 ▸ mul_le_of_le_one_right t.property.1 b.1.property)
  rintro ⟨hu,hv⟩
  let v : quadrant R.radius := ⟨p.2.val,p.2.property.1,hu,hv⟩
  exact ⟨R.right (p.1,v),R.blockChart _⟩

lemma wallRange (p : Patch k q R.radius) :
    sharp R p ∈ range (J.old ∘ a) ↔ p.2.val.1 = 0 ∧ 0 ≤ p.2.val.2 := by
  have h : sharp R p ∈ range (J.old ∘ a) ↔
      sharp R p ∈ range J.old ∧ sharp R p ∈ range J.block := by
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨⟨a z,hz⟩,⟨wall z,((J.meet _ _).mpr ⟨z,rfl,rfl⟩).symm.trans hz⟩⟩
    rintro ⟨⟨x,hx⟩,⟨b,hb⟩⟩
    obtain ⟨z,rfl,_⟩ := (J.meet _ _).mp (hx.trans hb.symm)
    exact ⟨z,hx⟩
  rw [h,leftRange,rightRange,← and_assoc]
  exact and_congr ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩ Iff.rfl

abbrev Edge (k q : ℕ) (r : ℝ) := Rim k q × Ico (0:ℝ) r

def edgePoint (p : Edge k q R.radius) : Patch k q R.radius :=
  (p.1,⟨(0,p.2.val),⟨by simpa using R.pos.trans R.small,by
    change |p.2.val| < R.radius
    rw [abs_of_nonneg p.2.property.1]
    exact p.2.property.2⟩,Or.inl le_rfl⟩)

lemma edgeEmbedding : IsEmbedding (edgePoint R) := by
  let f : Ico (0:ℝ) R.radius → angle R.radius := fun t =>
    ⟨(0,t.val),⟨by simpa using R.pos.trans R.small,by
      change |t.val| < R.radius
      rw [abs_of_nonneg t.property.1]
      exact t.property.2⟩,Or.inl le_rfl⟩
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.of_comp_iff.mp
    ((isEmbedding_prodMkRight (0:ℝ)).comp IsEmbedding.subtypeVal)
  exact IsEmbedding.id.prodMap hf

def edgePlots (k q : ℕ) (r : ℝ) : Plots (Edge k q r) :=
  ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val))

/-- Every rim chart determines an actual collar of the disk boundary in
the parameter wall. The base is the given parametrization of the rim. -/
theorem edgeCollar (ha : framed W a) :
    ∃ i : Edge k q R.radius → Wall k q,
      openProduct (edgePlots k q R.radius) (wallPlots k q) i ∧
      (∀ p, p.2.val = 0 → i p = rim p.1) ∧
      (∀ p, J.old (a (i p)) = sharp R (edgePoint R p)) ∧
      range i = (J.old ∘ a) ⁻¹' range (sharp R) := by
  have e := J.oldEmb.comp ha.2.2.1
  have ex (p : Edge k q R.radius) : sharp R (edgePoint R p) ∈ range (J.old ∘ a) :=
    (wallRange R _).mpr ⟨rfl,p.2.property.1⟩
  choose i ei using ex
  have emb : IsEmbedding i := e.of_comp_iff.mp (by
    rw [show (J.old ∘ a) ∘ i = sharp R ∘ edgePoint R from funext ei]
    exact (embedding R).isEmbedding.comp (edgeEmbedding R))
  have rg : range i = (J.old ∘ a) ⁻¹' range (sharp R) := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨_,(ei p).symm⟩
    rintro ⟨p,hp⟩
    obtain ⟨hu,hv⟩ := (wallRange R p).mp ⟨z,hp.symm⟩
    let v : Edge k q R.radius :=
      (p.1,⟨p.2.val.2,hv,(le_abs_self _).trans_lt p.2.property.1.2⟩)
    have ep : edgePoint R v = p := Prod.ext rfl (Subtype.ext (Prod.ext hu.symm rfl))
    exact ⟨v,e.injective ((ei v).trans ((congrArg (sharp R) ep).trans hp))⟩
  refine ⟨i,⟨⟨emb,by rw [rg]; exact (embedding R).isOpen_range.preimage e.continuous⟩,?_⟩,
    ?_,ei,rg⟩
  · let j : Edge k q R.radius → Rim k q × leftHalf R.radius :=
      fun p => (p.1,⟨(edgePoint R p).2.val,(edgePoint R p).2.property.1,le_rfl⟩)
    have ej : R.left ∘ j = a ∘ i := funext fun p => J.oldEmb.injective
      ((R.oldChart (j p)).trans (ei p).symm)
    intro p m s g x _
    have u := R.leftProduct.2 _ m s (j ∘ g) x rfl
    have v := ha.2.2.2 _ m s (i ∘ g) x rfl
    have ee : R.left ∘ j ∘ g = a ∘ i ∘ g := congrArg (fun f => f ∘ g) ej
    rw [ee] at u
    refine Iff.trans ?_ (u.trans v.symm)
    constructor <;> rintro ⟨U,ho,hx,G,hG,h⟩
    · refine ⟨U,ho,hx,fun y => ((G y).1,(G y).2.1,(0:ℝ),(G y).2.2),
        hG.fst.prodMk (hG.snd.fst.prodMk (contDiffOn_const.prodMk hG.snd.snd)),?_⟩
      exact h.mono fun _ hy => congrArg (fun b => (b.1,b.2.1,(0:ℝ),b.2.2)) hy
    exact ⟨U,ho,hx,fun y => ((G y).1,(G y).2.1,(G y).2.2.2),
      hG.fst.prodMk (hG.snd.fst.prodMk hG.snd.snd.snd),
      h.mono fun _ hy => congrArg (fun b => (b.1,b.2.1,b.2.2.2)) hy⟩
  · intro p hp
    let v : quadrant R.radius :=
      ⟨(edgePoint R p).2.val,(edgePoint R p).2.property.1,le_rfl,p.2.property.1⟩
    have hv : R.right (p.1,v) = wall (rim p.1) := R.center _ (Prod.ext rfl hp)
    apply e.injective
    exact (ei p).trans ((R.blockChart (p.1,v)).symm.trans
      ((congrArg J.block hv).trans ((J.meet _ _).mpr ⟨_,rfl,rfl⟩).symm))

section Sides
variable (P : Attachment W Y a) (Q : Attachment W Z a)

lemma germLift {X V : Type*} [TopologicalSpace X] [TopologicalSpace V]
    {i : X → V} (hi : IsEmbedding i) {f : s → V}
    (hc : ContinuousAt f x) (hu : range i ∈ 𝓝 (f x)) :
    ∃ g : s → X, ContinuousAt g x ∧ i ∘ g =ᶠ[𝓝 x] f := by
  have : Nonempty X := ⟨(show f x ∈ range i from mem_of_mem_nhds hu).choose⟩
  let g := Function.invFun i ∘ f
  have eq : i ∘ g =ᶠ[𝓝 x] f := by
    filter_upwards [hc.eventually hu] with y hy
    exact Function.invFun_eq hy
  exact ⟨g,hi.isInducing.continuousAt_iff.mpr (hc.congr eq.symm),eq⟩

lemma inZoneChart {y : Y.X} (h : y ∈ R.zone) : y ∈ range (sharp R) := by
  obtain ⟨⟨z,p⟩,_,rfl⟩ := h
  exact ⟨(z,R.change.symm p),by simp [sharp]⟩

lemma oldIff {f : s → W.X} (hc : ContinuousAt f x) :
    tests P.rounding id s (P.old ∘ f) x ↔ charts W.smooth s f x := by
  let R := P.rounding
  by_cases h : P.old (f x) ∈ range (sharp R)
  · obtain ⟨⟨z,p⟩,hp⟩ := h
    have hu := (leftRange R (z,p)).mp ⟨f x,hp.symm⟩
    let v : leftHalf R.radius := ⟨p.val,p.property.1,hu⟩
    have hv : R.left (z,v) = f x := P.oldEmb.injective ((R.oldChart (z,v)).trans hp)
    obtain ⟨g,_,eg⟩ := germLift R.leftProduct.1.isEmbedding hc
      (R.leftProduct.1.isOpen_range.mem_nhds ⟨_,hv⟩)
    let j : s → Patch k q R.radius := fun y => ((g y).1,
      ⟨(g y).2.val,(g y).2.property.1,Or.inl (g y).2.property.2⟩)
    have ej : sharp R ∘ j =ᶠ[𝓝 x] P.old ∘ f := eg.mono fun y hy =>
      (R.oldChart (g y)).symm.trans (congrArg P.old hy)
    exact (testAt R (P.oldEmb.continuous.continuousAt.comp hc) id ej).trans
      ((R.leftProduct.2 _ m s g x rfl).trans (DGlue.chartsCongr _ eg))
  by_cases ha : f x ∈ range a
  · obtain ⟨z,hz⟩ := ha
    have hn : P.old (a z) ∉ R.zone := by rw [hz]; exact mt (inZoneChart R) h
    obtain ⟨U,r,_,hu,hr,_,j,l,b,pj,pl,_,base,rel⟩ := P.glue z hn
    let o : U × Ico (0:ℝ) r := (⟨z,hu⟩,⟨0,le_rfl,hr⟩)
    obtain ⟨g,_,eg⟩ := germLift pl.1.isEmbedding hc
      (pl.1.isOpen_range.mem_nhds ⟨o,((base o rfl).1.trans hz)⟩)
    let v : s → Band U r := fun y => ((g y).1,⟨(g y).2.val,
      (neg_lt_zero.mpr hr).trans_le (g y).2.property.1,(g y).2.property.2⟩)
    have ej : j ∘ v =ᶠ[𝓝 x] P.old ∘ f := eg.mono fun y hy =>
      (rel (g y) (v y).2 rfl).1.trans (congrArg P.old hy)
    exact (exterior R id h).trans ((DGlue.chartsCongr _ ej).symm.trans
      ((pj.2 _ m s v x rfl).symm.trans ((pl.2 _ m s g x rfl).trans (DGlue.chartsCongr _ eg))))
  exact (exterior R id h).trans (P.original _ (mt (inZoneChart R) h) ha m s f x rfl).symm

lemma blockIff {f : s → Handle k q} (hc : ContinuousAt f x) :
    tests P.rounding id s (P.block ∘ f) x ↔ handlePlots k q s f x := by
  let R := P.rounding
  by_cases h : P.block (f x) ∈ range (sharp R)
  · obtain ⟨⟨z,p⟩,hp⟩ := h
    obtain ⟨hu,hv⟩ := (rightRange R (z,p)).mp ⟨f x,hp.symm⟩
    let v : quadrant R.radius := ⟨p.val,p.property.1,hu,hv⟩
    have hv : R.right (z,v) = f x := P.blockEmb.injective ((R.blockChart (z,v)).trans hp)
    obtain ⟨g,_,eg⟩ := germLift R.rightProduct.1.isEmbedding hc
      (R.rightProduct.1.isOpen_range.mem_nhds ⟨_,hv⟩)
    let j : s → Patch k q R.radius := fun y => ((g y).1,
      ⟨(g y).2.val,(g y).2.property.1,Or.inr (g y).2.property.2.2⟩)
    have ej : sharp R ∘ j =ᶠ[𝓝 x] P.block ∘ f := eg.mono fun y hy =>
      (R.blockChart (g y)).symm.trans (congrArg P.block hy)
    refine (testAt R (P.blockEmb.continuous.continuousAt.comp hc) id ej).trans
      ((R.rightProduct.2 _ m s g x rfl).trans ?_)
    change handlePlots k q s (R.right ∘ g) x ↔ handlePlots k q s f x
    constructor <;> rintro ⟨U,ho,hx,G,hG,h⟩
    · exact ⟨U,ho,hx,G,hG,h.trans (eg.fun_comp _)⟩
    · exact ⟨U,ho,hx,G,hG,h.trans (eg.symm.fun_comp _)⟩
  by_cases ha : f x ∈ range wall
  · obtain ⟨z,hz⟩ := ha
    have eq : P.old (a z) = P.block (f x) := (P.meet _ _).mpr ⟨z,rfl,hz⟩
    have hn : P.old (a z) ∉ R.zone := by rw [eq]; exact mt (inZoneChart R) h
    obtain ⟨U,r,_,hu,hr,_,j,l,b,pj,_,pb,base,rel⟩ := P.glue z hn
    let o : U × Ico (0:ℝ) r := (⟨z,hu⟩,⟨0,le_rfl,hr⟩)
    obtain ⟨g,_,eg⟩ := germLift pb.1.isEmbedding hc
      (pb.1.isOpen_range.mem_nhds ⟨o,((base o rfl).2.trans hz)⟩)
    let t : s → Ioo (-r) r := fun y => ⟨(g y).2.val,
      (neg_lt_zero.mpr hr).trans_le (g y).2.property.1,(g y).2.property.2⟩
    let v : s → Band U r := fun y => ((g y).1,⟨-(t y).val,
      neg_lt_neg (t y).property.2,neg_lt.mp (t y).property.1⟩)
    have ej : j ∘ v =ᶠ[𝓝 x] P.block ∘ f := eg.mono fun y hy =>
      ((rel (g y) (t y) rfl).2 (v y).2 rfl).trans (congrArg P.block hy)
    refine (exterior R id h).trans ((DGlue.chartsCongr _ ej).symm.trans
      ((pj.2 _ m s v x rfl).symm.trans (Iff.trans ?_ ((pb.2 _ m s g x rfl).trans ?_))))
    · constructor <;> rintro ⟨V,ho,hx,G,hG,e⟩ <;>
        refine ⟨V,ho,hx,fun y => ((G y).1,(G y).2.1,-(G y).2.2),
          hG.fst.prodMk (hG.snd.fst.prodMk hG.snd.snd.neg),?_⟩ <;>
        filter_upwards [e] with y hy <;> simp only [hy,Function.comp_apply,v,t,neg_neg]
    · change handlePlots k q s (b ∘ g) x ↔ handlePlots k q s f x
      constructor <;> rintro ⟨V,ho,hx,G,hG,e⟩
      · exact ⟨V,ho,hx,G,hG,e.trans (eg.fun_comp _)⟩
      · exact ⟨V,ho,hx,G,hG,e.trans (eg.symm.fun_comp _)⟩
  exact (exterior R id h).trans (P.added _ (mt (inZoneChart R) h) ha m s f x rfl).symm

lemma testsCongr {f g : s → Y.X} (he : f =ᶠ[𝓝 x] g) :
    tests R id s f x ↔ tests R id s g x := by
  unfold tests
  rw [he.eq_of_nhds,DGlue.chartsCongr _ he]
  exact and_congr ⟨fun h => h.congr he,fun h => h.congr he.symm⟩
    (and_congr_right fun _ => forall_congr' fun j =>
      imp_congr_left (Iff.intro (fun h => h.trans he) fun h => h.trans he.symm))



variable {F : Y.X ≃ₜ Z.X}

/-- Test a local conjugacy by a common parametrization. This also
applies to signed charts with different collars on either summand. -/
lemma localTest {X : Type*} [TopologicalSpace X] {i : X → Y.X} {p : X}
    (hi : IsOpenEmbedding i)
    (h : ∀ d (s : Set (ModelData.Euclidean d)) (g : s → X) (x : s),
      ContinuousAt g x → g x = p →
      (tests P.rounding id s (i ∘ g) x ↔ tests Q.rounding id s (F ∘ i ∘ g) x)) :
    matchesAt (tests P.rounding id) (tests Q.rounding id) F (i p) := by
  intro d s f x hx
  by_cases hc : ContinuousAt f x
  · obtain ⟨g,cg,eg⟩ := germLift hi.isEmbedding hc (hi.isOpen_range.mem_nhds ⟨p,hx.symm⟩)
    exact (testsCongr _ eg).symm.trans ((h d s g x cg
      (hi.injective (eg.eq_of_nhds.trans hx))).trans (testsCongr _ (eg.fun_comp F)))
  exact iff_of_false (fun h => hc h.1) (fun h => hc (F.isInducing.continuousAt_iff.mpr h.1))

lemma alignedTest {t : ℝ} (ht : t ≤ Q.rounding.radius)
    (h : Aligned P.rounding Q.rounding F t)
    {y : Y.X} (hy : y ∈ coreRegion P.rounding t) :
    matchesAt (tests P.rounding id) (tests Q.rounding id) F y := by
  obtain ⟨p,hp,rfl⟩ := hy
  apply localTest P Q (embedding P.rounding)
  intro d s g x cg gx
  have c := (embedding P.rounding).continuous.continuousAt.comp cg
  have cf := F.continuous.continuousAt.comp c
  obtain ⟨b,_,_,eb⟩ := inside _ _ h ht (show (g x).2.val ∈ square t by rw [gx]; exact hp)
  obtain ⟨j,_,ej⟩ := lift Q.rounding cf ⟨b,eb.symm⟩
  refine (testAt P.rounding c id (g := g) .rfl).trans
    (Iff.trans ?_ (testAt Q.rounding cf id ej).symm)
  apply ambientCongr
  have cp : ContinuousAt (fun y => (g y).2.val) x := continuous_subtype_val.continuousAt.comp cg.snd
  have ho : IsOpen (square t) := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  filter_upwards [cp.eventually (ho.eventually_mem (show (g x).2.val ∈ square t by rw [gx]; exact hp)),ej] with y hy ey
  obtain ⟨v,e₁,e₂,ev⟩ := inside _ _ h ht hy
  have e : j y = v := (embedding Q.rounding).injective (ey.trans ev)
  simp only [Function.comp_apply,coord,e,e₁,e₂]


/-- An open collar chart already in the original atlas remains a chart
of the sharp structure at points beyond the support, with a strict margin. -/
lemma beyond {t : ℝ} (ht : R.support < t) {f : s → Y.X}
    (hx : f x ∉ coreRegion R t) :
    tests R id s f x ↔ charts Y.smooth s f x := by
  by_cases h : f x ∈ range (sharp R)
  · by_cases hc : ContinuousAt f x
    · obtain ⟨g,cg,eg⟩ := lift R hc h
      let j := fun v => ((g v).1,R.change (g v).2)
      have ej : R.chart ∘ j =ᶠ[𝓝 x] f := eg
      refine (testAt R hc id eg).trans (Iff.trans ?_
        ((R.product.2 _ m s j x rfl).trans (DGlue.chartsCongr _ ej)))
      have hn : (g x).2.val ∉ square t := fun v => hx ⟨g x,v,eg.eq_of_nhds⟩
      have cp : ContinuousAt (fun y => (g y).2.val) x := continuous_subtype_val.continuousAt.comp cg.snd
      have hm : R.support < max |(g x).2.val.1| |(g x).2.val.2| :=
        ht.trans_le (le_of_not_gt fun h => hn (max_lt_iff.mp h))
      have ee : coord id ∘ g =ᶠ[𝓝 x] (fun p : Rim k q × R.domain =>
          (p.1.1.val,p.1.2.val,p.2.val)) ∘ j := by
        filter_upwards [((cp.fst.abs.max cp.snd.abs).eventually (lt_mem_nhds hm))] with y hy
        have hp : (g y).2.val ∉ square R.support :=
          fun v => (max_lt v.1 v.2).not_ge (le_of_lt hy)
        simp only [coord,j,Function.comp_apply,id_eq,R.fixed _ hp]
      constructor <;> rintro ⟨U,ho,hx,G,hG,h⟩
      · exact ⟨U,ho,hx,G,hG,h.trans ee⟩
      · exact ⟨U,ho,hx,G,hG,h.trans ee.symm⟩
    exact iff_of_false (fun h => hc h.1) (fun h => hc h.1)
  exact exterior R id h

end Sides

section Panels
variable {X : Type} [TopologicalSpace X]

abbrev Bi (r : ℝ) := Ioo (-r) r

def panelPlots (i : X → Wall k q) (r : ℝ) : Plots (X × Bi r) :=
  pair (fun s f x => wallPlots k q s (i ∘ f) x) (ambient Subtype.val)

structure Panel (P : Attachment W Y a) (z : Wall k q) where
  Base : Type
  [top : TopologicalSpace Base]
  r : ℝ
  pos : 0 < r
  i : Base → Wall k q
  openBase : IsOpenEmbedding i
  center : Base
  mark : i center = z
  j : Base × Bi r → Y.X
  emb : IsOpenEmbedding j
  zero : ∀ b t, t.val = 0 → j (b,t) = P.old (a (i b))
  left : ∀ p, 0 ≤ p.2.val → j p ∈ range P.old
  right : ∀ p, p.2.val ≤ 0 → j p ∈ range P.block
  plots : ∀ᶠ p in 𝓝 (center, (⟨0,neg_lt_zero.mpr pos,pos⟩ : Bi r)),
    ∀ d (s : Set (ModelData.Euclidean d)) (g : s → Base × Bi r) (x : s), g x = p →
      ContinuousAt g x → (panelPlots i r s g x ↔ tests P.rounding id s (j ∘ g) x)

attribute [instance] Panel.top

abbrev Inside (k q : ℕ) (r : ℝ) := Rim k q × Ioo (0 : ℝ) r

def includeInside (r : ℝ) (p : Inside k q r) : Edge k q r :=
  (p.1,⟨p.2.val,p.2.property.1.le,p.2.property.2⟩)

lemma openInside (r : ℝ) : IsOpenEmbedding (includeInside (k := k) (q := q) r) := by
  let i : Ioo (0:ℝ) r → Ico (0:ℝ) r := fun t => ⟨t.val,t.property.1.le,t.property.2⟩
  have h : IsEmbedding i := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  have hr : range i = Subtype.val ⁻¹' Ioi (0:ℝ) := by
    ext t
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property.1
    exact fun ht => ⟨⟨t.val,ht,t.property.2⟩,rfl⟩
  have ho : IsOpenEmbedding i := ⟨h,hr ▸ (isOpen_Ioi.preimage continuous_subtype_val)⟩
  exact IsOpenEmbedding.id.prodMap ho

def strip (r : ℝ) (p : Inside k q r × Bi r) : Patch k q r :=
  (p.1.1,⟨(p.2.val,p.1.2.val),⟨abs_lt.mpr p.2.property,by
    change |p.1.2.val| < r
    rw [abs_of_pos p.1.2.property.1]
    exact p.1.2.property.2⟩,Or.inr p.1.2.property.1.le⟩)

lemma stripOpen (r : ℝ) : IsOpenEmbedding (strip (k := k) (q := q) r) := by
  let i : Patch k q r → Rim k q × Plane := Prod.map id Subtype.val
  have hi : IsEmbedding i := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  let e := (Homeomorph.prodAssoc (Rim k q) (Ioo (0:ℝ) r) (Bi r)).trans
    ((Homeomorph.refl _).prodCongr (Homeomorph.prodComm _ _))
  have h : IsEmbedding (strip (k := k) (q := q) r) := hi.of_comp_iff.mp
    ((IsEmbedding.id.prodMap (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)).comp
      e.isEmbedding)
  have hr : range (strip (k := k) (q := q) r) = {p | 0 < p.2.val.2} := by
    ext p
    constructor
    · rintro ⟨x,rfl⟩
      exact x.1.2.property.1
    intro hp
    exact ⟨((p.1,⟨p.2.val.2,hp,(le_abs_self _).trans_lt p.2.property.1.2⟩),
      ⟨p.2.val.1,abs_lt.mp p.2.property.1.1⟩),rfl⟩
  refine ⟨h,?_⟩
  rw [hr]
  exact isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd).snd

lemma innerPanel (P : Attachment W Y a) {z : Wall k q} (hz : ‖z.2.val‖ < 1)
    (hx : P.old (a z) ∈ range (sharp P.rounding)) : Nonempty (Panel P z) := by
  let R := P.rounding
  obtain ⟨i,pi,base,ei,rg⟩ := edgeCollar R P.foot
  obtain ⟨v,rfl⟩ : z ∈ range i := by rw [rg]; exact hx
  have hv : 0 < v.2.val := lt_of_le_of_ne v.2.property.1 (by
    intro h
    rw [base v h.symm] at hz
    exact hz.ne v.1.2.property)
  let c : Inside k q R.radius := (v.1,⟨v.2.val,hv,v.2.property.2⟩)
  let b := i ∘ includeInside R.radius
  let j := sharp R ∘ strip (k := k) (q := q) R.radius
  refine ⟨⟨Inside k q R.radius,R.radius,R.pos.trans R.small,b,pi.1.comp (openInside _),c,
    rfl,j,(embedding R).comp (stripOpen _),?_,?_,?_,?_⟩⟩
  · intro w t ht
    refine Eq.trans ?_ (ei (includeInside _ w)).symm
    exact congrArg (sharp R) (Prod.ext rfl (Subtype.ext (Prod.ext ht rfl)))
  · exact fun p hp => (leftRange R _).mpr hp
  · exact fun p hp => (rightRange R _).mpr ⟨hp,p.1.2.property.1.le⟩
  refine Eventually.of_forall fun p d s g x _ cg => ?_
  let f := includeInside R.radius ∘ Prod.fst ∘ g
  have ch := (embedding R).continuous.continuousAt.comp ((stripOpen _).continuous.continuousAt.comp cg)
  refine Iff.trans ?_ (testAt R ch id (g := strip _ ∘ g) .rfl).symm
  have he : edgePlots k q R.radius s f x ↔ wallPlots k q s (b ∘ Prod.fst ∘ g) x :=
    pi.2 _ d s f x rfl
  constructor
  · rintro ⟨h,h'⟩
    obtain ⟨U,ho,hx,G,hG,eG⟩ := he.mpr h
    obtain ⟨V,hv,hy,L,hL,eL⟩ := h'
    have u := hG.mono (show U ∩ V ⊆ U from inter_subset_left)
    have w := hL.mono (show U ∩ V ⊆ V from inter_subset_right)
    refine ⟨_,ho.inter hv,⟨hx,hy⟩,fun y => ((G y).1,(G y).2.1,L y,(G y).2.2),
      u.fst.prodMk (u.snd.fst.prodMk (w.prodMk u.snd.snd)),?_⟩
    filter_upwards [eG,eL] with y ey ez
    simp only [ey,ez,Function.comp_apply,coord,id_eq,f,strip,includeInside]
  rintro ⟨U,ho,hx,G,hG,eG⟩
  exact ⟨he.mp ⟨U,ho,hx,fun y => ((G y).1,(G y).2.1,(G y).2.2.2),
    hG.fst.prodMk (hG.snd.fst.prodMk hG.snd.snd.snd),
    eG.mono fun _ h => congrArg (fun t => (t.1,t.2.1,t.2.2.2)) h⟩,
    U,ho,hx,fun y => (G y).2.2.1,hG.snd.snd.fst,eG.mono fun _ h => congrArg (fun t => t.2.2.1) h⟩

lemma panelBand {U : Set (Wall k q)} {r : ℝ} (g : s → Band U r) :
    panelPlots (Subtype.val : U → Wall k q) r s g x ↔ bandPlots U r s g x := by
  constructor
  · rintro ⟨⟨V,ho,hx,G,hG,eG⟩,D,hd,hy,L,hL,eL⟩
    have u := hG.mono (show V ∩ D ⊆ V from inter_subset_left)
    have w := hL.mono (show V ∩ D ⊆ D from inter_subset_right)
    refine ⟨_,ho.inter hd,⟨hx,hy⟩,fun y => ((G y).1,(G y).2,L y),
      u.fst.prodMk (u.snd.prodMk w),?_⟩
    filter_upwards [eG,eL] with y ey ez
    simp only [ey,ez,Function.comp_apply]
  rintro ⟨V,ho,hx,G,hG,eG⟩
  exact ⟨⟨V,ho,hx,fun y => ((G y).1,(G y).2.1),hG.fst.prodMk hG.snd.fst,
    eG.mono fun _ h => congrArg (fun t => (t.1,t.2.1)) h⟩,
    V,ho,hx,fun y => (G y).2.2,hG.snd.snd,eG.mono fun _ h => congrArg (fun t => t.2.2) h⟩

theorem wallPanel (P : Attachment W Y a) (z : Wall k q) (hz : ‖z.2.val‖ < 1) :
    Nonempty (Panel P z) := by
  let R := P.rounding
  by_cases hx : P.old (a z) ∈ range (sharp R)
  · exact innerPanel P hz hx
  obtain ⟨U,r,ho,hu,hr,_,j,l,b,pj,_,_,base,rel⟩ :=
    P.glue z (mt (inZoneChart R) hx)
  have zero (w : U) (t : Bi r) (ht : t.val = 0) : j (w,t) = P.old (a w.val) := by
    let p : U × Ico (0:ℝ) r := (w,⟨0,le_rfl,hr⟩)
    exact (rel p t ht.symm).1.trans (congrArg P.old (base p rfl).1)
  refine ⟨⟨U,r,hr,Subtype.val,ho.isOpenEmbedding_subtypeVal,⟨z,hu⟩,rfl,j,pj.1,
    zero,?_,?_,?_⟩⟩
  · intro p hp
    let w : U × Ico (0:ℝ) r := (p.1,⟨p.2.val,hp,p.2.property.2⟩)
    exact ⟨l w,(rel w p.2 rfl).1.symm⟩
  · intro p hp
    let t : Bi r := ⟨-p.2.val,neg_lt_neg p.2.property.2,neg_lt.mp p.2.property.1⟩
    let w : U × Ico (0:ℝ) r := (p.1,⟨t.val,neg_nonneg.mpr hp,t.property.2⟩)
    exact ⟨b w,((rel w t rfl).2 p.2 (neg_neg _).symm).symm⟩
  obtain ⟨t,st,tr⟩ := exists_between R.small
  let D := {p : Patch k q R.radius | |p.2.val.1| ≤ t ∧ |p.2.val.2| ≤ t}
  have := Y.smooth.topologicalManifold.hausdorff
  have closed : IsClosed (sharp R '' D) :=
    ((compactAngle tr).image (embedding R).continuous).isClosed
  let c : Band U r := (⟨z,hu⟩,⟨0,neg_lt_zero.mpr hr,hr⟩)
  have hn : j c ∉ sharp R '' D := by
    rw [show j c = P.old (a z) from zero _ _ rfl]
    exact fun h => hx (image_subset_range _ _ h)
  filter_upwards [pj.1.continuous.continuousAt.eventually
    (closed.isOpen_compl.eventually_mem hn)] with p hp
  intro d s g x eg _
  have ne : (j ∘ g) x ∉ coreRegion R t := by
    rw [Function.comp_apply,eg]
    rintro ⟨v,hv,ev⟩
    exact hp ⟨v,⟨hv.1.le,hv.2.le⟩,ev⟩
  exact (panelBand g).trans ((pj.2 _ d s g x rfl).trans (beyond R st ne).symm)


variable {P : Attachment W Y a} {Q : Attachment W Z a} {z w : Wall k q}

def Panel.origin (c : Panel P z) : c.Base × Bi c.r :=
  (c.center,⟨0,neg_lt_zero.mpr c.pos,c.pos⟩)

lemma Panel.base (c : Panel P z) : c.j c.origin = P.old (a z) :=
  (c.zero _ _ rfl).trans (congrArg (P.old ∘ a) c.mark)

/-- At a wall point it suffices to identify one signed chart on each
side with the same height and a smooth change of wall parameters. -/
theorem comparePanels (c : Panel P z) (b : Panel Q w)
    (F : Y.X ≃ₜ Z.X) (φ : Wall k q → Wall k q)
    (hφ : matchesAt (wallPlots k q) (wallPlots k q) φ z)
    (e : c.Base × Bi c.r → b.Base × Bi b.r)
    (ce : ContinuousAt e c.origin) (eb : e c.origin = b.origin)
    (h : ∀ᶠ p in 𝓝 c.origin, F (c.j p) = b.j (e p) ∧
      b.i (e p).1 = φ (c.i p.1) ∧ (e p).2.val = p.2.val) :
    matchesAt (tests P.rounding id) (tests Q.rounding id) F (P.old (a z)) := by
  rw [← c.base]
  apply localTest P Q c.emb
  intro d s g x hc hx
  have hp := c.plots.self_of_nhds d s g x hx hc
  have ce' : ContinuousAt e (g x) := hx.symm ▸ ce
  have hq := b.plots.self_of_nhds d s (e ∘ g) x
    ((congrArg e hx).trans eb) (ce'.comp hc)
  have he := hc.eventually (show ∀ᶠ p in 𝓝 (g x), F (c.j p) = b.j (e p) ∧
      b.i (e p).1 = φ (c.i p.1) ∧ (e p).2.val = p.2.val by rw [hx]; exact h)
  have eq : F ∘ c.j ∘ g =ᶠ[𝓝 x] b.j ∘ e ∘ g := he.mono fun _ h => h.1
  refine hp.symm.trans (Iff.trans ?_ (hq.trans (testsCongr _ eq).symm))
  have he₁ : φ ∘ c.i ∘ Prod.fst ∘ g =ᶠ[𝓝 x] b.i ∘ Prod.fst ∘ e ∘ g :=
    he.mono fun _ h => h.2.1.symm
  have he₂ : Subtype.val ∘ Prod.snd ∘ g =ᶠ[𝓝 x] Subtype.val ∘ Prod.snd ∘ e ∘ g :=
    he.mono fun _ h => h.2.2.symm
  refine and_congr ((hφ d s (c.i ∘ Prod.fst ∘ g) x
    (by simp only [Function.comp_apply,hx,Panel.origin,c.mark])).trans ?_) ?_
  · constructor <;> rintro ⟨U,ho,hx,G,hG,h⟩
    · exact ⟨U,ho,hx,G,hG,h.trans (he₁.fun_comp _)⟩
    exact ⟨U,ho,hx,G,hG,h.trans (he₁.symm.fun_comp _)⟩
  constructor <;> rintro ⟨U,ho,hx,G,hG,h⟩
  · exact ⟨U,ho,hx,G,hG,h.trans he₂⟩
  exact ⟨U,ho,hx,G,hG,h.trans he₂.symm⟩

end Panels

section Alignment
variable {P : Attachment W Y a} {Q : Attachment W Z a} {F : Y.X ≃ₜ Z.X}
  {l : W.X ≃ₜ W.X} {r : Handle k q ≃ₜ Handle k q}

lemma alignedOfSides {t : ℝ}
    (eo : F ∘ P.old = Q.old ∘ l) (eb : F ∘ P.block = Q.block ∘ r)
    (hl : ∀ z (p : leftHalf P.rounding.radius) (v : leftHalf Q.rounding.radius),
      p.val ∈ square t → p.val = v.val → l (P.rounding.left (z,p)) = Q.rounding.left (z,v))
    (hr : ∀ z (p : quadrant P.rounding.radius) (v : quadrant Q.rounding.radius),
      p.val ∈ square t → p.val = v.val → r (P.rounding.right (z,p)) = Q.rounding.right (z,v)) :
    Aligned P.rounding Q.rounding F t := by
  rintro ⟨z,p⟩ ⟨y,v⟩ hp (e : z = y) (eq : p.val = v.val)
  subst y
  by_cases h : 0 ≤ p.val.1
  · let u : leftHalf P.rounding.radius := ⟨p.val,p.property.1,h⟩
    let w : leftHalf Q.rounding.radius := ⟨v.val,v.property.1,eq ▸ h⟩
    exact (congrArg F (P.rounding.oldChart (z,u)).symm).trans ((congrFun eo _).trans
      ((congrArg Q.old (hl z u w hp eq)).trans (Q.rounding.oldChart (z,w))))
  have hv := p.property.2.resolve_left h
  let u : quadrant P.rounding.radius := ⟨p.val,p.property.1,le_of_not_ge h,hv⟩
  let w : quadrant Q.rounding.radius := ⟨v.val,v.property.1,eq ▸ le_of_not_ge h,eq ▸ hv⟩
  exact (congrArg F (P.rounding.blockChart (z,u)).symm).trans ((congrFun eb _).trans
    ((congrArg Q.block (hr z u w hp eq)).trans (Q.rounding.blockChart (z,w))))

lemma wallInterior {t : ℝ} (ht : 0 < t) (z : Wall k q)
    (hz : P.old (a z) ∉ coreRegion P.rounding t) : ‖z.2.val‖ < 1 := by
  refine lt_of_le_of_ne z.2.property ?_
  intro h
  let b : Rim k q := (z.1,⟨z.2.val,h⟩)
  let o : Edge k q P.rounding.radius := (b,⟨0,le_rfl,P.rounding.pos.trans P.rounding.small⟩)
  obtain ⟨i,_,hi,e,_⟩ := edgeCollar P.rounding P.foot
  apply hz
  refine ⟨edgePoint P.rounding o,⟨?_,?_⟩,(e o).symm.trans ?_⟩
  · change |(0:ℝ)| < t
    simpa
  · change |(0:ℝ)| < t
    simpa
  rw [hi o rfl]
  rfl

end Alignment

section Correction
variable (P : Attachment W Y a) (Q : Attachment W Z a)

/-- A germ that stays on one side may touch the wall. -/
def Piecewise (F : Y.X ≃ₜ Z.X) : Prop :=
  ∀ d (s : Set (ModelData.Euclidean d)) (f : s → Y.X) (x : s),
    (∀ᶠ y in 𝓝 x, f y ∈ range P.old) ∨ (∀ᶠ y in 𝓝 x, f y ∈ range P.block) →
    (tests P.rounding id s f x ↔ tests Q.rounding id s (F ∘ f) x)

theorem piecewiseOfSides (F : Y.X ≃ₜ Z.X)
    (l : W.X ≃ₜ W.X) (r : Handle k q ≃ₜ Handle k q)
    (eo : F ∘ P.old = Q.old ∘ l) (eb : F ∘ P.block = Q.block ∘ r)
    (hl : ∀ x, matchesAt (charts W.smooth) (charts W.smooth) l x)
    (hr : ∀ p, matchesAt (handlePlots k q) (handlePlots k q) r p) :
    Piecewise P Q F := by
  intro d s f x h
  by_cases hc : ContinuousAt f x
  · rcases h with h|h
    · have : Nonempty W.X := ⟨h.self_of_nhds.choose⟩
      let g := Function.invFun P.old ∘ f
      have eg : P.old ∘ g =ᶠ[𝓝 x] f := h.mono fun _ hy => Function.invFun_eq hy
      have cg := P.oldEmb.isInducing.continuousAt_iff.mpr (hc.congr eg.symm)
      have ef : Q.old ∘ l ∘ g =ᶠ[𝓝 x] F ∘ f :=
        eg.mono fun y ey => (congrFun eo (g y)).symm.trans (congrArg F ey)
      exact (testsCongr _ eg).symm.trans ((oldIff P cg).trans
        ((hl _ d s g x rfl).trans ((oldIff Q (l.continuous.continuousAt.comp cg)).symm.trans
          (testsCongr _ ef))))
    have : Nonempty (Handle k q) := ⟨h.self_of_nhds.choose⟩
    let g := Function.invFun P.block ∘ f
    have eg : P.block ∘ g =ᶠ[𝓝 x] f := h.mono fun _ hy => Function.invFun_eq hy
    have cg := P.blockEmb.isInducing.continuousAt_iff.mpr (hc.congr eg.symm)
    have ef : Q.block ∘ r ∘ g =ᶠ[𝓝 x] F ∘ f :=
      eg.mono fun y ey => (congrFun eb (g y)).symm.trans (congrArg F ey)
    exact (testsCongr _ eg).symm.trans ((blockIff P cg).trans
      ((hr _ d s g x rfl).trans ((blockIff Q (r.continuous.continuousAt.comp cg)).symm.trans
        (testsCongr _ ef))))
  exact iff_of_false (fun h => hc h.1) (fun h => hc (F.isInducing.continuousAt_iff.mpr h.1))

abbrev GoodAt (F : Y.X ≃ₜ Z.X) (y : Y.X) :=
  matchesAt (tests P.rounding id) (tests Q.rounding id) F y

lemma offWall [CompactSpace W.X] {F : Y.X ≃ₜ Z.X} (hf : Piecewise P Q F)
    {y : Y.X} (hw : y ∉ range (P.old ∘ a)) : GoodAt P Q F y := by
  have dis : y ∉ range P.old ∩ range P.block := by
    rintro ⟨⟨x,hx⟩,⟨p,hp⟩⟩
    obtain ⟨z,rfl,_⟩ := (P.meet x p).mp (hx.trans hp.symm)
    exact hw ⟨z,hx⟩
  have := Y.smooth.topologicalManifold.hausdorff
  have disk (m : ℕ) : CompactSpace (Disk m) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.closedBall] using! isCompact_closedBall (0 : V m) 1
  have := disk k
  have := disk q
  intro d s f x hx
  by_cases hc : ContinuousAt f x
  · apply hf
    subst y
    by_cases ho : f x ∈ range P.old
    · left
      have hn : f x ∉ range P.block := fun h => dis ⟨ho,h⟩
      filter_upwards [hc.eventually ((isCompact_range P.blockEmb.continuous).isClosed.isOpen_compl.eventually_mem hn)] with v hv
      obtain ⟨z|b,e⟩ := P.quotientMap.surjective (f v)
      · exact ⟨z,e⟩
      exact (hv ⟨b,e⟩).elim
    right
    filter_upwards [hc.eventually ((isCompact_range P.oldEmb.continuous).isClosed.isOpen_compl.eventually_mem ho)] with v hv
    obtain ⟨z|b,e⟩ := P.quotientMap.surjective (f v)
    · exact (hv ⟨z,e⟩).elim
    exact ⟨b,e⟩
  exact iff_of_false (fun h => hc h.1) (fun h => hc (F.isInducing.continuousAt_iff.mpr h.1))

variable (φ : Wall k q ≃ₜ Wall k q) (I : Set W.X) (t : ℝ)

structure Admissible (F : Y.X ≃ₜ Z.X) : Prop where
  halves : Piecewise P Q F
  wallMap : ∀ z, F (P.old (a z)) = Q.old (a (φ z))
  oldSide : ∀ x, F (P.old x) ∈ range Q.old
  blockSide : ∀ x, F (P.block x) ∈ range Q.block
  aligned : ∃ b : ℝ, 0 < b ∧ b ≤ t ∧ Aligned P.rounding Q.rounding F b
  relative : ∃ U : Set W.X, IsOpen U ∧ I ⊆ U ∧ EqOn (F ∘ P.old) Q.old U

def CanCorrect (K : Set (Wall k q)) : Prop :=
  ∀ F : Y.X ≃ₜ Z.X, Admissible P Q φ I t F →
    ∃ G : Y.X ≃ₜ Z.X, Admissible P Q φ I t G ∧
      (∀ y, GoodAt P Q F y → GoodAt P Q G y) ∧
      ∀ z ∈ K, GoodAt P Q G (P.old (a z))

theorem compactCorrection {K : Set (Wall k q)} (hK : IsCompact K)
    (h : ∀ z ∈ K, ∃ V ∈ 𝓝 z, CanCorrect P Q φ I t V) :
    CanCorrect P Q φ I t K := by
  refine hK.induction_on (p := CanCorrect P Q φ I t) ?_ ?_ ?_ ?_
  · exact fun F hf => ⟨F,hf,fun _ h => h,fun _ h => h.elim⟩
  · intro A B hab hb F hf
    obtain ⟨G,hg,keep,doneG⟩ := hb F hf
    exact ⟨G,hg,keep,fun z hz => doneG z (hab hz)⟩
  · intro A B ha hb F hf
    obtain ⟨G,hg,kg,ag⟩ := ha F hf
    obtain ⟨H,hh,kh,bh⟩ := hb G hg
    exact ⟨H,hh,fun y h => kh y (kg y h),fun z hz =>
      hz.elim (fun h => kh _ (ag z h)) (bh z)⟩
  · intro z hz
    obtain ⟨V,hv,e⟩ := h z hz
    exact ⟨V,mem_nhdsWithin_of_mem_nhds hv,e⟩

end Correction

/-- Local problem with fixed wall parametrization. The neighborhood may
depend on the two charts and φ, but must work for every intermediate F. -/
def LocalCorrection : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {W Y Z : Body.{u} (d+1)} {a : Wall 1 d → W.X}
    [CompactSpace W.X] [CompactSpace Y.X] [CompactSpace Z.X]
    (P : Attachment W Y a) (Q : Attachment W Z a)
    (φ : Wall 1 d ≃ₜ Wall 1 d) (I : Set W.X) (t : ℝ),
    (∀ z, matchesAt (wallPlots 1 d) (wallPlots 1 d) φ z) →
    IsCompact I → Disjoint I (range a) →
    0 < t → t ≤ min P.rounding.radius Q.rounding.radius →
    ∀ z : Wall 1 d, ‖z.2.val‖ < 1 → ‖(φ z).2.val‖ < 1 →
    Panel P z → Panel Q (φ z) →
    ∃ V ∈ 𝓝 z, CanCorrect P Q φ I t V

theorem reduceToLocal (step : LocalCorrection.{u}) : smoothSignedWallType.{u} := by
  intro d hd A M N L D E C a S B _ _ P Q b φ l r hφ hl hr el er hU t ht ht' al ar F eo eb
  have := D.compact
  have := E.compact
  have := C.compact
  let I := range D.incoming.map
  have ci : IsCompact I := by
    have := A.closed.1
    exact isCompact_range (continuous_subtype_val.comp
      (continuous_iff_continuousAt.mpr fun x => (D.incoming.embedding.1 x).1))
  have di : Disjoint I (range b) := by
    rw [disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨z,hz⟩
    exact disjoint_left.mp D.separate (mem_range_self x) ⟨a.a z,Subtype.ext hz⟩
  have align : Aligned P.rounding Q.rounding F t :=
    alignedOfSides (P := P) (Q := Q) (F := F) (l := l) (r := r) eo eb al ar
  have hf : Admissible P Q φ I t F := by
    refine ⟨piecewiseOfSides P Q F l r eo eb hl hr,
      fun z => (congrFun eo _).trans (congrArg Q.old (el z)),
      fun x => ⟨l x,(congrFun eo x).symm⟩,fun x => ⟨r x,(congrFun eb x).symm⟩,
      ⟨t,ht,le_rfl,align⟩,?_⟩
    obtain ⟨U,hu,sub,e⟩ := hU
    exact ⟨U,hu,sub,fun x hx => (congrFun eo x).trans (congrArg Q.old (e hx))⟩
  let K := (P.old ∘ b) ⁻¹' (coreRegion P.rounding t)ᶜ
  have ck : IsCompact K := by
    have : CompactSpace (HandleData.Sphere 1) := by
      apply isCompact_iff_compactSpace.mp
      simpa [Metric.sphere] using! isCompact_sphere (0 : V 1) 1
    have : CompactSpace (Disk d) := by
      apply isCompact_iff_compactSpace.mp
      simpa [Metric.closedBall] using! isCompact_closedBall (0 : V d) 1
    have ho : IsOpen (square t) := (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
    have op : IsOpen (coreRegion P.rounding t) := (embedding P.rounding).isOpenMap _
      (ho.preimage (continuous_subtype_val.comp continuous_snd))
    exact (op.isClosed_compl.preimage (P.oldEmb.continuous.comp P.foot.2.2.1.continuous)).isCompact
  have cor : CanCorrect P Q φ I t K := by
    apply compactCorrection P Q φ I t ck
    intro z hz
    have h₁ := wallInterior (P := P) ht z hz
    have h₂ : ‖(φ z).2.val‖ < 1 := by
      apply wallInterior (P := Q) ht
      rintro ⟨p,hp,ep⟩
      have inv : Aligned Q.rounding P.rounding F.symm t := by
        intro v w hv ez ev
        exact F.symm_apply_eq.mpr (align w v (ev ▸ hv) ez.symm ev.symm).symm
      obtain ⟨w,_,ew,eq⟩ := inside _ _ inv (le_min_iff.mp ht').1 hp
      apply hz
      exact ⟨w,show w.2.val ∈ square t from ew ▸ (show p.2.val ∈ square t from hp),eq.symm.trans (F.symm_apply_eq.mpr (ep.trans (hf.wallMap z).symm))⟩
    obtain ⟨c⟩ := wallPanel P z h₁
    obtain ⟨e⟩ := wallPanel Q (φ z) h₂
    exact step hd P Q φ I t hφ ci di ht ht' z h₁ h₂ c e
  obtain ⟨G,hg,keep,doneG⟩ := cor F hf
  obtain ⟨s,hs,st,ha⟩ := hg.aligned
  refine ⟨G,s,hs,st,?_,ha,hg.relative⟩
  intro y
  by_cases h : y ∈ range (P.old ∘ b)
  · obtain ⟨z,rfl⟩ := h
    by_cases hz : z ∈ K
    · exact doneG z hz
    exact keep _ (alignedTest P Q (le_min_iff.mp ht').2 align (not_not.mp hz))
  exact offWall P Q hg.halves h


section Transition
variable {P : Attachment W Y a} {Q : Attachment W Z a} {z : Wall k q}
  {φ : Wall k q ≃ₜ Wall k q} {I : Set W.X} {t : ℝ} {F : Y.X ≃ₜ Z.X}

/-- The inclusions in Panel detect the exact sign near its center.
Restrict the wall using its induced topology before using injectivity. -/
lemma Panel.sides (c : Panel P z) :
    ∀ᶠ p in 𝓝 c.origin, (c.j p ∈ range P.old ↔ 0 ≤ p.2.val) ∧
      (c.j p ∈ range P.block ↔ p.2.val ≤ 0) := by
  have emb := P.oldEmb.comp P.foot.2.2.1
  obtain ⟨U,ho,he⟩ := emb.isInducing.isOpen_iff.mp c.openBase.isOpen_range
  have hz : c.j c.origin ∈ U := by
    rw [c.base]
    change z ∈ (P.old ∘ a) ⁻¹' U
    rw [he]
    exact ⟨_,c.mark⟩
  filter_upwards [c.emb.continuous.continuousAt.eventually (ho.eventually_mem hz)] with p hp
  have zero : c.j p ∈ range P.old → c.j p ∈ range P.block → p.2.val = 0 := by
    rintro ⟨x,hx⟩ ⟨v,hv⟩
    obtain ⟨w,rfl,_⟩ := (P.meet _ _).mp (hx.trans hv.symm)
    have hw : w ∈ (P.old ∘ a) ⁻¹' U := by
      change P.old (a w) ∈ U
      rwa [hx]
    rw [he] at hw
    obtain ⟨u,rfl⟩ := hw
    have ep : p = (u,c.origin.2) := c.emb.injective (hx.symm.trans (c.zero _ _ rfl).symm)
    rw [ep]
    rfl
  refine ⟨⟨fun h => ?_,c.left p⟩,⟨fun h => ?_,c.right p⟩⟩
  · exact le_of_not_gt fun hn => hn.ne (zero h (c.right p hn.le))
  · exact le_of_not_gt fun hn => hn.ne (zero (c.left p hn.le) h).symm

/-- The local coordinate change induced by any intermediate map has
two smooth restrictions, including plots based at zero height. -/
theorem panelTransition (c : Panel P z) (b : Panel Q (φ z))
    (hf : Admissible P Q φ I t F) :
    ∃ e : c.Base × Bi c.r → b.Base × Bi b.r, e c.origin = b.origin ∧
      ∀ᶠ p in 𝓝 c.origin, ContinuousAt e p ∧ b.j (e p) = F (c.j p) ∧
        (0 ≤ p.2.val → 0 ≤ (e p).2.val) ∧ (p.2.val ≤ 0 → (e p).2.val ≤ 0) ∧
        (p.2.val = 0 → (e p).2.val = 0 ∧ b.i (e p).1 = φ (c.i p.1)) ∧
        ∀ d (s : Set (ModelData.Euclidean d)) (g : s → c.Base × Bi c.r) (x : s),
          g x = p → ContinuousAt g x →
          ((∀ᶠ y in 𝓝 x, 0 ≤ (g y).2.val) ∨ (∀ᶠ y in 𝓝 x, (g y).2.val ≤ 0) ∨
            GoodAt P Q F (c.j p)) →
          (panelPlots c.i c.r s g x ↔ panelPlots b.i b.r s (e ∘ g) x) := by
  have : Nonempty (b.Base × Bi b.r) := ⟨b.origin⟩
  let e := Function.invFun b.j ∘ F ∘ c.j
  have cont := F.continuous.comp c.emb.continuous
  have base : b.j b.origin = (F ∘ c.j) c.origin := by
    rw [Function.comp_apply,c.base,b.base,hf.wallMap]
  have eq : b.j ∘ e =ᶠ[𝓝 c.origin] F ∘ c.j :=
    (cont.continuousAt.eventually (b.emb.isOpen_range.eventually_mem ⟨_,base⟩)).mono
      fun _ h => Function.invFun_eq h
  have ec : e c.origin = b.origin := b.emb.injective (eq.eq_of_nhds.trans base.symm)
  have ce : ContinuousAt e c.origin :=
    b.emb.isInducing.continuousAt_iff.mpr (cont.continuousAt.congr eq.symm)
  have near : Tendsto e (𝓝 c.origin) (𝓝 b.origin) := ec ▸ ce.tendsto
  refine ⟨e,ec,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr eq,c.plots,near.eventually b.plots,
    near.eventually b.sides] with p he pc pb sides
  change b.j ∘ e =ᶠ[𝓝 p] F ∘ c.j at he
  have ep : b.j (e p) = F (c.j p) := he.eq_of_nhds
  have cp : ContinuousAt e p :=
    b.emb.isInducing.continuousAt_iff.mpr (cont.continuousAt.congr he.symm)
  have pos (h : 0 ≤ p.2.val) : 0 ≤ (e p).2.val := by
    apply sides.1.mp
    obtain ⟨x,hx⟩ := c.left p h
    rw [ep,← hx]
    exact hf.oldSide x
  have neg (h : p.2.val ≤ 0) : (e p).2.val ≤ 0 := by
    apply sides.2.mp
    obtain ⟨x,hx⟩ := c.right p h
    rw [ep,← hx]
    exact hf.blockSide x
  refine ⟨cp,ep,pos,neg,?_,?_⟩
  · intro h
    have h' := le_antisymm (neg h.le) (pos h.ge)
    refine ⟨h',Q.foot.2.2.1.injective (Q.oldEmb.injective ?_)⟩
    exact (b.zero _ _ h').symm.trans (ep.trans
      ((congrArg F (c.zero _ _ h)).trans (hf.wallMap _)))
  intro d s g x hx cg side
  subst p
  have eqg : b.j ∘ e ∘ g =ᶠ[𝓝 x] F ∘ c.j ∘ g := cg.eventually he
  refine (pc d s g x rfl cg).trans (Iff.trans ?_
    ((testsCongr _ eqg).symm.trans (pb d s (e ∘ g) x rfl (cp.comp cg)).symm))
  rcases side with h|h|h
  · exact hf.halves d s (c.j ∘ g) x (Or.inl (h.mono fun y hy => c.left _ hy))
  · exact hf.halves d s (c.j ∘ g) x (Or.inr (h.mono fun y hy => c.right _ hy))
  exact h d s (c.j ∘ g) x rfl

end Transition
section Reparametrize
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  {i j : X → Y} {K : Set X}

lemma extendChart (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (hK : IsCompact K) (e : EqOn j i Kᶜ) :
    ∃ F : Y → Y, Continuous F ∧ F ∘ i = j ∧ EqOn F id (i '' K)ᶜ := by
  let F := Function.extend i j id
  have f (x) : F (i x) = j x := hi.injective.extend_apply j id x
  have fixed : EqOn F id (i '' K)ᶜ := by
    intro y hy
    by_cases h : y ∈ range i
    · obtain ⟨x,rfl⟩ := h
      exact (f x).trans (e (fun hx => hy ⟨x,hx,rfl⟩))
    exact Function.extend_apply' j id y h
  refine ⟨F,continuous_iff_continuousAt.mpr ?_,funext f,fixed⟩
  intro y
  by_cases h : y ∈ i '' K
  · obtain ⟨x,_,rfl⟩ := h
    apply hi.continuousAt_iff.mp
    rw [show F ∘ i = j from funext f]
    exact hj.continuous.continuousAt
  exact continuousAt_id.congr ((hK.image hi.continuous).isClosed.isOpen_compl
    |>.eventually_mem h |>.mono fun _ hx => (fixed hx).symm)

theorem alignOpen (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (hK : IsCompact K) (e : EqOn j i Kᶜ) (r : range i = range j) :
    ∃ F : Y ≃ₜ Y, F ∘ i = j ∧ EqOn F id (i '' K)ᶜ := by
  obtain ⟨F,cf,ef,hf⟩ := extendChart hi hj hK e
  obtain ⟨G,cg,eg,hg⟩ := extendChart hj hi hK e.symm
  have outside (x) (hx : x ∉ range i) : F x = x ∧ G x = x :=
    ⟨hf (fun h => hx (image_subset_range i K h)),
     hg (fun h => hx (r.symm ▸ image_subset_range j K h))⟩
  have l : Function.LeftInverse G F := by
    intro y
    by_cases h : y ∈ range i
    · obtain ⟨x,rfl⟩ := h
      exact (congrArg G (congrFun ef x)).trans (congrFun eg x)
    rw [(outside y h).1,(outside y h).2]
  have u : Function.RightInverse G F := by
    intro y
    by_cases h : y ∈ range i
    · rw [r] at h
      obtain ⟨x,rfl⟩ := h
      exact (congrArg F (congrFun eg x)).trans (congrFun ef x)
    rw [(outside y h).2,(outside y h).1]
  exact ⟨⟨⟨F,G,l,u⟩,cf,cg⟩,ef,hf⟩
end Reparametrize

section Support
variable {P : Attachment W Y a} {Q : Attachment W Z a} {z : Wall k q}
  {φ : Wall k q ≃ₜ Wall k q} {I : Set W.X} {t : ℝ} {F : Y.X ≃ₜ Z.X}

/-- Around each interior wall point there is room for a supported
correction disjoint from both the incoming set and a smaller rim chart. -/
lemma safeNeighborhood (c : Panel P z) (hz : ‖z.2.val‖ < 1)
    (ci : IsCompact I) (di : Disjoint I (range a)) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ p in 𝓝 c.origin,
      c.j p ∉ coreRegion P.rounding b ∧ c.j p ∉ P.old '' I ∧
      (c.j p ∈ range P.old ↔ 0 ≤ p.2.val) ∧
      (c.j p ∈ range P.block ↔ p.2.val ≤ 0) := by
  have := Y.smooth.topologicalManifold.hausdorff
  let R := P.rounding
  have hp : 0 < R.radius := R.pos.trans R.small
  let box (b : ℝ) := {p : Patch k q R.radius | |p.2.val.1| ≤ b ∧ |p.2.val.2| ≤ b}
  have ex : ∃ b : ℝ, 0 < b ∧ b < R.radius ∧ c.j c.origin ∉ sharp R '' box b := by
    by_cases h : P.old (a z) ∈ range (sharp R)
    · obtain ⟨i,_,hi,ei,rg⟩ := edgeCollar R P.foot
      obtain ⟨v,rfl⟩ : z ∈ range i := by rw [rg]; exact h
      have hv : 0 < v.2.val := lt_of_le_of_ne v.2.property.1 (by
        intro e
        rw [hi v e.symm] at hz
        exact hz.ne v.1.2.property)
      obtain ⟨b,hb,hv'⟩ := exists_between hv
      refine ⟨b,hb,hv'.trans v.2.property.2,?_⟩
      rw [c.base,ei]
      rintro ⟨w,hw,he⟩
      have ew := (embedding R).injective he
      subst w
      exact hv'.not_ge ((le_abs_self _).trans hw.2)
    refine ⟨R.support,R.pos,R.small,?_⟩
    rw [c.base]
    exact fun u => h (image_subset_range _ _ u)
  obtain ⟨b,hb,br,hn⟩ := ex
  have hi : c.j c.origin ∉ P.old '' I := by
    rw [c.base]
    rintro ⟨x,hx,e⟩
    exact disjoint_left.mp di hx ⟨z,(P.oldEmb.injective e).symm⟩
  have cl : IsClosed (sharp R '' box b) :=
    ((compactAngle br).image (embedding R).continuous).isClosed
  refine ⟨b,hb,?_⟩
  filter_upwards [c.sides,c.emb.continuous.continuousAt.eventually
    (cl.isOpen_compl.eventually_mem hn),c.emb.continuous.continuousAt.eventually
    ((ci.image P.oldEmb.continuous).isClosed.isOpen_compl.eventually_mem hi)] with p hs h h'
  refine ⟨?_,h',hs⟩
  rintro ⟨w,hw,he⟩
  exact h ⟨w,⟨hw.1.le,hw.2.le⟩,he⟩

lemma extendPanel (c : Panel P z) (K : Set (c.Base × Bi c.r)) (ck : IsCompact K)
    (H : (c.Base × Bi c.r) ≃ₜ (c.Base × Bi c.r)) (out : EqOn H id Kᶜ)
    (F : Y.X ≃ₜ Z.X) :
    ∃ G : Y.X ≃ₜ Z.X, G ∘ c.j = F ∘ c.j ∘ H ∧ EqOn G F (c.j '' K)ᶜ := by
  have := Y.smooth.topologicalManifold.hausdorff
  obtain ⟨L,hl,fix⟩ := alignOpen c.emb (c.emb.comp H.isOpenEmbedding) ck
    (fun p hp => congrArg c.j (out hp)) (H.surjective.range_comp c.j).symm
  exact ⟨L.trans F,funext fun p => congrArg F (congrFun hl p),
    fun p hp => congrArg F (fix hp)⟩


def Panel.Regular (c : Panel P z) (Q : Attachment W Z a)
    (F : Y.X ≃ₜ Z.X) (V : Set (Wall k q)) (p : c.Base × Bi c.r)
    (H : (c.Base × Bi c.r) ≃ₜ (c.Base × Bi c.r)) : Prop :=
  ∀ d (s : Set (ModelData.Euclidean d)) (g : s → c.Base × Bi c.r) (x : s),
    g x = p → ContinuousAt g x →
    ((∀ᶠ y in 𝓝 x, 0 ≤ (g y).2.val) ∨ (∀ᶠ y in 𝓝 x, (g y).2.val ≤ 0) ∨
      GoodAt P Q F (c.j p) ∨ c.i p.1 ∈ V) →
    (tests P.rounding id s (c.j ∘ g) x ↔
      tests Q.rounding id s (F ∘ c.j ∘ H ∘ g) x)

/-- A local modification only needs to be checked in the source panel.
The compact set includes the central slice above the patch being treated. -/
theorem correctInPanel (c : Panel P z) (hz : ‖z.2.val‖ < 1)
    (ci : IsCompact I) (di : Disjoint I (range a))
    (patch : ∀ U ∈ 𝓝 c.origin, ∃ V ∈ 𝓝 z,
      ∀ F : Y.X ≃ₜ Z.X, Admissible P Q φ I t F →
      ∃ (K : Set (c.Base × Bi c.r)) (H : (c.Base × Bi c.r) ≃ₜ (c.Base × Bi c.r)),
        IsCompact K ∧ K ⊆ U ∧ EqOn H id Kᶜ ∧
        (∀ w ∈ V, P.old (a w) ∈ c.j '' K) ∧
        ∀ p ∈ K, (0 ≤ p.2.val → 0 ≤ (H p).2.val) ∧
          (p.2.val ≤ 0 → (H p).2.val ≤ 0) ∧
          (p.2.val = 0 → H p = p) ∧ c.Regular Q F V p H) :
    ∃ V ∈ 𝓝 z, CanCorrect P Q φ I t V := by
  have := Y.smooth.topologicalManifold.hausdorff
  obtain ⟨b,hb,hs⟩ := safeNeighborhood c hz ci di
  obtain ⟨U,hu,uo,uz⟩ := mem_nhds_iff.mp hs
  obtain ⟨V,hv,work⟩ := patch U (uo.mem_nhds uz)
  refine ⟨V,hv,?_⟩
  intro F hf
  obtain ⟨K,H,ck,sub,out,cov,reg⟩ := work F hf
  obtain ⟨G,eg,fix⟩ := extendPanel c K ck H out F
  have cl := (ck.image c.emb.continuous).isClosed
  have test {d : ℕ} {s : Set (ModelData.Euclidean d)} {f : s → Y.X} {x : s}
      (hc : ContinuousAt f x)
      (h : (∀ᶠ y in 𝓝 x, f y ∈ range P.old) ∨ (∀ᶠ y in 𝓝 x, f y ∈ range P.block) ∨
        GoodAt P Q F (f x) ∨ f x ∈ (P.old ∘ a) '' V) :
      tests P.rounding id s f x ↔ tests Q.rounding id s (G ∘ f) x := by
    by_cases hm : f x ∈ c.j '' K
    · obtain ⟨p,hp,ep⟩ := hm
      obtain ⟨g,cg,eq⟩ := germLift c.emb.isEmbedding hc (c.emb.isOpen_range.mem_nhds ⟨p,ep⟩)
      have gx : g x = p := c.emb.injective (eq.eq_of_nhds.trans ep.symm)
      have ne := cg.eventually (uo.eventually_mem (gx.symm ▸ sub hp))
      have ee : F ∘ c.j ∘ H ∘ g =ᶠ[𝓝 x] G ∘ f :=
        eq.mono fun y hy => (congrFun eg _).symm.trans (congrArg G hy)
      refine (testsCongr _ eq).symm.trans (Iff.trans ((reg p hp).2.2.2 d s g x gx cg ?_)
        (testsCongr _ ee))
      rcases h with h|h|h|⟨w,hw,ew⟩
      · left
        filter_upwards [ne,eq,h] with y hy ey h'
        exact (hu hy).2.2.1.mp (by change c.j (g y) = f y at ey; rwa [ey])
      · right; left
        filter_upwards [ne,eq,h] with y hy ey h'
        exact (hu hy).2.2.2.mp (by change c.j (g y) = f y at ey; rwa [ey])
      · exact Or.inr (Or.inr (Or.inl (ep.symm ▸ h)))
      right; right; right
      have e : c.j p = P.old (a w) := ep.trans ew.symm
      have sides := (hu (sub hp)).2.2
      have zero := le_antisymm (sides.2.mp ⟨wall w,
        ((P.meet _ _).mpr ⟨w,rfl,rfl⟩).symm.trans e.symm⟩) (sides.1.mp ⟨_,e.symm⟩)
      have idw : c.i p.1 = w := P.foot.2.2.1.injective
        (P.oldEmb.injective ((c.zero _ _ zero).symm.trans e))
      rwa [idw]
    have ee : G ∘ f =ᶠ[𝓝 x] F ∘ f :=
      (hc.eventually (cl.isOpen_compl.eventually_mem hm)).mono fun _ hy => fix hy
    refine Iff.trans ?_ (testsCongr _ ee).symm
    rcases h with h|h|h|⟨w,hw,ew⟩
    · exact hf.halves d s f x (.inl h)
    · exact hf.halves d s f x (.inr h)
    · exact h d s f x rfl
    exact (hm (ew ▸ cov w hw)).elim
  have good (y) (h : GoodAt P Q F y ∨ y ∈ (P.old ∘ a) '' V) : GoodAt P Q G y := by
    intro d s f x hx
    by_cases hc : ContinuousAt f x
    · exact test hc (.inr (.inr (hx.symm ▸ h)))
    exact iff_of_false (fun h => hc h.1) (fun h => hc (G.isInducing.continuousAt_iff.mpr h.1))
  refine ⟨G,?_,fun y h => good y (.inl h),fun w hw => good _ (.inr ⟨w,hw,rfl⟩)⟩
  constructor
  · intro d s f x h
    by_cases hc : ContinuousAt f x
    · exact test hc (h.imp_right Or.inl)
    exact iff_of_false (fun h => hc h.1) (fun h => hc (G.isInducing.continuousAt_iff.mpr h.1))
  · intro w
    refine Eq.trans ?_ (hf.wallMap w)
    by_cases h : P.old (a w) ∈ c.j '' K
    · obtain ⟨p,hp,e⟩ := h
      have sides := (hu (sub hp)).2.2
      have zero := le_antisymm (sides.2.mp ⟨wall w,
        ((P.meet _ _).mpr ⟨w,rfl,rfl⟩).symm.trans e.symm⟩) (sides.1.mp ⟨_,e.symm⟩)
      rw [← e]
      exact (congrFun eg p).trans (congrArg (F ∘ c.j) ((reg p hp).2.2.1 zero))
    exact fix h
  · intro x
    by_cases h : P.old x ∈ c.j '' K
    · obtain ⟨p,hp,e⟩ := h
      obtain ⟨v,hv⟩ := c.left _ ((reg p hp).1 ((hu (sub hp)).2.2.1.mp ⟨_,e.symm⟩))
      rw [← e,show G (c.j p) = F (c.j (H p)) from congrFun eg p,← hv]
      exact hf.oldSide v
    rw [fix h]
    exact hf.oldSide x
  · intro x
    by_cases h : P.block x ∈ c.j '' K
    · obtain ⟨p,hp,e⟩ := h
      obtain ⟨v,hv⟩ := c.right _ ((reg p hp).2.1 ((hu (sub hp)).2.2.2.mp ⟨_,e.symm⟩))
      rw [← e,show G (c.j p) = F (c.j (H p)) from congrFun eg p,← hv]
      exact hf.blockSide v
    rw [fix h]
    exact hf.blockSide x
  · obtain ⟨r,hr,rt,al⟩ := hf.aligned
    refine ⟨min r b,lt_min hr hb,(min_le_left _ _).trans rt,?_⟩
    intro p v hp ez ev
    refine Eq.trans (fix ?_) (al p v ⟨lt_of_lt_of_le hp.1 (min_le_left _ _),
      lt_of_lt_of_le hp.2 (min_le_left _ _)⟩ ez ev)
    rintro ⟨w,hw,e⟩
    exact (hu (sub hw)).1 ⟨p,⟨lt_of_lt_of_le hp.1 (min_le_right _ _),
      lt_of_lt_of_le hp.2 (min_le_right _ _)⟩,e.symm⟩
  obtain ⟨A,ha,ia,fa⟩ := hf.relative
  refine ⟨A ∩ P.old ⁻¹' (c.j '' K)ᶜ,ha.inter (cl.isOpen_compl.preimage P.oldEmb.continuous),
    ?_,fun x hx => (fix hx.2).trans (fa hx.1)⟩
  intro x hx
  refine ⟨ia hx,?_⟩
  rintro ⟨p,hp,e⟩
  exact (hu (sub hp)).2.1 ⟨x,hx,e.symm⟩

end Support

section RelativeExtension
open CollarComparison
variable {B : Body.{u} n}

/-- A relative version of the collar extension argument. Only the active
part A of the marking L needs to be compact. The conclusion prescribes
the germ everywhere on L, including the stationary portion. -/
theorem extendStationary (H : ℝ → B.X → B.X) {A L U : Set B.X}
    (ca : IsCompact A) (al : A ⊆ L) (ou : IsOpen U) (au : A ⊆ U)
    (base : ∀ t x, x ∈ L → H t x = x)
    (stationary : ∀ x ∈ L, x ∉ A → ∀ᶠ y in 𝓝 x, ∀ t, H t y = y)
    (side : ∀ a : unitInterval, ∀ x ∈ A, ∀ᶠ y in 𝓝 x, H a y ∈ L → H a y = y)
    (regular : ∀ a : unitInterval, ∀ x ∈ A, ∀ᶠ y in 𝓝 x, RegularAt B H a y) :
    Related B U L (H 0) (H 1) := by
  classical
  have := B.smooth.topologicalManifold.hausdorff
  apply extendFamily H
  intro a
  let T := {y | RegularAt B H a y ∧ (H a y ∈ L → H a y = y)}
  have near (x) (hx : x ∈ A) : T ∈ 𝓝 x := (regular a x hx).and (side a x hx)
  have reg (x) (hx : x ∈ A) := (regular a x hx).self_of_nhds
  have inj : InjOn (H a) A := fun x hx y hy e =>
    (base a x (al hx)).symm.trans (e.trans (base a y (al hy)))
  obtain ⟨D,od,ad,idD⟩ := inj.exists_isOpen_superset ca
    (fun x hx => (reg x hx).1.le) (fun x hx => (reg x hx).2.1)
  let V := D ∩ interior T
  have ov : IsOpen V := od.inter isOpen_interior
  have av : A ⊆ V := fun x hx => ⟨ad hx,mem_interior_iff_mem_nhds.mpr (near x hx)⟩
  have vt : V ⊆ T := inter_subset_right.trans interior_subset
  have rv (x) (hx : x ∈ V) : RegularAt B H a x := (vt hx).1
  have oi : IsOpen (H a '' V) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [← (rv x hx).1]
    exact image_mem_map (ov.mem_nhds hx)
  have sub : A ⊆ H a '' V := fun x hx => ⟨x,av hx,base a x (al hx)⟩
  obtain ⟨η,hη,ck,ks,R,or',ar,one⟩ := Differential.fixedCutoff B.smooth A
    (U ∩ H a '' V) ca (ou.inter oi) (subset_inter au sub)
  let χ := fun x => (η x).val
  let f := fun (t : ℝ) (x : B.X) =>
    if h : x ∈ H a '' V then H (a.val + χ x * (t-a.val)) h.choose else x
  have value (x) (hx : x ∈ V) (t : ℝ) :
      f t (H a x) = H (a.val + χ (H a x) * (t-a.val)) x := by
    have h : H a x ∈ H a '' V := ⟨x,hx,rfl⟩
    dsimp only [f]
    rw [dite_eq_left h,idD h.choose_spec.1.1 hx.1 h.choose_spec.2]
  have fixed (t : ℝ) (x : B.X) (h : x ∉ tsupport χ) : f t x = x := by
    by_cases hi : x ∈ H a '' V
    · obtain ⟨y,hy,rfl⟩ := hi
      have zero : χ (H a y) = 0 := by
        by_contra hn
        exact h (subset_closure (show H a y ∈ Function.support χ from hn))
      simp [value y hy,zero]
    exact dite_eq_right hi
  refine ⟨tsupport χ,f,ck,ks.trans inter_subset_left,?_,fixed,?_,?_⟩
  · intro x
    by_cases h : x ∈ H a '' V
    · obtain ⟨y,hy,rfl⟩ := h
      simp [value y hy]
    exact dite_eq_right h
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := (ks hx).2
    exact (rv y hy).2.2 χ hη f ((ov.eventually_mem hy).mono value)
  apply Eventually.of_forall
  intro t x hx
  by_cases ha : x ∈ A
  · filter_upwards [ov.eventually_mem (av ha),
      (reg x ha).1.le
        (or'.eventually_mem (show H a x ∈ R by rw [base a x hx]; exact ar ha))] with y hy hr
    have ho : χ (H a y) = 1 := one _ hr
    simp [Function.comp_apply,value y hy,ho]
  by_cases h : x ∈ tsupport χ
  · obtain ⟨y,hy,ey⟩ := (ks h).2
    have e := (vt hy).2 (ey.symm ▸ hx)
    have xv : x ∈ V := (e.symm.trans ey) ▸ hy
    filter_upwards [stationary x hx ha,ov.eventually_mem xv] with w hw hv
    exact (value w hv _).trans ((hw _).trans (hw _).symm)
  filter_upwards [stationary x hx ha,ck.isClosed.isOpen_compl.eventually_mem h] with w hw hn
  change f t (H a w) = H t w
  rw [hw,hw,fixed _ _ hn]

end RelativeExtension

section Reverse
variable {P : Attachment W Y a} {Q : Attachment W Z a}
  {φ : Wall k q ≃ₜ Wall k q} {I : Set W.X} {t : ℝ} {F : Y.X ≃ₜ Z.X}

lemma Admissible.symm (h : Admissible P Q φ I t F) :
    Admissible Q P φ.symm I t F.symm := by
  have wallBack (z) : F.symm (Q.old (a z)) = P.old (a (φ.symm z)) := by
    apply F.symm_apply_eq.mpr
    rw [h.wallMap,φ.apply_symm_apply]
  have oldBack (x) : F.symm (Q.old x) ∈ range P.old := by
    obtain ⟨v|p,e⟩ := P.quotientMap.surjective (F.symm (Q.old x))
    · exact ⟨v,e⟩
    have ep : P.block p = F.symm (Q.old x) := e
    obtain ⟨w,hw⟩ := h.blockSide p
    rw [ep,F.apply_symm_apply] at hw
    obtain ⟨z,rfl,_⟩ := (Q.meet _ _).mp hw.symm
    exact ⟨_,(wallBack z).symm⟩
  have blockBack (p) : F.symm (Q.block p) ∈ range P.block := by
    obtain ⟨x|v,e⟩ := P.quotientMap.surjective (F.symm (Q.block p))
    · have ex : P.old x = F.symm (Q.block p) := e
      obtain ⟨w,hw⟩ := h.oldSide x
      rw [ex,F.apply_symm_apply] at hw
      obtain ⟨z,rfl,_⟩ := (Q.meet _ _).mp hw
      rw [← hw,wallBack]
      exact ⟨wall (φ.symm z),((P.meet _ _).mpr ⟨_,rfl,rfl⟩).symm⟩
    exact ⟨v,e⟩
  refine ⟨?_,wallBack,oldBack,blockBack,?_,?_⟩
  · intro m s f x side
    have e : F ∘ F.symm ∘ f = f := funext fun _ => F.apply_symm_apply _
    rw [← show tests Q.rounding id s (F ∘ F.symm ∘ f) x = tests Q.rounding id s f x
      from congrArg (fun g => tests Q.rounding id s g x) e]
    symm
    apply h.halves
    rcases side with side|side
    · left
      filter_upwards [side] with y hy
      obtain ⟨w,hw⟩ := hy
      rw [Function.comp_apply,← hw]
      exact oldBack w
    right
    filter_upwards [side] with y hy
    obtain ⟨w,hw⟩ := hy
    rw [Function.comp_apply,← hw]
    exact blockBack w
  · obtain ⟨b,hb,bt,al⟩ := h.aligned
    refine ⟨b,hb,bt,?_⟩
    intro p v hp ez ev
    exact F.symm_apply_eq.mpr (al v p (ev ▸ hp) ez.symm ev.symm).symm
  obtain ⟨U,ho,sub,eq⟩ := h.relative
  exact ⟨U,ho,sub,fun x hx => F.symm_apply_eq.mpr (eq hx).symm⟩

lemma goodInverse {y : Y.X} (h : GoodAt P Q F y) : GoodAt Q P F.symm (F y) := by
  intro m s f x hx
  have he : (F ∘ F.symm ∘ f) =ᶠ[𝓝 x] f :=
    Eventually.of_forall fun _ => F.apply_symm_apply _
  exact ((h m s (F.symm ∘ f) x (F.symm_apply_eq.mpr hx)).trans (testsCongr _ he)).symm

end Reverse

section Recenter
variable {P : Attachment W Y a} {Q : Attachment W Z a} {z : Wall k q}
  {φ : Wall k q ≃ₜ Wall k q} {I : Set W.X} {t : ℝ} {F : Y.X ≃ₜ Z.X}

def Panel.valid (c : Panel P z) (u : c.Base) : Prop :=
  ∀ᶠ p in 𝓝 (u,c.origin.2),
    ∀ d (s : Set (ModelData.Euclidean d)) (g : s → c.Base × Bi c.r) (x : s), g x = p →
      ContinuousAt g x → (panelPlots c.i c.r s g x ↔ tests P.rounding id s (c.j ∘ g) x)

lemma Panel.validNear (c : Panel P z) : ∀ᶠ u in 𝓝 c.center, c.valid u := by
  have h : ContinuousAt (fun u : c.Base => (u,c.origin.2)) c.center :=
    continuousAt_id.prodMk continuousAt_const
  exact h.eventually (eventually_eventually_nhds.mpr c.plots)

def Panel.recenter (c : Panel P z) (u : c.Base) (hu : c.valid u) : Panel P (c.i u) :=
  { c with center := u, mark := rfl, plots := hu }

/-- Choose corresponding base points for two fixed panels independently
of any subsequent changes of the ambient homeomorphism. -/
lemma pairedCenters (c : Panel P z) (b : Panel Q (φ z)) :
    ∃ V ∈ 𝓝 z, ∀ w ∈ V, ∃ (u : c.Base) (v : b.Base),
      c.i u = w ∧ b.i v = φ w ∧ c.valid u ∧ b.valid v := by
  have hc : c.i '' {u | c.valid u} ∈ 𝓝 z := by
    rw [← congrArg nhds c.mark]
    exact c.openBase.isOpenMap.image_mem_nhds c.validNear
  have hb : b.i '' {v | b.valid v} ∈ 𝓝 (φ z) := by
    rw [← congrArg nhds b.mark]
    exact b.openBase.isOpenMap.image_mem_nhds b.validNear
  refine ⟨_,inter_mem hc (φ.continuous.continuousAt hb),?_⟩
  rintro w ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩
  exact ⟨u,v,eu,ev,hu,hv⟩

end Recenter

section Blend
open ModelData CollarComparison
variable {d : ℕ} {p : ModelData.Euclidean (d+1)} {J E : ModelData.Euclidean (d+1) → ModelData.Euclidean (d+1)}

/-- An inverse on the half-space suffices to test the ambient differential. -/
lemma halfSurjective (hp : p (Fin.last d) = 0)
    (hj : DifferentiableAt ℝ J p) (he : DifferentiableAt ℝ E p)
    (ep : E p = p) (inv : J ∘ E =ᶠ[𝓝[ModelData.halfSpaceSet (d+1)] p] id) :
    Function.Surjective (fderiv ℝ J p) := by
  have pm : p ∈ ModelData.halfSpaceSet (d+1) := hp.ge
  have hj' : DifferentiableAt ℝ J (E p) := ep.symm ▸ hj
  have hc := (hj'.hasFDerivAt.comp p he.hasFDerivAt).hasFDerivWithinAt (s := ModelData.halfSpaceSet (d+1))
  have hl := (uniqueDiffOn_halfSpaceSet (d+1)).eq pm
    (hc.congr_of_eventuallyEq inv.symm (inv.eq_of_nhdsWithin pm).symm)
    (hasFDerivWithinAt_id p (ModelData.halfSpaceSet (d+1)))
  rw [ep] at hl
  exact fun z => ⟨fderiv ℝ E p z,DFunLike.congr_fun hl z⟩

def blend (J : ModelData.Euclidean (d+1) → ModelData.Euclidean (d+1)) (β : ModelData.Euclidean (d+1) → ℝ)
    (x : ModelData.Euclidean (d+1)) := x + β x • (J x - x)

/-- The derivative of the cutoff contributes zero on the fixed plane.
The transverse row remains positive even at either endpoint. -/
lemma blendBijective {β : ModelData.Euclidean (d+1) → ℝ} (hp : p (Fin.last d) = 0)
    (hj : DifferentiableAt ℝ J p) (sur : Function.Surjective (fderiv ℝ J p))
    (face : ∀ᶠ x in 𝓝 p, x (Fin.last d) = 0 → J x = x)
    (half : ∀ᶠ x in 𝓝 p, 0 ≤ x (Fin.last d) → 0 ≤ J x (Fin.last d))
    (hb : DifferentiableAt ℝ β p) (hβ : β p ∈ Icc (0:ℝ) 1) :
    Function.Bijective (fderiv ℝ (blend J β) p) := by
  let i := Fin.last d
  obtain ⟨c,hc,row⟩ := BoundaryInverse.normal_derivative_positive J p hp _
    hj.hasFDerivAt sur (face.mono fun x h hx => by rw [h hx,hx]) half
  have hd := (hasFDerivAt_id (𝕜 := ℝ) p).add
    (hb.hasFDerivAt.smul (hj.hasFDerivAt.sub (hasFDerivAt_id p)))
  have fix : ∀ᶠ x in 𝓝 p, x i = 0 → blend J β x = x :=
    face.mono fun x h hx => by simp [blend,h hx]
  let v : ModelData.Euclidean (d+1) := Pi.single i 1
  let π : ModelData.Euclidean (d+1) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change Function.Bijective (fderiv ℝ (id + β • (J - id)) p)
  rw [hd.fderiv]
  refine transverse_bijective (v := v) hd hp fix π.hasFDerivAt
    (Eventually.of_forall fun _ h => h) ?_
  have hv : v i = 1 := by simp [v]
  have eq : J p = p := face.self_of_nhds hp
  have r : fderiv ℝ J p v i = c * v i := row v
  simp only [π,ContinuousLinearMap.proj_apply,add_apply,
    sub_apply,smul_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,
    id_eq,eq,sub_self,smul_zero,add_zero,r,hv,smul_eq_mul]
  rcases eq_or_lt_of_le hβ.1 with h|h
  · simp [← h]
  exact ne_of_gt (by nlinarith [hβ.2,mul_pos h hc])


/-- The time-dependent interpolation satisfies the local inverse
requirement in extendStationary. The weight stays in [0,1] even for
ambient times around either endpoint. -/
lemma blendRegular {B : Body.{u} (d+1)} (kind : B.kind = .halfSpace)
    {j : ModelData.ModelChart (d+1) B.kind B.X} (hj : j ∈ B.smooth.smoothStructure.val)
    {y : B.X} {t : ℝ} {H : ℝ → B.X → B.X}
    {β : ℝ → ModelData.Euclidean (d+1) → ℝ}
    (rep : Represents j H (fun z => blend J (β z.1) z.2) t y)
    (hp : (j y).val (Fin.last d) = 0)
    (diff : DifferentiableAt ℝ J (j y).val)
    (sur : Function.Surjective (fderiv ℝ J (j y).val))
    (face : ∀ᶠ x in 𝓝 (j y).val, x (Fin.last d) = 0 → J x = x)
    (half : ∀ᶠ x in 𝓝 (j y).val, 0 ≤ x (Fin.last d) → 0 ≤ J x (Fin.last d))
    (hb : DifferentiableAt ℝ (β t) (j y).val)
    (bound : ∀ r x, β r x ∈ Icc (0:ℝ) 1) :
    ∀ᶠ w in 𝓝 y, RegularAt B H t w := by
  have bi := blendBijective hp diff sur face half hb (bound t _)
  apply regular_near hj rep bi
  have eq : ModelData.modelSet (d+1) B.kind = ModelData.halfSpaceSet (d+1) := by
    rw [kind]; rfl
  have mem (x : ModelData.Euclidean (d+1)) :
      x ∈ ModelData.modelSet (d+1) B.kind ↔ 0 ≤ x (Fin.last d) := by
    rw [eq]; rfl
  refine Eventually.mono (track_sign rep.2.1 bi hp ?_ ?_)
    (fun z h => (mem _).trans (h.trans (mem _).symm))
  · filter_upwards [continuous_snd.continuousAt.eventually face] with z hz
    intro h
    simp [blend,hz h,h]
  filter_upwards [continuous_snd.continuousAt.eventually half] with z hz
  intro h
  simp only [blend,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  have u := mul_nonneg (bound z.1 z.2).1 (hz h)
  have v := mul_nonneg (sub_nonneg.mpr (bound z.1 z.2).2) h
  linarith

end Blend
end JointTopology.BallTube.SignedCorrection

/-!
## The signed change in flat coordinates

In each pair of panels use the source wall coordinates on both sides.
The change and its inverse J then fix the plane pointwise. For a smooth
cutoff β, interpolate from the identity to x + β(x) • (J(x) - x).
Extend this germ on each half-space using extendStationary, prescribing
the germ on the entire plane. Reflect the second half by negating all
coordinates. The two extensions paste to a homeomorphism with the same
interpolation formula on a neighborhood of every point of the plane.

Where β is one this cancels the original change. At points already
smooth across the plane, the two interpolation formulas come from
one smooth germ with invertible derivative. This is the preservation
property needed by compactCorrection.
-/
namespace JointTopology.BallTube.SignedCorrection
open HandleData SurgeryData Set SmoothManifolds Filter Topology Sharp
open scoped ContDiff
universe u
namespace Flat
open CollarComparison

abbrev Space (d : ℕ) := ModelData.Euclidean (d+1)
abbrev Upper (d : ℕ) := ModelData.HalfSpace (d+1)
variable {d : ℕ}
def height (x : Space d) := x (Fin.last d)
def plane (d : ℕ) := {x : Space d | height x = 0}

structure HalfData (J : Space d → Space d) (p : Space d) : Prop where
  fixed : ∀ᶠ x in 𝓝 p, height x = 0 → J x = x
  sign : ∀ᶠ x in 𝓝 p, 0 < height x → 0 < height (J x)
  ext : ∃ j, Nice j p ∧ j =ᶠ[𝓝[ModelData.halfSpaceSet (d+1)] p] J ∧
    Function.Surjective (fderiv ℝ j p)

def weight (β : Space d → ℝ) (t : ℝ) (x : Space d) := Real.smoothTransition t * β x

lemma weightBound {β : Space d → ℝ} (h : ∀ x, β x ∈ Icc (0:ℝ) 1) (t : ℝ) (x : Space d) :
    weight β t x ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg t) (h x).1,
   (mul_le_of_le_one_left (h x).1 (Real.smoothTransition.le_one t)).trans (h x).2⟩

def path (J : Space d → Space d) (β : Space d → ℝ) (t : ℝ) (x : Upper d) : Upper d :=
  if h : 0 ≤ height (blend J (weight β t) x.val) then
    ⟨blend J (weight β t) x.val,h⟩ else x

lemma path_fixed {J : Space d → Space d} {β : Space d → ℝ} {t : ℝ} {x : Upper d}
    (h : weight β t x.val = 0 ∨ J x.val = x.val) : path J β t x = x := by
  apply Subtype.ext
  unfold path
  split
  · rcases h with h|h <;> simp [blend,h]
  rfl

lemma HalfData.formula {J : Space d → Space d} {β : Space d → ℝ} {p : Upper d}
    (h : HalfData J p.val) (bound : ∀ x, β x ∈ Icc (0:ℝ) 1) :
    ∀ᶠ x in 𝓝 p, ∀ t : ℝ, (path J β t x).val = blend J (weight β t) x.val ∧
      (height (path J β t x).val = 0 → path J β t x = x) := by
  filter_upwards [continuous_subtype_val.continuousAt.eventually h.fixed,
    continuous_subtype_val.continuousAt.eventually h.sign] with x hf hs
  intro t
  have hx : 0 ≤ height x.val := x.property
  rcases hx.eq_or_lt with e|e
  · rw [path_fixed (Or.inr (hf e.symm))]
    exact ⟨by simp [blend,hf e.symm],fun _ => rfl⟩
  have hp : 0 < height (blend J (weight β t) x.val) := by
    have a := hs e
    obtain ⟨u,v⟩ := weightBound bound t x.val
    change 0 < height x.val + weight β t x.val * (height (J x.val) - height x.val)
    rcases u.eq_or_lt with m|m
    · simpa [← m] using e
    nlinarith [mul_pos m a,mul_nonneg (sub_nonneg.mpr v) e.le]
  have ep : (path J β t x).val = blend J (weight β t) x.val := by
    unfold path
    rw [dite_eq_left hp.le]
  exact ⟨ep,fun e => (hp.ne' (ep ▸ e)).elim⟩

lemma niceBlend {J : Space d → Space d} {β : Space d → ℝ} {p : Space d}
    (hj : Nice J p) (hb : ContDiff ℝ (⊤ : ℕ∞) β) (t : ℝ) :
    Nice (fun z : ℝ × Space d => blend J (weight β z.1) z.2) (t,p) := by
  obtain ⟨U,ho,hp,hj⟩ := hj
  refine ⟨Prod.snd ⁻¹' U,ho.preimage continuous_snd,hp,?_⟩
  exact contDiffOn_snd.add (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
    (hb.comp contDiff_snd)).contDiffOn.smul
    ((hj.comp contDiffOn_snd (fun _ h => h)).sub contDiffOn_snd))

lemma HalfData.regular {J : Space d → Space d} {β : Space d → ℝ} {p : Upper d}
    (h : HalfData J p.val) (hp : height p.val = 0)
    (bound : ∀ x, β x ∈ Icc (0:ℝ) 1) (hb : ContDiff ℝ (⊤ : ℕ∞) β)
    (S : Manifold (d+1) .halfSpace (Upper d))
    (hc : OpenPartialHomeomorph.refl (Upper d) ∈ S.smoothStructure.val) (t : ℝ) :
    ∀ᶠ w in 𝓝 p, RegularAt (⟨Upper d,.halfSpace,S⟩ : Body (d+1)) (path J β) t w := by
  obtain ⟨j,hj,ej,sur⟩ := h.ext
  have e : ∀ᶠ x in 𝓝 p.val, 0 ≤ height x → j x = J x := eventually_nhdsWithin_iff.mp ej
  have fix : ∀ᶠ x in 𝓝 p.val, height x = 0 → j x = x := by
    filter_upwards [h.fixed,e] with x hf he
    exact fun hx => (he hx.ge).trans (hf hx)
  have half : ∀ᶠ x in 𝓝 p.val, 0 ≤ height x → 0 ≤ height (j x) := by
    filter_upwards [fix,h.sign,e] with x hf hs he
    intro hx
    rcases hx.eq_or_lt with eq|lt
    · rwa [hf eq.symm]
    rw [he hx]
    exact (hs lt).le
  have hb' : DifferentiableAt ℝ (weight β t) p.val :=
    (hb.differentiable (by simp) _).const_mul _
  refine blendRegular (B := (⟨Upper d,.halfSpace,S⟩ : Body (d+1))) rfl
    (j := OpenPartialHomeomorph.refl (Upper d)) hc (J := j) (β := weight β)
    ?_ hp hj.diff sur fix half hb' (weightBound bound)
  refine ⟨mem_univ _,niceBlend hj hb t,?_⟩
  have ep : ∀ᶠ x in 𝓝 p, j x.val = J x.val :=
    (continuous_subtype_val.continuousAt.eventually e).mono fun x he => he x.property
  filter_upwards [continuous_snd.continuousAt.eventually ep,
    continuous_snd.continuousAt.eventually (h.formula bound)] with z ez he
  refine ⟨mem_univ _,?_⟩
  change blend j (weight β z.1) z.2.val = (path J β z.1 z.2).val
  rw [(he _).1]
  simp only [blend,ez]

theorem halfExtension (J : Space d → Space d) (β : Space d → ℝ)
    (bound : ∀ x, β x ∈ Icc (0:ℝ) 1) (hb : ContDiff ℝ (⊤ : ℕ∞) β)
    {U : Set (Space d)} (ou : IsOpen U) (sub : tsupport β ⊆ U)
    (compact : HasCompactSupport β)
    (data : ∀ x ∈ plane d ∩ tsupport β, HalfData J x) :
    ∃ H : Upper d ≃ₜ Upper d,
      EqOn H id (Subtype.val ⁻¹' U)ᶜ ∧
      (∀ x, matchesAt (ambient Subtype.val) (ambient Subtype.val) H x) ∧
      ∀ p : Upper d, height p.val = 0 →
        H p = p ∧ ∀ᶠ x in 𝓝 p, (H x).val = blend J β x.val := by
  obtain ⟨S,hc⟩ := BoundaryInverse.smoothManifold_of_globalChart
    (n := d+1) (a := .halfSpace) (OpenPartialHomeomorph.refl (Upper d)) rfl
  let B : Body (d+1) := ⟨Upper d,.halfSpace,S⟩
  let L := {x : Upper d | height x.val = 0}
  let A := L ∩ Subtype.val ⁻¹' tsupport β
  have ca : IsCompact A := by
    have cl : IsClosed L := isClosed_eq ((continuous_apply _).comp continuous_subtype_val)
      continuous_const
    have cu : IsClosed (ModelData.halfSpaceSet (d+1)) :=
      isClosed_le continuous_const (continuous_apply (Fin.last d))
    exact (cu.isClosedEmbedding_subtypeVal.isCompact_preimage compact).inter_left cl
  have base (t : ℝ) (x : Upper d) (hx : x ∈ L) : path J β t x = x := by
    by_cases h : x.val ∈ tsupport β
    · exact path_fixed (.inr ((data x.val ⟨hx,h⟩).fixed.self_of_nhds hx))
    exact path_fixed (.inl (by simp [weight,image_eq_zero_of_notMem_tsupport h]))
  have stat (x : Upper d) (hx : x ∈ L) (ha : x ∉ A) :
      ∀ᶠ y in 𝓝 x, ∀ t, path J β t y = y := by
    have hn : x.val ∉ tsupport β := fun h => ha ⟨hx,h⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      ((isClosed_tsupport β).isOpen_compl.eventually_mem hn)] with y hy
    exact fun t => path_fixed (.inl (by simp [weight,image_eq_zero_of_notMem_tsupport hy]))
  have rel : Related B (Subtype.val ⁻¹' U) L (path J β 0) (path J β 1) := by
    apply extendStationary (B := B) (path J β) ca inter_subset_left
      (ou.preimage continuous_subtype_val) (fun x h => sub h.2) base stat
    · intro a x hx
      exact ((data x.val hx).formula bound).mono fun y h => (h a).2
    intro a x hx
    exact (data x.val hx).regular hx.1 bound hb S hc a
  obtain ⟨F,hd,hs,he⟩ := rel
  obtain ⟨G,hg,hl,hr⟩ := hd.2
  let H : Upper d ≃ₜ Upper d :=
    ⟨⟨F,G,hl,hr⟩,continuous_iff_continuousAt.mpr fun x => (hd.1 x).1,
      continuous_iff_continuousAt.mpr fun x => (hg x).1⟩
  refine ⟨H,fun x hx => not_ne_iff.mp (fun h => hx (hs (subset_closure h))),?_,?_⟩
  · intro y m s f x _
    have cf (g : s → Upper d) : ambient Subtype.val s g x → ContinuousAt g x := by
      rintro ⟨D,ho,hx,j,hj,e⟩
      apply IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr
      exact ((hj.continuousOn.continuousAt (ho.mem_nhds hx)).comp
        continuous_subtype_val.continuousAt).congr e
    have test (g : s → Upper d) : charts S s g x ↔ ambient Subtype.val s g x :=
      (DGlue.testChart S hc s g x (mem_univ _)).trans ⟨And.right,fun h => ⟨cf g h,h⟩⟩
    exact (test f).symm.trans ((DGlue.diffeoPlots hd f x).trans (test (H ∘ f)))
  intro p hp
  have zero (x : Upper d) : path J β 0 x = x :=
    path_fixed (.inl (by simp [weight]))
  have eq : H =ᶠ[𝓝 p] path J β 1 := by
    filter_upwards [he p hp] with x hx
    exact (congrArg H (zero x).symm).trans hx
  refine ⟨eq.eq_of_nhds.trans (base 1 p hp),?_⟩
  by_cases h : p.val ∈ tsupport β
  · filter_upwards [eq,(data p.val ⟨hp,h⟩).formula bound] with x hx hh
    rw [hx,(hh 1).1]
    simp [blend,weight]
  filter_upwards [eq,stat p hp (fun ha => h ha.2),continuous_subtype_val.continuousAt.eventually
    ((isClosed_tsupport β).isOpen_compl.eventually_mem h)] with x hx hh hz
  rw [hx,hh]
  simp [blend,image_eq_zero_of_notMem_tsupport hz]

def reflect (b : Bool) (d : ℕ) : Space d ≃ₜ Space d :=
  if b then Homeomorph.neg _ else Homeomorph.refl _

@[simp] lemma twice (b : Bool) (x : Space d) : reflect b d (reflect b d x) = x := by
  cases b <;> simp [reflect]

lemma reflSmooth (b : Bool) : ContDiff ℝ (⊤ : ℕ∞) (reflect b d) := by
  cases b
  · exact contDiff_id
  exact contDiff_id.neg

def double (H : Bool → Upper d ≃ₜ Upper d) (x : Space d) : Space d :=
  if h : 0 ≤ height x then (H false ⟨x,h⟩).val
  else -(H true ⟨-x,show 0 ≤ -height x from neg_nonneg.mpr (le_of_not_ge h)⟩).val

def Fixes (H : Bool → Upper d ≃ₜ Upper d) : Prop :=
  ∀ b x, height x.val = 0 → H b x = x

lemma double_eq {H : Bool → Upper d ≃ₜ Upper d} (fix : Fixes H) (b : Bool) (x : Upper d) :
    double H (reflect b d x.val) = reflect b d (H b x).val := by
  cases b
  · exact dite_eq_left x.property
  change double H (-x.val) = -(H true x).val
  unfold double
  split
  · rename_i h
    have h' : 0 ≤ -height x.val := h
    have zero := le_antisymm (neg_nonneg.mp h') (show 0 ≤ height x.val from x.property)
    have neg : height (-x.val) = 0 := neg_eq_zero.mpr zero
    rw [fix false _ neg,fix true _ zero]
  · congr 3
    exact Subtype.ext (neg_neg _)

lemma double_cont {H : Bool → Upper d ≃ₜ Upper d} (fix : Fixes H) : Continuous (double H) := by
  let S := ModelData.halfSpaceSet (d+1)
  have cont (b : Bool) : ContinuousOn (double H ∘ reflect b d) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((reflect b d).continuous.comp (continuous_subtype_val.comp
      (H b).continuous)).congr fun x => (double_eq fix b x).symm
  have cl : IsClosed S := isClosed_le continuous_const (continuous_apply (Fin.last d))
  have cc : ContinuousOn (double H) (Neg.neg ⁻¹' S) := by
    have hn := (cont true).comp continuous_neg.continuousOn
      (show MapsTo Neg.neg (Neg.neg ⁻¹' S) S from fun _ h => h)
    exact hn.congr fun x _ => congrArg (double H) (neg_neg x).symm
  have cov : S ∪ Neg.neg ⁻¹' S = univ := by
    apply eq_univ_of_forall
    intro x
    exact (le_total 0 (height x)).imp_right (fun h => neg_nonneg.mpr h)
  have cp : ContinuousOn (double H) S := cont false
  exact continuousOn_univ.mp (cov ▸ cp.union_of_isClosed cc cl (cl.preimage continuous_neg))

lemma casesSide (x : Space d) : ∃ b : Bool, ∃ y : Upper d, reflect b d y.val = x := by
  rcases le_total 0 (height x) with h|h
  · exact ⟨false,⟨x,h⟩,rfl⟩
  exact ⟨true,⟨-x,show 0 ≤ -height x from neg_nonneg.mpr h⟩,neg_neg x⟩

def doubleHomeo (H : Bool → Upper d ≃ₜ Upper d) (fix : Fixes H) : Space d ≃ₜ Space d := by
  let G := fun b => (H b).symm
  have fg : Fixes G := fun b x h => (H b).symm_apply_eq.mpr (fix b x h).symm
  refine ⟨⟨double H,double G,?_,?_⟩,double_cont fix,double_cont fg⟩
  · intro x
    obtain ⟨b,y,rfl⟩ := casesSide x
    rw [double_eq fix,double_eq fg]
    simp [G]
  intro x
  obtain ⟨b,y,rfl⟩ := casesSide x
  rw [double_eq fg,double_eq fix]
  simp [G]

def Side (b : Bool) (x : Space d) := 0 ≤ height (reflect b d x)
def conjugate (b : Bool) (J : Space d → Space d) := reflect b d ∘ J ∘ reflect b d

variable {m : ℕ} {s : Set (ModelData.Euclidean m)} {x : s}
abbrev Plot (f : s → Space d) (x : s) := ambient id s f x

lemma plotCongr {f g : s → Space d} (e : f =ᶠ[𝓝 x] g) : Plot f x ↔ Plot g x := by
  constructor <;> rintro ⟨U,ho,hx,F,hf,eq⟩
  · exact ⟨U,ho,hx,F,hf,eq.trans e⟩
  exact ⟨U,ho,hx,F,hf,eq.trans e.symm⟩

lemma reflectedPlot (b : Bool) (f : s → Space d) (x : s) :
    Plot f x ↔ Plot (reflect b d ∘ f) x := by
  constructor <;> rintro ⟨U,ho,hx,F,hf,eq⟩ <;>
    refine ⟨U,ho,hx,reflect b d ∘ F,(reflSmooth b).comp_contDiffOn hf,?_⟩
  · exact eq.fun_comp _
  filter_upwards [eq] with y hy
  simp only [Function.comp_apply,id_eq] at hy ⊢
  rw [hy,twice]

lemma doubleSide {H : Bool → Upper d ≃ₜ Upper d} (fix : Fixes H)
    (b : Bool) (x : Space d) (hx : Side b x) : Side b (double H x) := by
  let y : Upper d := ⟨reflect b d x,hx⟩
  have e : x = reflect b d y.val := (twice b x).symm
  rw [e,double_eq fix]
  unfold Side
  rw [twice]
  exact (H b y).property

lemma doublePlot {H : Bool → Upper d ≃ₜ Upper d} (fix : Fixes H)
    (b : Bool) (good : ∀ y, matchesAt (ambient Subtype.val) (ambient Subtype.val) (H b) y)
    (f : s → Space d) (x : s) (h : ∀ᶠ y in 𝓝 x, Side b (f y)) :
    Plot f x ↔ Plot (double H ∘ f) x := by
  classical
  let g : s → Upper d := fun y => if u : Side b (f y) then ⟨_,u⟩ else
    ⟨reflect b d (f x),h.self_of_nhds⟩
  have e : reflect b d ∘ f =ᶠ[𝓝 x] Subtype.val ∘ g := by
    filter_upwards [h] with y hy
    simp only [Function.comp_apply,g,dite_eq_left hy]
  have e' : reflect b d ∘ double H ∘ f =ᶠ[𝓝 x] Subtype.val ∘ H b ∘ g := by
    filter_upwards [e] with y hy
    have ef : f y = reflect b d (g y).val :=
      (twice b _).symm.trans (congrArg (reflect b d) hy)
    simp only [Function.comp_apply,ef,double_eq fix,twice]
  exact (reflectedPlot b f x).trans ((plotCongr e).trans ((good _ m s g x rfl).trans
    ((plotCongr e').symm.trans (reflectedPlot b _ x).symm)))

lemma doubleGerm {H : Bool → Upper d ≃ₜ Upper d} (fix : Fixes H)
    {J : Space d → Space d} {β : Space d → ℝ}
    (germ : ∀ b (p : Upper d), height p.val = 0 →
      ∀ᶠ x in 𝓝 p, (H b x).val = blend (conjugate b J) (β ∘ reflect b d) x.val)
    (p : Space d) (hp : height p = 0) :
    double H =ᶠ[𝓝 p] blend J β := by
  have one (b : Bool) : ∀ᶠ x in 𝓝 p, Side b x → double H x = blend J β x := by
    have hz : height (reflect b d p) = 0 := by
      cases b
      · exact hp
      exact neg_eq_zero.mpr hp
    let y : Upper d := ⟨_,hz.ge⟩
    have hg : ∀ᶠ x in 𝓝[ModelData.halfSpaceSet (d+1)] (reflect b d p),
        ∀ h : 0 ≤ height x, (H b ⟨x,h⟩).val = blend (conjugate b J) (β ∘ reflect b d) x := by
      change ∀ᶠ x in 𝓝[ModelData.halfSpaceSet (d+1)] y.val, _
      rw [← map_nhds_subtype_val y]
      exact eventually_map.mpr ((germ b y hz).mono fun _ h _ => h)
    filter_upwards [(reflect b d).continuous.continuousAt.eventually
      (eventually_nhdsWithin_iff.mp hg)] with x hx
    intro h
    let v : Upper d := ⟨reflect b d x,h⟩
    calc
      double H x = double H (reflect b d v.val) := congrArg _ (twice b x).symm
      _ = reflect b d (H b v).val := double_eq fix b v
      _ = reflect b d (blend (conjugate b J) (β ∘ reflect b d) v.val) :=
        congrArg _ (hx h h)
      _ = blend J β x := by
        cases b
        · rfl
        simp [v,reflect,blend,conjugate,smul_sub,smul_neg]
        try abel
  filter_upwards [one false,one true] with x h k
  rcases le_total 0 (height x) with hx|hx
  · exact h hx
  exact k (neg_nonneg.mpr hx)

lemma plotComp {f : s → Space d} {F : Space d → Space d}
    (h : Nice F (f x)) (hf : Plot f x) : Plot (F ∘ f) x := by
  obtain ⟨V,hv,hy,j,hj,ej⟩ := hf
  obtain ⟨U,ho,hx,hF⟩ := h
  have hu : j x.val ∈ U := by rw [show j x.val = f x from ej.eq_of_nhds]; exact hx
  exact ⟨V ∩ j ⁻¹' U,hj.continuousOn.isOpen_inter_preimage hv ho,⟨hy,hu⟩,
    F ∘ j,hF.comp (hj.mono inter_subset_left) (fun _ ht => ht.2),ej.fun_comp F⟩

lemma plotInvertible {f : s → Space d} {F : Space d → Space d}
    (hc : ContinuousAt f x) (h : Nice F (f x))
    (bi : Function.Bijective (fderiv ℝ F (f x))) :
    Plot f x ↔ Plot (F ∘ f) x := by
  refine ⟨plotComp h,fun hf => ?_⟩
  obtain ⟨U,ho,hu,hF⟩ := h
  obtain ⟨j,hp,hj,hi⟩ := InteriorInverse.euclidean_inverse (⊤ : ℕ∞) (by simp) _ U ho hF
    (f x) hu _ ((hF.contDiffAt (ho.mem_nhds hu)).differentiableAt
      (by simp)).hasFDerivAt bi
  subst F
  have inv : Nice j.symm (j (f x)) := ⟨_,j.open_target,j.map_source hp,hi⟩
  refine (plotCongr ?_).mp (plotComp (F := j.symm) inv hf)
  exact (hc.eventually (j.open_source.eventually_mem hp)).mono fun _ hy => j.left_inv hy

structure Correction (J : Space d → Space d) (β : Space d → ℝ)
    (U : Set (Space d)) (H : Space d ≃ₜ Space d) : Prop where
  out : EqOn H id Uᶜ
  side : ∀ b x, Side b x → Side b (H x)
  zero : ∀ p ∈ plane d, H p = p
  germ : ∀ p ∈ plane d, H =ᶠ[𝓝 p] blend J β
  plots : ∀ {m : ℕ} (s : Set (ModelData.Euclidean m)) (f : s → Space d) (x : s),
    ∀ b, (∀ᶠ y in 𝓝 x, Side b (f y)) → (Plot f x ↔ Plot (H ∘ f) x)

theorem correction (J : Space d → Space d) (β : Space d → ℝ)
    (bound : ∀ x, β x ∈ Icc (0:ℝ) 1) (hb : ContDiff ℝ (⊤ : ℕ∞) β)
    {U : Set (Space d)} (ou : IsOpen U) (sub : tsupport β ⊆ U)
    (compact : HasCompactSupport β)
    (data : ∀ b x, x ∈ plane d → reflect b d x ∈ tsupport β → HalfData (conjugate b J) x) :
    ∃ H : Space d ≃ₜ Space d, Correction J β U H := by
  have half (b : Bool) := halfExtension (conjugate b J) (β ∘ reflect b d)
    (fun x => bound _) (hb.comp (reflSmooth b)) (ou.preimage (reflect b d).continuous)
    (by rw [tsupport_comp_eq_preimage]; exact preimage_mono sub)
    (compact.comp_homeomorph _) (by
      rw [tsupport_comp_eq_preimage]
      exact fun x hx => data b x hx.1 hx.2)
  choose H out good atZero using half
  have fix : Fixes H := fun b x h => (atZero b x h).1
  refine ⟨doubleHomeo H fix,?_,doubleSide fix,?_,
    doubleGerm fix (fun b p h => (atZero b p h).2),fun s f x b => doublePlot fix b (good b) f x⟩
  · intro x hx
    obtain ⟨b,y,rfl⟩ := casesSide x
    exact (double_eq fix b y).trans (congrArg (fun u : Upper d => reflect b d u.val)
      (out b (show y ∈ (Subtype.val ⁻¹' ((reflect b d) ⁻¹' U))ᶜ from hx)))
  intro x hx
  exact (double_eq fix false ⟨x,(show height x = 0 from hx).ge⟩).trans
    (congrArg Subtype.val (fix false ⟨x,(show height x = 0 from hx).ge⟩ hx))

lemma Correction.full {J : Space d → Space d} {β : Space d → ℝ}
    {U : Set (Space d)} {H : Space d ≃ₜ Space d} (h : Correction J β U H)
    (hb : ContDiff ℝ (⊤ : ℕ∞) β) (bound : ∀ x, β x ∈ Icc (0:ℝ) 1)
    {f : s → Space d} (hc : ContinuousAt f x) (hp : f x ∈ plane d)
    (data : HalfData J (f x)) (nice : Nice J (f x)) :
    Plot f x ↔ Plot (H ∘ f) x := by
  obtain ⟨j,hj,ej,sur⟩ := data.ext
  have e : fderiv ℝ J (f x) = fderiv ℝ j (f x) :=
    (uniqueDiffOn_halfSpaceSet (d+1)).eq (show f x ∈ ModelData.halfSpaceSet (d+1)
      from (show height (f x) = 0 from hp).ge) nice.diff.hasFDerivAt.hasFDerivWithinAt
      (hj.diff.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq ej.symm
        (ej.eq_of_nhdsWithin (show height (f x) = 0 from hp).ge).symm)
  rw [← e] at sur
  have half : ∀ᶠ y in 𝓝 (f x), 0 ≤ height y → 0 ≤ height (J y) := by
    filter_upwards [data.fixed,data.sign] with y hf hs
    intro hy
    rcases hy.eq_or_lt with he|he
    · rwa [hf he.symm]
    exact (hs he).le
  have bi := blendBijective hp nice.diff sur data.fixed half (hb.differentiable (by simp) _) (bound _)
  have n : Nice (blend J β) (f x) := by
    obtain ⟨V,vo,vx,hv⟩ := nice
    exact ⟨V,vo,vx,contDiffOn_id.add (hb.contDiffOn.smul (hv.sub contDiffOn_id))⟩
  exact (plotInvertible hc n bi).trans (plotCongr (hc.eventually (h.germ _ hp).symm))

def encode (d : ℕ) : (ℝ × V d) ≃L[ℝ] Space d :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (EuclideanSpace.equiv (Fin d) ℝ)).trans
    ((pack d).trans (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ)
      (Equiv.swap 0 (Fin.last d))))

lemma height_encode (x : ℝ × V d) : height (encode d x) = x.1 := by
  let e := Equiv.swap (0 : Fin (d+1)) (Fin.last d)
  let v := pack d (x.1,EuclideanSpace.equiv (Fin d) ℝ x.2)
  change (e.piCongrLeft (fun _ => ℝ) v) (Fin.last d) = x.1
  have h := Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e v 0
  rw [show e 0 = Fin.last d from Equiv.swap_apply_left _ _] at h
  exact h.trans (Fin.cons_zero (α := fun _ : Fin (d+1) => ℝ) x.1 (EuclideanSpace.equiv (Fin d) ℝ x.2))

lemma discretePoint (a : HandleData.Sphere 1) : ∀ᶠ b in 𝓝 a, b = a := by
  have val (u : HandleData.Sphere 1) : |u.val 0| = 1 := by
    have e : u.val = WithLp.toLp 2 (Function.const (Fin 1) (u.val 0)) := by
      ext i
      exact congrArg u.val (Subsingleton.elim i 0)
    have h := u.property
    rw [e,PiLp.norm_toLp_const' ] at h
    simpa using h
  have alt (u : HandleData.Sphere 1) : u = a ∨ u.val = -a.val := by
    rcases (abs_eq_abs.mp ((val u).trans (val a).symm)) with e|e
    · left
      apply Subtype.ext
      ext i
      rwa [Subsingleton.elim i 0]
    right
    ext i
    rw [Subsingleton.elim i 0]
    exact e
  have ne : a.val ≠ -a.val := by
    intro h
    have h' : a.val 0 = -a.val 0 := congrFun (congrArg (EuclideanSpace.equiv (Fin 1) ℝ) h) 0
    have e := val a
    rw [show a.val 0 = 0 by linarith,abs_zero] at e
    exact zero_ne_one e
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (isClosed_singleton.isOpen_compl.eventually_mem ne)] with b hb
  exact (alt b).resolve_right hb

section Window
variable {n : ℕ} {W Y : Body.{u} n} {a : Wall 1 d → W.X}
  {P : Attachment W Y a} {z : Wall 1 d}
abbrev Domain (c : Panel P z) := c.Base × Bi c.r
variable (c : Panel P z) (ψ : Wall 1 d ≃ₜ Wall 1 d)

def read (p : Domain c) := encode d (p.2.val,(ψ (c.i p.1)).2.val)
lemma read_cont : Continuous (read c ψ) :=
  (encode d).continuous.comp ((continuous_subtype_val.comp continuous_snd).prodMk
    (continuous_subtype_val.comp (ψ.continuous.comp (c.openBase.continuous.comp continuous_fst)).snd))

lemma read_height (p : Domain c) : height (read c ψ p) = p.2.val := height_encode _

lemma read_plot (sm : ∀ w, matchesAt (wallPlots 1 d) (wallPlots 1 d) ψ w)
    (g : s → Domain c) (x : s) (cg : ContinuousAt g x) :
    panelPlots c.i c.r s g x ↔ Plot (read c ψ ∘ g) x := by
  have he := sm _ m s (c.i ∘ Prod.fst ∘ g) x rfl
  let w := ψ ∘ c.i ∘ Prod.fst ∘ g
  have cw : ContinuousAt w x :=
    ψ.continuous.continuousAt.comp (c.openBase.continuous.continuousAt.comp cg.fst)
  have const := cw.fst.eventually (discretePoint (w x).1)
  constructor
  · rintro ⟨hw,ht⟩
    obtain ⟨U,ho,hx,F,hF,eF⟩ := he.mp hw
    obtain ⟨V,vo,vx,T,hT,eT⟩ := ht
    refine ⟨U ∩ V,ho.inter vo,⟨hx,vx⟩,fun y => encode d (T y,(F y).2),
      (encode d).contDiff.comp_contDiffOn ((hT.mono inter_subset_right).prodMk
        (hF.snd.mono inter_subset_left)),?_⟩
    filter_upwards [eF,eT] with y h k
    simp only [h,k,Function.comp_apply,read,id_eq]
  rintro ⟨U,ho,hx,F,hF,eF⟩
  let L := (encode d).symm ∘ F
  have hl : ContDiffOn ℝ (⊤ : ℕ∞) L U := (encode d).symm.contDiff.comp_contDiffOn hF
  have el : ∀ᶠ y in 𝓝 x, L y.val = ((g y).2.val,(w y).2.val) := by
    filter_upwards [eF] with y h
    exact (congrArg (encode d).symm h).trans ((encode d).symm_apply_apply _)
  refine ⟨he.mpr ⟨U,ho,hx,fun y => ((w x).1.val,(L y).2),
    contDiffOn_const.prodMk hl.snd,?_⟩,U,ho,hx,fun y => (L y).1,hl.fst,
    el.mono fun _ h => congrArg Prod.fst h⟩
  filter_upwards [el,const] with y h k
  exact Prod.ext (congrArg Subtype.val k.symm) (show (L y.val).2 = (w y).2.val by rw [h])

def center (z : Wall 1 d) := encode d (0,z.2.val)

/-- A window parametrizes the panel in the common Euclidean coordinates.
The first sphere coordinate of the marked wall is locally constant. -/
structure Window where
  D : Set (Space d)
  op : IsOpen D
  mem : center (ψ z) ∈ D
  e : Space d → Domain c
  atCenter : e (center (ψ z)) = c.origin
  cont : ∀ x ∈ D, ContinuousAt e x
  right : ∀ x ∈ D, read c ψ (e x) = x
  left : ∀ x ∈ D, ∀ᶠ p in 𝓝 (e x), e (read c ψ p) = p
  fst : ∀ x ∈ D, (ψ (c.i (e x).1)).1 = (ψ z).1
  sides : ∀ x ∈ D, (c.j (e x) ∈ range P.old ↔ 0 ≤ (e x).2.val) ∧
      (c.j (e x) ∈ range P.block ↔ (e x).2.val ≤ 0)
  plots : ∀ x ∈ D, ∀ {m : ℕ} (s : Set (ModelData.Euclidean m)) (g : s → Domain c)
    (p : s), g p = e x → ContinuousAt g p →
    (panelPlots c.i c.r s g p ↔ tests P.rounding id s (c.j ∘ g) p)

def diskAt (w : Wall 1 d) (v : V d) : Disk d :=
  if h : ‖v‖ ≤ 1 then ⟨v,h⟩ else w.2

def mark (w : Wall 1 d) (x : Space d) : Wall 1 d × ℝ :=
  ((w.1,diskAt w ((encode d).symm x).2),((encode d).symm x).1)

def label (p : Domain c) : Wall 1 d × ℝ := (ψ (c.i p.1),p.2.val)

lemma label_open : IsOpenEmbedding (label c ψ) :=
  (ψ.isOpenEmbedding.comp c.openBase).prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal

lemma marked (p : Domain c) (h : (ψ (c.i p.1)).1 = (ψ z).1) :
    mark (ψ z) (read c ψ p) = label c ψ p := by
  simp only [mark,read,ContinuousLinearEquiv.symm_apply_apply,label,diskAt,
    dite_eq_left (ψ (c.i p.1)).2.property]
  exact Prod.ext (Prod.ext h.symm rfl) rfl

lemma mark_cont (w : Wall 1 d) (x : Space d) (hx : ‖((encode d).symm x).2‖ < 1) :
    ContinuousAt (mark w) x := by
  have he := (encode d).symm.continuous.continuousAt (x := x)
  refine (continuousAt_const.prodMk ?_).prodMk he.fst
  apply IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr
  refine he.snd.congr ?_
  filter_upwards [he.snd.norm.eventually (gt_mem_nhds hx)] with y hy
  exact (congrArg Subtype.val (dite_eq_left (show ‖((encode d).symm y).2‖ ≤ 1 from le_of_lt hy)
    (t := fun h => (⟨((encode d).symm y).2,h⟩ : Disk d)) (e := fun _ => w.2))).symm

theorem window (hz : ‖(ψ z).2.val‖ < 1) : Nonempty (Window c ψ) := by
  let p := center (ψ z)
  have ec : read c ψ c.origin = p := by simp [read,Panel.origin,c.mark,p,center]
  have ic : (ψ (c.i c.origin.1)).1 = (ψ z).1 := by rw [show c.origin.1 = c.center from rfl,c.mark]
  have mc : mark (ψ z) p = label c ψ c.origin := ec ▸ marked c ψ c.origin ic
  have : Nonempty (Domain c) := ⟨c.origin⟩
  let e := Function.invFun (label c ψ) ∘ mark (ψ z)
  have lab := label_open c ψ
  have ep : e p = c.origin := by
    rw [show e p = Function.invFun (label c ψ) (mark (ψ z) p) from rfl,mc]
    exact Function.leftInverse_invFun lab.injective _
  have hp : ‖((encode d).symm p).2‖ < 1 := by simpa [p,center] using hz
  have nn : ∀ᶠ x in 𝓝 p, ‖((encode d).symm x).2‖ < 1 :=
    (encode d).symm.continuous.snd.norm.continuousAt.eventually (gt_mem_nhds hp)
  have eq : label c ψ ∘ e =ᶠ[𝓝 p] mark (ψ z) :=
    ((mark_cont _ _ hp).eventually (lab.isOpen_range.eventually_mem ⟨_,mc.symm⟩)).mono
      fun _ h => Function.invFun_eq h
  have ce : ContinuousAt e p := lab.isInducing.continuousAt_iff.mpr
    ((mark_cont _ _ hp).congr eq.symm)
  have tend : Tendsto e (𝓝 p) (𝓝 c.origin) := ep ▸ ce.tendsto
  obtain ⟨D,hd,od,pd⟩ := mem_nhds_iff.mp
    ((nn.and eq).and (tend.eventually (c.sides.and c.plots)))
  have leq (x) (h : x ∈ D) : label c ψ (e x) = mark (ψ z) x := (hd h).1.2
  have fst (x) (h : x ∈ D) : (ψ (c.i (e x).1)).1 = (ψ z).1 :=
    congrArg (fun u => u.1.1) (leq x h)
  refine ⟨⟨D,od,pd,e,ep,?_,?_,?_,fst,fun x h => (hd h).2.1,fun x h _ => (hd h).2.2 _⟩⟩
  · intro x h
    exact lab.isInducing.continuousAt_iff.mpr ((mark_cont _ _ (hd h).1.1).congr
      ((od.eventually_mem h).mono fun y hy => (leq y hy).symm))
  · intro x h
    have ex := congrArg (fun u : Wall 1 d × ℝ => (u.2,u.1.2.val)) (leq x h)
    change encode d _ = x
    apply (encode d).eq_symm_apply.mp
    simp only [label,mark,diskAt,dite_eq_left (show ‖((encode d).symm x).2‖ ≤ 1 from
      le_of_lt (hd h).1.1)] at ex
    exact ex
  intro x h
  have cf := (ψ.continuous.comp (c.openBase.continuous.comp
    (continuous_fst (Y := Bi c.r)))).fst
  filter_upwards [cf.continuousAt.eventually (discretePoint (ψ (c.i (e x).1)).1)] with y hy
  change Function.invFun _ _ = _
  rw [marked c ψ y (hy.trans (fst x h))]
  exact Function.leftInverse_invFun lab.injective _

variable {c ψ}
namespace Window

def draw (A : Window c ψ) : Space d → Y.X := c.j ∘ A.e
def coord (_A : Window c ψ) (y : Y.X) : Space d :=
  letI : Nonempty (Domain c) := ⟨c.origin⟩
  read c ψ (Function.invFun c.j y)

variable (A : Window c ψ) {p : Space d}
lemma height_eq (h : p ∈ A.D) : height p = (A.e p).2.val :=
  (congrArg height (A.right p h)).symm.trans (read_height _ _ _)

lemma coord_j (u : Domain c) : A.coord (c.j u) = read c ψ u := by
  let : Nonempty (Domain c) := ⟨c.origin⟩
  exact congrArg (read c ψ) (Function.leftInverse_invFun c.emb.injective u)

lemma coord_draw (h : p ∈ A.D) : A.coord (A.draw p) = p :=
  (A.coord_j _).trans (A.right p h)

lemma draw_cont (h : p ∈ A.D) : ContinuousAt A.draw p :=
  c.emb.continuous.continuousAt.comp (A.cont p h)

lemma leftNear (h : p ∈ A.D) :
    ContinuousAt A.coord (A.draw p) ∧ A.draw ∘ A.coord =ᶠ[𝓝 (A.draw p)] id := by
  constructor
  · apply c.emb.continuousAt_iff.mp
    rw [show A.coord ∘ c.j = read c ψ from funext A.coord_j]
    exact (read_cont _ _).continuousAt
  rw [draw,Function.comp_apply,← c.emb.map_nhds_eq]
  refine eventually_map.mpr ((A.left p h).mono fun u hu => ?_)
  change c.j (A.e (A.coord (c.j u))) = c.j u
  rw [A.coord_j,hu]

lemma tested (sm : ∀ w, matchesAt (wallPlots 1 d) (wallPlots 1 d) ψ w)
    (f : s → Space d) (x : s) (hc : ContinuousAt f x) (h : f x ∈ A.D) :
    Plot f x ↔ tests P.rounding id s (A.draw ∘ f) x := by
  have cg := (A.cont _ h).comp hc
  have eq : read c ψ ∘ A.e ∘ f =ᶠ[𝓝 x] f :=
    (hc.eventually (A.op.eventually_mem h)).mono fun _ hy => A.right _ hy
  exact (plotCongr eq).symm.trans ((read_plot c ψ sm _ x cg).symm.trans
    (A.plots _ h s _ x rfl cg))

lemma drawSides (h : p ∈ A.D) :
    (A.draw p ∈ range P.old ↔ 0 ≤ height p) ∧
    (A.draw p ∈ range P.block ↔ height p ≤ 0) := by
  rw [A.height_eq h]
  exact A.sides _ h

lemma drawZero (h : p ∈ A.D) (hp : height p = 0) :
    A.draw p = P.old (a (ψ.symm (mark (ψ z) p).1)) := by
  have eq := marked c ψ _ (A.fst p h)
  rw [A.right _ h] at eq
  rw [eq]
  change c.j (A.e p) = P.old (a (ψ.symm (ψ (c.i (A.e p).1))))
  rw [ψ.symm_apply_apply]
  exact c.zero _ _ ((A.height_eq h).symm.trans hp)

lemma restrictOpen {D : Set (Space d)} (ho : IsOpen D) (sub : D ⊆ A.D) :
    IsOpenEmbedding (D.domRestrict A.e) := by
  have cf : Continuous (D.domRestrict A.e) := continuousOn_iff_continuous_domRestrict.mp
    fun x hx => (A.cont x (sub hx)).continuousWithinAt
  have emb : IsEmbedding (D.domRestrict A.e) := by
    apply IsEmbedding.of_comp cf (read_cont c ψ)
    rw [show read c ψ ∘ D.domRestrict A.e = Subtype.val from funext fun y => A.right _ (sub y.property)]
    exact IsEmbedding.subtypeVal
  refine ⟨emb,isOpen_iff_mem_nhds.mpr ?_⟩
  rintro _ ⟨x,rfl⟩
  have hx : read c ψ (A.e x.val) ∈ D := (A.right _ (sub x.property)).symm ▸ x.property
  filter_upwards [A.left _ (sub x.property),
    (read_cont c ψ).continuousAt.eventually (ho.eventually_mem hx)] with y hy h
  exact ⟨⟨_,h⟩,hy⟩

end Window
end Window

lemma signSide (b : Bool) (x : Space d) :
    Side b x ↔ if b then height x ≤ 0 else 0 ≤ height x := by
  cases b
  · exact Iff.rfl
  exact neg_nonneg

lemma plotId (s : Set (Space d)) (x : s) : Plot (Subtype.val : s → Space d) x :=
  ⟨univ,isOpen_univ,mem_univ _,id,contDiffOn_id,.rfl⟩

lemma niceOfPlot {p : Space d} {J : Space d → Space d}
    (h : Plot (J ∘ (Subtype.val : ↥(univ : Set (Space d)) → Space d)) ⟨p,mem_univ _⟩) :
    Nice J p := by
  obtain ⟨U,ho,hp,F,hF,e⟩ := h
  have eq : F =ᶠ[𝓝 p] J := by
    have t : Tendsto (fun x : Space d => (⟨x,mem_univ _⟩ : (univ : Set (Space d)))) (𝓝 p)
        (𝓝 ⟨p,mem_univ _⟩) := (continuous_id.subtype_mk _).continuousAt
    exact t.eventually e
  obtain ⟨V,hv,vo,vp⟩ := mem_nhds_iff.mp eq
  exact ⟨U ∩ V,ho.inter vo,⟨hp,vp⟩,(hF.mono inter_subset_left).congr
    fun _ h => (hv h.2).symm⟩

section Changes
variable {n : ℕ} {W Y Z : Body.{u} n} {a : Wall 1 d → W.X}
  {P : Attachment W Y a} {Q : Attachment W Z a} {z w : Wall 1 d}
  {c : Panel P z} {b : Panel Q w} {ψ θ φ : Wall 1 d ≃ₜ Wall 1 d}
  {I : Set W.X} {t : ℝ} {F : Y.X ≃ₜ Z.X}
  {A : Window c ψ} {B : Window b θ}

def changeMap (A : Window c ψ) (B : Window b θ) (F : Y.X ≃ₜ Z.X) :=
  B.coord ∘ F ∘ A.draw

abbrev WallSmooth (ψ : Wall 1 d ≃ₜ Wall 1 d) :=
  ∀ w, matchesAt (wallPlots 1 d) (wallPlots 1 d) ψ w

structure Pairing (A : Window c ψ) (B : Window b θ) (F : Y.X ≃ₜ Z.X)
    (φ : Wall 1 d ≃ₜ Wall 1 d) (I : Set W.X) (t : ℝ) : Prop where
  adm : Admissible P Q φ I t F
  first : WallSmooth ψ
  second : WallSmooth θ
  atZero : ∀ x ∈ A.D ∩ B.D, height x = 0 → F (A.draw x) = B.draw x

namespace Pairing
variable (h : Pairing A B F φ I t) {p : Space d}
include h

lemma symm : Pairing B A F.symm φ.symm I t :=
  ⟨h.adm.symm,h.second,h.first,fun _ hx hz => F.symm_apply_eq.mpr
    (h.atZero _ ⟨hx.2,hx.1⟩ hz).symm⟩

lemma fixed (hp : p ∈ A.D ∩ B.D) (hz : height p = 0) : changeMap A B F p = p := by
  simp only [changeMap,Function.comp_apply,h.atZero p hp hz,B.coord_draw hp.2]

lemma near (hp : p ∈ A.D ∩ B.D) (hz : height p = 0) :
    ContinuousAt (changeMap A B F) p ∧
      ∀ᶠ y in 𝓝 p, y ∈ A.D ∩ B.D ∧ changeMap A B F y ∈ B.D ∧
        B.draw (changeMap A B F y) = F (A.draw y) ∧
        changeMap B A F.symm (changeMap A B F y) = y ∧
        ∀ r, Side r y ↔ Side r (changeMap A B F y) := by
  have cf := F.continuous.continuousAt.comp (A.draw_cont hp.1)
  have e : (F ∘ A.draw) p = B.draw p := h.atZero _ hp hz
  obtain ⟨cc,left⟩ := B.leftNear hp.2
  rw [← e] at cc left
  have ce : ContinuousAt (changeMap A B F) p := cc.comp cf
  refine ⟨ce,?_⟩
  filter_upwards [(A.op.inter B.op).eventually_mem hp,cf.eventually left,
    ce.eventually (B.op.eventually_mem ((h.fixed hp hz).symm ▸ hp.2))] with y hy ey by'
  have eq : B.draw (changeMap A B F y) = F (A.draw y) := ey
  refine ⟨hy,by',eq,?_,?_⟩
  · change A.coord (F.symm (B.draw (changeMap A B F y))) = y
    rw [eq,F.symm_apply_apply,A.coord_draw hy.1]
  intro r
  rw [signSide,signSide]
  cases r
  · change 0 ≤ height y ↔ 0 ≤ height (changeMap A B F y)
    rw [← (A.drawSides hy.1).1,← (B.drawSides by').1,eq]
    constructor
    · rintro ⟨x,hx⟩
      rw [← hx]
      exact h.adm.oldSide x
    rintro ⟨x,hx⟩
    simpa only [hx,F.symm_apply_apply] using h.adm.symm.oldSide x
  change height y ≤ 0 ↔ height (changeMap A B F y) ≤ 0
  rw [← (A.drawSides hy.1).2,← (B.drawSides by').2,eq]
  constructor
  · rintro ⟨x,hx⟩
    rw [← hx]
    exact h.adm.blockSide x
  rintro ⟨x,hx⟩
  simpa only [hx,F.symm_apply_apply] using h.adm.symm.blockSide x

lemma test (f : s → Space d) (x : s) (cf : ContinuousAt f x)
    (ha : f x ∈ A.D)
    (side : (∃ r, ∀ᶠ y in 𝓝 x, Side r (f y)) ∨ GoodAt P Q F (A.draw (f x))) :
    Plot f x ↔ tests Q.rounding id s (F ∘ A.draw ∘ f) x := by
  refine (A.tested h.first f x cf ha).trans ?_
  rcases side with ⟨r,hr⟩|good
  · apply h.adm.halves
    cases r
    · left
      filter_upwards [hr,cf.eventually (A.op.eventually_mem ha)] with y hy h'
      exact (A.drawSides h').1.mpr hy
    right
    filter_upwards [hr,cf.eventually (A.op.eventually_mem ha)] with y hy h'
    exact (A.drawSides h').2.mpr ((signSide true _).mp hy)
  exact good _ s (A.draw ∘ f) x rfl

lemma plots (f : s → Space d) (x : s) (cf : ContinuousAt f x)
    (hp : f x ∈ A.D ∩ B.D) (hz : height (f x) = 0)
    (side : (∃ r, ∀ᶠ y in 𝓝 x, Side r (f y)) ∨ GoodAt P Q F (A.draw (f x))) :
    Plot f x ↔ Plot (changeMap A B F ∘ f) x := by
  obtain ⟨ce,near⟩ := h.near hp hz
  have eq : B.draw ∘ changeMap A B F ∘ f =ᶠ[𝓝 x] F ∘ A.draw ∘ f :=
    (cf.eventually near).mono fun _ hy => hy.2.2.1
  exact (h.test f x cf hp.1 side).trans ((testsCongr _ eq).symm.trans
    (B.tested h.second _ x (ce.comp cf) (by rw [Function.comp_apply,h.fixed hp hz]; exact hp.2)).symm)

lemma fullNice (hp : p ∈ A.D ∩ B.D) (hz : height p = 0) (good : GoodAt P Q F (A.draw p)) :
    Nice (changeMap A B F) p :=
  niceOfPlot ((h.plots Subtype.val ⟨p,mem_univ _⟩ continuous_subtype_val.continuousAt
    hp hz (.inr good)).mp (plotId _ _))

lemma halfGerm (r : Bool) (hp : reflect r d p ∈ A.D ∩ B.D) (hz : height p = 0) :
    ∃ j, Nice j p ∧ j =ᶠ[𝓝[ModelData.halfSpaceSet (d+1)] p] conjugate r (changeMap A B F) := by
  let x : Upper d := ⟨p,hz.ge⟩
  let f := reflect r d ∘ (Subtype.val : Upper d → Space d)
  have hs (y : Upper d) : Side r (f y) := by
    unfold Side f
    rw [Function.comp_apply,twice]
    exact y.property
  have z : height (f x) = 0 := by cases r; exact hz; exact neg_eq_zero.mpr hz
  have pl : Plot f x := (reflectedPlot r _ _).mp (plotId _ _)
  have pc := (h.plots f x ((reflect r d).continuous.comp continuous_subtype_val).continuousAt
    hp z (.inl ⟨r,Eventually.of_forall hs⟩)).mp pl
  obtain ⟨U,ho,hu,j,hj,ej⟩ := (reflectedPlot r _ _).mp pc
  refine ⟨j,⟨U,ho,hu,hj⟩,?_⟩
  change j =ᶠ[𝓝[ModelData.halfSpaceSet (d+1)] x.val] _
  rw [← map_nhds_subtype_val x]
  exact ej

lemma halfData (r : Bool) (hp : reflect r d p ∈ A.D ∩ B.D) (hz : height p = 0) :
    HalfData (conjugate r (changeMap A B F)) p := by
  let E := changeMap A B F
  let J := changeMap B A F.symm
  have zp : height (reflect r d p) = 0 := by cases r; exact hz; exact neg_eq_zero.mpr hz
  have ho := (reflect r d).continuous.continuousAt (x := p)
  have near := ho.eventually (h.near hp zp).2
  have fixed : ∀ᶠ y in 𝓝 p, height y = 0 → conjugate r E y = y := by
    filter_upwards [near] with y hy
    intro zero
    have e : height (reflect r d y) = 0 := by cases r; exact zero; exact neg_eq_zero.mpr zero
    change reflect r d (changeMap A B F (reflect r d y)) = y
    rw [h.fixed hy.1 e,twice]
  have sign : ∀ᶠ y in 𝓝 p, 0 < height y → 0 < height (conjugate r E y) := by
    filter_upwards [near] with y hy
    intro pos
    have iff : Side (!r) (reflect r d y) ↔ Side (!r) (E (reflect r d y)) := hy.2.2.2.2 _
    change 0 < height (reflect r d (E (reflect r d y)))
    cases r
    · have n : ¬ Side true y := fun h => pos.not_ge ((signSide true _).mp h)
      exact lt_of_not_ge fun e => n (iff.mpr ((signSide true _).mpr e))
    · change 0 < -height (E (-y))
      apply neg_pos.mpr
      exact lt_of_not_ge fun e => pos.not_ge (neg_nonneg.mp (iff.mpr e))
  refine ⟨fixed,sign,?_⟩
  obtain ⟨j,hj,ej⟩ := h.halfGerm r hp hz
  obtain ⟨k,hk,ek⟩ := h.symm.halfGerm r ⟨hp.2,hp.1⟩ hz
  have kp : k p = p := (ek.eq_of_nhdsWithin hz.ge).trans (by
    simp only [conjugate,Function.comp_apply,h.symm.fixed ⟨hp.2,hp.1⟩ zp,twice])
  refine ⟨j,hj,ej,halfSurjective hz hj.diff hk.diff kp ?_⟩
  have ct : Tendsto k (𝓝 p) (𝓝 p) := by simpa only [kp] using hk.diff.continuousAt.tendsto
  have posJ : ∀ᶠ y in 𝓝 p, 0 ≤ height y → 0 ≤ height (conjugate r J y) := by
    filter_upwards [ho.eventually (h.symm.near ⟨hp.2,hp.1⟩ zp).2] with y hy
    intro h0
    exact (hy.2.2.2.2 r).mp (by unfold Side; rw [twice]; exact h0)
  filter_upwards [ek,((ct.eventually (eventually_nhdsWithin_iff.mp ej)).filter_mono
    nhdsWithin_le_nhds), (ho.eventually (h.symm.near ⟨hp.2,hp.1⟩ zp).2).filter_mono
      nhdsWithin_le_nhds,posJ.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with y ey jy hy py sy
  have ky : k y ∈ ModelData.halfSpaceSet (d+1) := ey.symm ▸ py sy
  rw [Function.comp_apply,jy ky,ey]
  simp only [conjugate,Function.comp_apply,twice,id_eq]
  have inv : changeMap A B F (changeMap B A F.symm (reflect r d y)) = reflect r d y :=
    hy.2.2.2.1
  rw [inv,twice]

end Pairing

lemma continuous_height : Continuous (height (d := d)) := continuous_apply _

theorem Pairing.regular (h : Pairing A B F φ I t)
    {β : Space d → ℝ} (bound : ∀ x, β x ∈ Icc (0:ℝ) 1) (hb : ContDiff ℝ (⊤ : ℕ∞) β)
    {U : Set (Space d)} {H : Space d ≃ₜ Space d}
    (corr : Correction (changeMap B A F.symm) β U H)
    (f : s → Space d) (x : s) (cf : ContinuousAt f x)
    (hp : f x ∈ A.D ∩ B.D) (ha : H (f x) ∈ A.D)
    (side : (∃ r, ∀ᶠ y in 𝓝 x, Side r (f y)) ∨ GoodAt P Q F (A.draw (f x)) ∨
      (height (f x) = 0 → β =ᶠ[𝓝 (f x)] 1)) :
    Plot f x ↔ tests Q.rounding id s (F ∘ A.draw ∘ H ∘ f) x := by
  have ch := H.continuous.continuousAt.comp cf
  by_cases hs : ∃ r, ∀ᶠ y in 𝓝 x, Side r (f y)
  · obtain ⟨r,hr⟩ := hs
    exact (corr.plots s f x r hr).trans (h.test _ x ch ha
      (.inl ⟨r,hr.mono fun y hy => corr.side _ _ hy⟩))
  have hz : height (f x) = 0 := by
    rcases lt_trichotomy (height (f x)) 0 with u|u|u
    · exact (hs ⟨true,((continuous_height.continuousAt.comp cf).eventually
        (gt_mem_nhds u)).mono fun y hy => (signSide true _).mpr (le_of_lt hy)⟩).elim
    · exact u
    exact (hs ⟨false,((continuous_height.continuousAt.comp cf).eventually
      (lt_mem_nhds u)).mono fun y hy => (signSide false _).mpr (le_of_lt hy)⟩).elim
  have fix := corr.zero (f x) hz
  rcases side.resolve_left hs with good|one
  · have good' : GoodAt Q P F.symm (B.draw (f x)) := by
      rw [← h.atZero _ hp hz]
      exact goodInverse good
    have hn := h.symm.fullNice ⟨hp.2,hp.1⟩ hz good'
    have hd : HalfData (changeMap B A F.symm) (f x) :=
      h.symm.halfData false ⟨hp.2,hp.1⟩ hz
    exact (corr.full hb bound cf hz hd hn).trans
      (h.test _ x ch ha (.inr (by rwa [Function.comp_apply,fix])))
  have eq : F ∘ A.draw ∘ H ∘ f =ᶠ[𝓝 x] B.draw ∘ f := by
    filter_upwards [cf.eventually (corr.germ (f x) hz),cf.eventually (one hz),
      cf.eventually (h.symm.near ⟨hp.2,hp.1⟩ hz).2] with y hy h1 he
    have hy' : H (f y) = changeMap B A F.symm (f y) := by
      rw [hy,blend,show β (f y) = 1 from h1,one_smul,add_sub_cancel]
    exact (congrArg (F ∘ A.draw) hy').trans
      ((congrArg F he.2.2.1).trans (F.apply_symm_apply _))
  exact (B.tested h.second f x cf hp.2).trans (testsCongr _ eq).symm

lemma invariant {H : Space d ≃ₜ Space d} {D U : Set (Space d)}
    (hd : U ⊆ D) (fix : EqOn H id Uᶜ) : MapsTo H D D := by
  intro x hx
  by_contra hn
  have e : H x = x := H.injective (fix (mt (@hd _) hn))
  exact hn (e.symm ▸ hx)

lemma transfer (A : Window c ψ) {C U : Set (Space d)} (cc : IsCompact C)
    (sub : C ⊆ A.D) (uc : U ⊆ C) {H : Space d ≃ₜ Space d} (fix : EqOn H id Uᶜ) :
    ∃ L : Domain c ≃ₜ Domain c, EqOn L id (A.e '' C)ᶜ ∧
      ∀ x ∈ A.D, L (A.e x) = A.e (H x) := by
  let D := A.D
  have hd : U ⊆ D := uc.trans sub
  have hs : EqOn H.symm id Uᶜ := fun x hx => H.symm_apply_eq.mpr (fix hx).symm
  let T : D ≃ₜ D := {
    toFun := fun x => ⟨H x.val,invariant hd fix x.property⟩
    invFun := fun x => ⟨H.symm x.val,invariant hd hs x.property⟩
    left_inv := fun x => Subtype.ext (H.symm_apply_apply x.val)
    right_inv := fun x => Subtype.ext (H.apply_symm_apply x.val)
    continuous_toFun := (H.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (H.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have obs := A.restrictOpen A.op Subset.rfl
  have ck : IsCompact ((Subtype.val : D → Space d) ⁻¹' C) := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [image_preimage_eq_of_subset (by rwa [Subtype.range_coe])]
    exact cc
  have := c.openBase.isEmbedding.t2Space
  obtain ⟨L,eq,out⟩ := alignOpen obs (obs.comp T.isOpenEmbedding) ck
    (fun x hx => congrArg A.e (fix (fun h => hx (uc h)))) (T.surjective.range_comp _).symm
  refine ⟨L,?_,fun x hx => congrFun eq ⟨x,hx⟩⟩
  intro x hx
  apply out
  rintro ⟨y,hy,e⟩
  exact hx ⟨_,hy,e⟩

lemma Pairing.transferRegular (h : Pairing A B F φ I t)
    {β : Space d → ℝ} (bound : ∀ x, β x ∈ Icc (0:ℝ) 1) (hb : ContDiff ℝ (⊤ : ℕ∞) β)
    {U : Set (Space d)} {H : Space d ≃ₜ Space d}
    (corr : Correction (changeMap B A F.symm) β U H)
    {L : Domain c ≃ₜ Domain c} (eq : ∀ y ∈ A.D, L (A.e y) = A.e (H y))
    {V : Set (Wall 1 d)} {p : Space d}
    (hp : p ∈ A.D ∩ B.D) (ha : H p ∈ A.D)
    (one : c.i (A.e p).1 ∈ V → height p = 0 → β =ᶠ[𝓝 p] 1) :
    c.Regular Q F V (A.e p) L := by
  intro m s g x gx cg side
  let f := read c ψ ∘ g
  have fx : f x = p := (congrArg (read c ψ) gx).trans (A.right p hp.1)
  have cf : ContinuousAt f x := (read_cont c ψ).continuousAt.comp cg
  have hf : f x ∈ A.D ∩ B.D := fx.symm ▸ hp
  have hh : H (f x) ∈ A.D := by rwa [fx]
  have he : A.e ∘ f =ᶠ[𝓝 x] g := by
    have en := A.left p hp.1
    rw [← gx] at en
    exact cg.eventually en
  have ec : A.e ∘ H ∘ f =ᶠ[𝓝 x] L ∘ g := by
    filter_upwards [he,cf.eventually (A.op.eventually_mem hf.1)] with y hy hu
    exact (eq _ hu).symm.trans (congrArg L hy)
  refine (A.plots p hp.1 s g x gx cg).symm.trans
    ((read_plot c ψ h.first g x cg).trans ((h.regular bound hb corr f x cf hf hh ?_).trans
      (testsCongr _ (ec.fun_comp (F ∘ c.j)))))
  rcases side with pos|neg|good|v
  · exact Or.inl ⟨false,pos.mono fun y hy => show 0 ≤ height (read c ψ (g y)) by rwa [read_height]⟩
  · exact Or.inl ⟨true,neg.mono fun y hy => (signSide true _).mpr
      (show height (read c ψ (g y)) ≤ 0 by rwa [read_height])⟩
  · right; left
    rw [fx]
    exact good
  right; right
  rw [fx]
  exact one v

lemma smoothSymm (h : WallSmooth φ) : WallSmooth φ.symm := by
  intro w m s f x _
  have e : φ ∘ φ.symm ∘ f = f := funext fun _ => φ.apply_symm_apply _
  have test := h _ m s (φ.symm ∘ f) x rfl
  rw [e] at test
  exact test.symm

lemma paired (A : Window c (Homeomorph.refl _)) {b : Panel Q (φ z)}
    (B : Window b φ.symm) (sm : WallSmooth φ) (adm : Admissible P Q φ I t F) :
    Pairing A B F φ I t := by
  refine ⟨adm,fun _ _ _ _ _ _ => Iff.rfl,smoothSymm sm,?_⟩
  intro x hx hz
  rw [A.drawZero hx.1 hz,B.drawZero hx.2 hz,adm.wallMap]
  simp

lemma center_cont : Continuous (center (d := d)) :=
  (encode d).continuous.comp (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))

lemma center_height (z : Wall 1 d) : height (center z) = 0 := height_encode _

lemma mark_center (z v : Wall 1 d) (e : v.1 = z.1) : (mark z (center v)).1 = v := by
  simp only [mark,center,ContinuousLinearEquiv.symm_apply_apply,diskAt,dite_eq_left v.2.property]
  exact Prod.ext e.symm rfl

theorem patch (A : Window c (Homeomorph.refl _)) {b : Panel Q (φ z)}
    (B : Window b φ.symm) (sm : WallSmooth φ) (U : Set (Domain c)) (hu : U ∈ 𝓝 c.origin) :
    ∃ V ∈ 𝓝 z, ∀ F : Y.X ≃ₜ Z.X, Admissible P Q φ I t F →
      ∃ (K : Set (Domain c)) (H : Domain c ≃ₜ Domain c),
        IsCompact K ∧ K ⊆ U ∧ EqOn H id Kᶜ ∧
        (∀ w ∈ V, P.old (a w) ∈ c.j '' K) ∧
        ∀ p ∈ K, (0 ≤ p.2.val → 0 ≤ (H p).2.val) ∧
          (p.2.val ≤ 0 → (H p).2.val ≤ 0) ∧
          (p.2.val = 0 → H p = p) ∧ c.Regular Q F V p H := by
  have hA : center z ∈ A.D := A.mem
  have hB : center z ∈ B.D := by simpa using B.mem
  have uh : A.e ⁻¹' U ∈ 𝓝 (center z) :=
    A.cont _ hA (by rw [show A.e (center z) = c.origin from A.atCenter]; exact hu)
  obtain ⟨C,cc,hc,sub⟩ := exists_compact_subset ((A.op.inter B.op).inter isOpen_interior)
    (show center z ∈ (A.D ∩ B.D) ∩ interior (A.e ⁻¹' U) from
      ⟨⟨hA,hB⟩,mem_interior_iff_mem_nhds.mpr uh⟩)
  have ca : C ⊆ A.D := fun _ h => (sub h).1.1
  obtain ⟨r,hr,sr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hc)
  let β : ContDiffBump (center z) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have support : tsupport β ⊆ interior C := by rw [β.tsupport_eq]; exact sr
  let V := {w : Wall 1 d | w.1 = z.1 ∧ center w ∈ C ∧ ⇑β =ᶠ[𝓝 (center w)] 1}
  have hv : V ∈ 𝓝 z := by
    filter_upwards [continuous_fst.continuousAt.eventually (discretePoint z.1),
      center_cont.continuousAt.eventually (mem_interior_iff_mem_nhds.mp hc),
      center_cont.continuousAt.eventually (eventually_eventually_nhds.mpr β.eventuallyEq_one)]
      with w hw hc he
    exact ⟨hw,hc,he⟩
  refine ⟨V,hv,?_⟩
  intro F adm
  have h := paired A B sm adm
  have bd : ∀ x, β x ∈ Icc (0:ℝ) 1 := fun x => ⟨β.nonneg,β.le_one⟩
  obtain ⟨H,corr⟩ := correction (changeMap B A F.symm) β bd β.contDiff
    isOpen_interior support β.hasCompactSupport (by
      intro r x hx hs
      have u := (sub (interior_subset (support hs))).1
      exact h.symm.halfData r ⟨u.2,u.1⟩ hx)
  obtain ⟨L,out,eq⟩ := transfer A cc ca interior_subset corr.out
  refine ⟨A.e '' C,L,cc.image_of_continuousOn (fun x hx => (A.cont x (ca hx)).continuousWithinAt),
    image_subset_iff.mpr (fun _ h => interior_subset (sub h).2),out,?_,?_⟩
  · intro w hw
    refine ⟨_,⟨center w,hw.2.1,rfl⟩,?_⟩
    have e := A.drawZero (ca hw.2.1) (center_height w)
    change A.draw (center w) = P.old (a w)
    exact e.trans (congrArg (P.old ∘ a) (mark_center z w hw.1))
  rintro _ ⟨x,hx,rfl⟩
  have ax := ca hx
  have ah := invariant (interior_subset.trans ca) corr.out ax
  refine ⟨?_,?_,?_,h.transferRegular bd β.contDiff corr eq (sub hx).1 ah ?_⟩
  · rw [eq x ax,← A.height_eq ax,← A.height_eq ah]
    exact corr.side false x
  · rw [eq x ax,← A.height_eq ax,← A.height_eq ah]
    exact fun h => (signSide true _).mp (corr.side true x ((signSide true _).mpr h))
  · intro hz
    rw [eq x ax,corr.zero x ((A.height_eq ax).trans hz)]
  intro v hz
  have u : center (c.i (A.e x).1) = x := by
    have e := A.right x ax
    unfold read at e
    rw [show (A.e x).2.val = 0 from (A.height_eq ax).symm.trans hz] at e
    exact e
  exact u ▸ v.2.2

end Changes
end Flat

theorem localCorrection : LocalCorrection.{u} := by
  intro d _ W Y Z a _ _ _ P Q φ I t sm ci di _ _ z hz _ c b
  obtain ⟨A⟩ := Flat.window c (Homeomorph.refl _) hz
  obtain ⟨B⟩ := Flat.window b φ.symm (by simpa using hz)
  exact correctInPanel c hz ci di (Flat.patch A B sm)

end JointTopology.BallTube.SignedCorrection

namespace JointTopology.BallTube
theorem smoothSignedWall : smoothSignedWallType.{u} :=
  SignedCorrection.reduceToLocal SignedCorrection.localCorrection
end JointTopology.BallTube

/-! Public names for the shared sharp chart data. The parent uses the
canonical definitions in the independent Specs directly. -/
namespace JointTopology.BallTube.SignedWall
universe u

abbrev sharp : sharpType.{u} := @BallTube.sharp.{u}
abbrev Patch : Sharp.PatchType := Sharp.Patch
abbrev coord : Sharp.coordType := @Sharp.coord
abbrev tests : Sharp.testsType.{u} := @Sharp.tests.{u}
abbrev Aligned : Sharp.AlignedType.{u} := @Sharp.Aligned.{u}

end JointTopology.BallTube.SignedWall
