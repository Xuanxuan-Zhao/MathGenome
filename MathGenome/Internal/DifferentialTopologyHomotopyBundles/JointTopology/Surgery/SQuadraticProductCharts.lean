import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SQuadraticProductCharts
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.BoundaryRegularLevels

noncomputable section
namespace JointTopology.QuadraticProduct
open SmoothManifolds ModelData HandleData QuadraticData Set Topology Filter InteriorInverse
universe u v
open BoundaryConstruction
open scoped ContDiff

private def localize {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [Nonempty A] {f : A → B} (hf : IsEmbedding f) {U : Set B}
    (ho : IsOpen U) (hs : U ⊆ range f) : OpenPartialHomeomorph A B where
  toFun := f
  invFun := Function.invFun f
  source := f ⁻¹' U
  target := U
  map_source' := fun _ h => h
  map_target' := by
    intro y hy
    change f (Function.invFun f y) ∈ U
    rwa [Function.invFun_eq (hs hy)]
  left_inv' := fun x _ => Function.leftInverse_invFun hf.injective x
  right_inv' := fun _ h => Function.invFun_eq (hs h)
  open_source := ho.preimage hf.continuous
  open_target := ho
  continuousOn_toFun := hf.continuous.continuousOn
  continuousOn_invFun := hf.isInducing.continuousOn_iff.mpr
    (continuousOn_id.congr fun _ h => Function.invFun_eq (hs h))

private lemma timeCoord (t : Time) :
    ∃ e : ℝ ≃ₜ ℝ, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      (∀ s : Time, 0 ≤ e s.val) ∧ e t.val < 2 ∧
      (∀ r : ℝ, 0 ≤ r → r < 2 → e.symm r ∈ Icc (-1 : ℝ) 1) ∧
      ∀ s : Time, e s.val < 2 → ((s.val = -1 ∨ s.val = 1) ↔ e s.val = 0) := by
  by_cases h : t.val < 1
  · refine ⟨Homeomorph.addRight 1, contDiff_id.add contDiff_const,
      contDiff_id.sub contDiff_const, ?_, ?_, ?_, ?_⟩
    · intro s
      change 0 ≤ s.val + 1
      linarith [s.property.1]
    · change t.val + 1 < 2
      linarith
    · intro r hr hr'
      change -1 ≤ r - 1 ∧ r - 1 ≤ 1
      constructor <;> linarith
    · intro s
      change s.val + 1 < 2 → (_ ↔ s.val + 1 = 0)
      intro hs
      constructor
      · rintro (h'|h') <;> linarith
      · intro he; left; linarith
  
  · have inv : ⇑(Homeomorph.subLeft (1 : ℝ)).symm = fun r => 1 - r := by
      funext r
      apply (Homeomorph.subLeft (1 : ℝ)).injective
      rw [Homeomorph.apply_symm_apply]
      change r = 1 - (1 - r)
      ring
    refine ⟨Homeomorph.subLeft 1, contDiff_const.sub contDiff_id,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [inv]
      exact contDiff_const.sub contDiff_id
    · intro s
      change 0 ≤ 1 - s.val
      linarith [s.property.2]
    · change 1 - t.val < 2
      linarith
    · intro r hr hr'
      rw [inv]
      change -1 ≤ 1 - r ∧ 1 - r ≤ 1
      constructor <;> linarith
    · intro s
      change 1 - s.val < 2 → (_ ↔ 1 - s.val = 0)
      intro hs
      constructor
      · rintro (h'|h') <;> linarith
      · intro he; right; linarith

private abbrev E := ModelData.Euclidean
private lemma halfCoord {d : ℕ} (t : Time) :
    ∃ (e : ℝ ≃ₜ ℝ) (b : ModelData.ModelChart (d+1) .halfSpace (E d × Time)),
      ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      (∀ x, (x,t) ∈ b.source) ∧
      (∀ p, (b p).val = snocEquiv d (p.1,e p.2.val)) ∧
      ∀ p ∈ b.source, (p.2.val = -1 ∨ p.2.val = 1) ↔ (b p).val (Fin.last d) = 0 := by
  obtain ⟨e,he,hi,hpos,ht,hr,hend⟩ := timeCoord t
  let f : E d × Time → ModelData.ModelSpace (d+1) .halfSpace := fun p =>
    ⟨snocEquiv d (p.1,e p.2.val), by
      change 0 ≤ snocEquiv d (p.1,e p.2.val) (Fin.last d)
      simpa using hpos p.2⟩
  have hf : IsEmbedding f := by
    apply (IsEmbedding.subtypeVal.of_comp_iff).mp
    exact (snocEquiv d).toHomeomorph.isEmbedding.comp
      (IsEmbedding.id.prodMap (e.isEmbedding.comp IsEmbedding.subtypeVal))
  let U := {y : ModelData.ModelSpace (d+1) .halfSpace | y.val (Fin.last d) < 2}
  have ho : IsOpen U :=
    isOpen_lt ((continuous_apply _).comp continuous_subtype_val) continuous_const
  have hs : U ⊆ range f := by
    intro y hy
    refine ⟨(Fin.init y.val, ⟨_,hr _ y.property hy⟩), Subtype.ext ?_⟩
    change Fin.snoc (Fin.init y.val) (e (e.symm (y.val (Fin.last d)))) = y.val
    rw [e.apply_symm_apply,Fin.snoc_init_self]
  let : Nonempty (E d × Time) := ⟨(0,t)⟩
  refine ⟨e,localize hf ho hs,he,hi,?_,fun p => rfl,?_⟩
  · intro x
    change Fin.snoc (α := fun _ : Fin (d+1) => ℝ) x (e t.val) (Fin.last d) < 2
    simpa using ht
  · intro p hp
    change Fin.snoc (α := fun _ : Fin (d+1) => ℝ) p.1 (e p.2.val) (Fin.last d) < 2 at hp
    change _ ↔ Fin.snoc (α := fun _ : Fin (d+1) => ℝ) p.1 (e p.2.val) (Fin.last d) = 0
    rw [Fin.snoc_last] at hp ⊢
    exact hend _ hp

private lemma splitPlot {d k : ℕ} {s : Set (E k)} {X : Type*}
    (A : X → E d) (B : X → ℝ) (e : ℝ ≃ₜ ℝ)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm) (f : s → X) (z : s) :
    ambient (fun x => snocEquiv d (A x,e (B x))) s f z ↔
      ambient A s f z ∧ ambient B s f z := by
  constructor
  · rintro ⟨U,hU,hu,G,hG,eg⟩
    have h := (snocEquiv d).symm.contDiff.comp_contDiffOn hG
    have eq : (fun y : s => (snocEquiv d).symm (G y.val)) =ᶠ[𝓝 z]
        fun y => (A (f y),e (B (f y))) := by
      filter_upwards [eg] with y hy
      exact (congrArg (snocEquiv d).symm hy).trans ((snocEquiv d).symm_apply_apply _)
    refine ⟨⟨U,hU,hu,_,h.fst,eq.fun_comp Prod.fst⟩,
      U,hU,hu,_,hi.comp_contDiffOn h.snd,?_⟩
    filter_upwards [eq] with y hy
    exact (congrArg (fun p => e.symm p.2) hy).trans (e.symm_apply_apply _)
  · rintro ⟨⟨U,hU,hu,G,hG,eg⟩,V,hV,hv,F,hF,ef⟩
    refine ⟨U ∩ V,hU.inter hV,⟨hu,hv⟩,fun y => snocEquiv d (G y,e (F y)),
      (snocEquiv d).contDiff.comp_contDiffOn ((hG.mono inter_subset_left).prodMk
        (he.comp_contDiffOn (hF.mono inter_subset_right))),?_⟩
    filter_upwards [eg,ef] with y gy fy
    exact congrArg (snocEquiv d) (Prod.ext gy (congrArg e fy))

theorem chart : chartType.{u,v} := by
  intro d L Y _ Z _ P H hcont hcongr j i hj hi height matches' p hp hq
  let : Nonempty Z := ⟨p.1⟩
  let : Nonempty (Z × Time) := ⟨p⟩
  let J := localize hj isOpen_interior interior_subset
  let I := localize hi isOpen_interior interior_subset
  obtain ⟨a,ha,hx⟩ := L.smooth.smoothStructure.property.1.1 (j p.1)
  have hax : j p.1 ∈ (ambientChart a).source := by
    refine ⟨hx,?_⟩
    by_contra hn
    exact L.closed.2.subset (show j p.1 ∈ boundary L.smooth from
      ⟨a,ha,hx,(mem_modelFace_iff_not_mem_interior (a (j p.1))).mpr hn⟩)
  obtain ⟨e,b,he,hinv,ht,hval,hface⟩ := halfCoord (d := d) p.2
  let spatial := J.trans (ambientChart a)
  let prod := spatial.prod (OpenPartialHomeomorph.refl Time)
  let c := I.symm.trans (prod.trans b)
  have hmem : i p ∈ c.source := by
    refine ⟨hq,?_⟩
    change I.symm (I p) ∈ (prod.trans b).source
    rw [I.left_inv (show p ∈ I.source from hq)]
    exact ⟨⟨⟨hp,hax⟩,mem_univ _⟩,ht _⟩
  refine ⟨c,hmem,?_,?_⟩
  · change DGlue.Tests P c
    intro k s f z hz
    let g := I.symm ∘ f
    let A : Y → E d := fun y => (a (j (I.symm y).1)).val
    let B : Y → ℝ := fun y => (I.symm y).2.val
    have hc : (fun y => (c y).val) = fun y => snocEquiv d (A y,e (B y)) :=
      funext fun y => hval (prod (I.symm y))
    rw [hc,splitPlot A B e he hinv]
    have key (hf : ContinuousAt f z) :
        P s f z ↔ ambient A s f z ∧ ambient B s f z := by
      have hs : f z ∈ I.target := hz.1
      have eq : i ∘ g =ᶠ[𝓝 z] f :=
        (hf.eventually (I.open_target.eventually_mem hs)).mono fun _ hy => I.right_inv hy
      have hg : ContinuousAt g z := (I.symm.continuousAt hs).comp hf
      have hsp : ContinuousAt (j ∘ Prod.fst ∘ g) z :=
        hj.continuous.continuousAt.comp (continuous_fst.continuousAt.comp hg)
      have hsrc : j (g z).1 ∈ a.source := hz.2.1.1.2.1
      have test := DGlue.testChart L.smooth ha s (j ∘ Prod.fst ∘ g) z hsrc
      refine (hcongr eq).symm.trans ((matches' (g z) k s g z rfl).symm.trans ?_)
      exact and_congr (test.trans (and_iff_right hsp)) Iff.rfl
    exact ⟨fun h => ⟨hcont h,(key (hcont h)).mp h⟩,fun h => (key h.1).mpr h.2⟩
  · intro y hy
    have hh : H y = (I.symm y).2.val :=
      (congrArg H (I.right_inv hy.1)).symm.trans (height _)
    rw [hh]
    exact hface (prod (I.symm y)) hy.2.2

end JointTopology.QuadraticProduct
