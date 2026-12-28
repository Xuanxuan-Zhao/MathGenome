import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_2
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.SliceStructures
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace JointTopology.Whitney.Cone
open SmoothManifolds SmoothManifolds.ProductData
  SmoothManifolds.SliceStructures SmoothManifolds.FiniteRegularity
open Set Filter Topology ContDiff
noncomputable section
universe u v
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n d m : ℕ} {M : Type u} [TopologicalSpace M]

private abbrev Chart (n : ℕ) (X : Type*) [TopologicalSpace X] :=
  ModelChart n .euclidean X

private abbrev Ext {X : Type*} [TopologicalSpace X] (f : X → Euclidean n)
    (g : X → Euclidean d) (x : X) := LocalCoordinateExtension ⊤ f g x

private theorem build {s : Set M} (T : Manifold n .euclidean M)
    (A : Set (Chart d s)) (ha : IsContDiffAtlas ⊤ A)
    (h : ∀ x : s, ∃ e ∈ A, x ∈ e.source ∧ ∃ c ∈ T.smoothStructure.val,
      x.val ∈ c.source ∧ ChartContDiffAt ⊤ e c Subtype.val x ∧
      Ext (fun y : s => (c y.val).val) (fun y => (e y).val) x) :
    ∃ S : Manifold d .euclidean s, IsSmoothEmbedding S T Subtype.val := by
  let := T.topologicalManifold.hausdorff
  let := T.topologicalManifold.secondCountable
  let S : Manifold d .euclidean s :=
    ⟨⟨inferInstance, inferInstance, A, ha.1⟩, ⟨_, maximalExtension_isMaximal ha⟩⟩
  have hf : IsSmooth S T Subtype.val := by
    intro p
    obtain ⟨e,he,hp,c,hc,hq,hh,_⟩ := h p
    exact (manifoldContDiffAt_iff_oneChart ⊤ _ _ S.smoothStructure.property.1
      T.smoothStructure.property.1 Subtype.val p).mpr
      ⟨continuousAt_subtype_val,e,subset_maximalExtension ha he,c,hc,hp,hq,hh⟩
  refine ⟨S,hf,Subtype.val_injective,?_,Topology.IsEmbedding.subtypeVal.toHomeomorph,
    fun _ => rfl⟩
  intro p
  obtain ⟨e,he,hp,c,hc,hq,_,hh⟩ := h p
  exact immersion_of_coordinate_retraction S T Subtype.val hf p e c
    (subset_maximalExtension ha he) hc hp hq hh

private theorem retract {s : Set M} {j : ModelKind} {T : Manifold n .euclidean M}
    {S : Manifold d j s} (h : IsSmoothEmbedding S T Subtype.val)
    (x : s) {c : Chart n M} (hc : c ∈ T.smoothStructure.val) (hx : x.val ∈ c.source)
    {e : ModelChart d j s} (he : e ∈ S.smoothStructure.val) (hy : x ∈ e.source) :
    Ext (fun y : s => (c y.val).val) (fun y => (e y).val) x := by
  obtain ⟨hle,b,hb,hxb,a,ha,hxa,V,hV,hxV,_,heq⟩ :=
    immersion_coordinates S T Subtype.val h.1 x (h.2.2.1 x)
      (interior_of_boundary_empty T (intrinsicBoundary_euclidean T) x.val)
  have hca : Ext (fun y : s => (c y.val).val) (fun y => (a y.val).val) x :=
    LocalCoordinateExtension.precomp (ha c hc x.val hxa hx).2 continuousAt_subtype_val rfl
  have hab : Ext (fun y : s => (a y.val).val) (fun y => (b y).val) x := by
    refine ⟨univ,isOpen_univ,mem_univ _,SliceData.sliceProjection hle,
      (contDiff_sliceProjection hle).contDiffOn,?_⟩
    filter_upwards [hV.mem_nhds hxV] with y hy'
    rw [(heq y hy').2, sliceProjection_embedding]
  exact LocalCoordinateExtension.comp
    (chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 b hb e he) hxb hy)
    (LocalCoordinateExtension.comp hab hca)

private abbrev Lp (n : ℕ) := (EuclideanSpace.equiv (Fin n) ℝ).symm

theorem tangentOfCurve {T : Manifold n .euclidean M} (B : Stratum T)
    {c : Chart n M} (hc : c ∈ T.smoothStructure.val)
    (p : ℝ → B.carrier) (hp : ContinuousAt p 0) (hx : (p 0).val ∈ c.source)
    {v : E n} (hv : HasDerivAt (fun t => coords c (p t).val) v 0) :
    v ∈ tangentPlane c B (p 0) := by
  let e := Classical.choose (B.smooth.smoothStructure.property.1.1 (p 0))
  have he : e ∈ B.smooth.smoothStructure.val ∧ p 0 ∈ e.source :=
    Classical.choose_spec (B.smooth.smoothStructure.property.1.1 (p 0))
  obtain ⟨U,hU,hxU,G,hG,hg⟩ := retract B.embedded (p 0) hc hx he.1 he.2
  have hv' : HasDerivAt (fun t => (c (p t).val).val) ((Lp n).symm v) 0 :=
    (Lp n).symm.hasFDerivAt.comp_hasDerivAt 0 hv
  have hg' := ((hG.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
  have hd : HasDerivAt (fun t => (e (p t)).val)
      (fderiv ℝ G (c (p 0).val).val ((Lp n).symm v)) 0 :=
    (hg'.comp_hasDerivAt 0 hv').congr_of_eventuallyEq (hg.comp_tendsto hp).symm
  obtain ⟨F,hF,hf⟩ := chartDerivative_exists ⊤ le_top e c Subtype.val (p 0)
    ((B.embedded.1 _).2 e he.1 c hc he.2 hx)
  have hq := (hF.comp_hasDerivAt 0 hd).congr_of_eventuallyEq (hf.comp_tendsto hp).symm
  exact ⟨_,⟨_,hq.unique hv'⟩,(Lp n).apply_symm_apply v⟩


variable {L : Set (E n)}
private def dir (x : E n) := ‖x‖⁻¹ • x

private theorem normRay (hu : ∀ x ∈ L, ‖x‖ = 1)
    {r : ℝ} (hr : 0 < r) {x : E n} (hx : x ∈ L) : ‖r • x‖ = r := by
  rw [norm_smul, hu x hx, mul_one, Real.norm_of_nonneg hr.le]

private theorem polar (hu : ∀ x ∈ L, ‖x‖ = 1) {x : E n} :
    x ∈ rays L ↔ x ≠ 0 ∧ dir x ∈ L := by
  constructor
  · rintro ⟨r,hr,u,hu',rfl⟩
    refine ⟨norm_pos_iff.mp (by rwa [normRay hu hr hu']),?_⟩
    rwa [dir,normRay hu hr hu',inv_smul_smul₀ hr.ne']
  · rintro ⟨hx,hd⟩
    exact ⟨_,norm_pos_iff.mpr hx,_,hd,(smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x).symm⟩

theorem coneClosed (hl : IsClosed L) (hu : ∀ x ∈ L, ‖x‖ = 1) :
    IsClosed (closedCone L) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have h : x ≠ 0 := fun e => hx (Or.inl e)
  have hd : dir x ∈ Lᶜ := fun e => hx (Or.inr ((polar hu).mpr ⟨h,e⟩))
  have hc : ContinuousAt dir x :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr h)).smul continuousAt_id
  filter_upwards [hc.preimage_mem_nhds (hl.isOpen_compl.mem_nhds hd),
    isOpen_ne.mem_nhds h] with y hy hy'
  exact fun he => he.elim hy' (fun hr => hy ((polar hu).mp hr).2)

private def polarHomeo (hu : ∀ x ∈ L, ‖x‖ = 1) : (ℝ × L) ≃ₜ rays L where
  toFun z := ⟨Real.exp z.1 • z.2.val, _,Real.exp_pos _,_,z.2.property,rfl⟩
  invFun x := (Real.log ‖x.val‖,⟨dir x.val,((polar hu).mp x.property).2⟩)
  left_inv z := by
    apply Prod.ext
    · exact (congrArg Real.log (normRay hu (Real.exp_pos _) z.2.property)).trans
        (Real.log_exp _)
    · apply Subtype.ext
      change dir (Real.exp z.1 • z.2.val) = z.2.val
      rw [dir,normRay hu (Real.exp_pos _) z.2.property,inv_smul_smul₀ (Real.exp_pos _).ne']
  right_inv x := by
    apply Subtype.ext
    have h := norm_pos_iff.mpr ((polar hu).mp x.property).1
    change Real.exp (Real.log ‖x.val‖) • dir x.val = x.val
    rw [Real.exp_log h,dir,smul_inv_smul₀ h.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have h : ∀ x : rays L, ‖x.val‖ ≠ 0 :=
      fun x => norm_ne_zero_iff.mpr ((polar hu).mp x.property).1
    exact (continuous_subtype_val.norm.log h).prodMk
      (((continuous_subtype_val.norm.inv₀ h).smul continuous_subtype_val).subtype_mk _)

private abbrev PC (m n : ℕ) :=
  ProductCoordinates m .euclidean n .euclidean .euclidean

private theorem pairExt {X : Type*} [TopologicalSpace X] {x : X}
    {f : X → Euclidean n} {g : X → Euclidean m} {k : X → Euclidean d}
    (C : PC m d) (h : Ext f g x) (h' : Ext f k x) :
    Ext f (fun y => C.linearEquiv (g y,k y)) x := by
  obtain ⟨U,hU,hx,F,hF,he⟩ := h
  obtain ⟨V,hV,hy,G,hG,hg⟩ := h'
  refine ⟨U ∩ V,hU.inter hV,⟨hx,hy⟩,fun z => C.linearEquiv (F z,G z),
    C.linearEquiv.contDiff.comp_contDiffOn
      ((hF.mono inter_subset_left).prodMk (hG.mono inter_subset_right)),?_⟩
  filter_upwards [he,hg] with y hy hz
  rw [hy,hz]

private theorem splitExt {X : Type*} [TopologicalSpace X] (x : X)
    (C : PC m d) (g : X → Euclidean m) (k : X → Euclidean d) :
    Ext (fun y => C.linearEquiv (g y,k y)) g x ∧
    Ext (fun y => C.linearEquiv (g y,k y)) k x := by
  constructor
  · refine ⟨univ,isOpen_univ,mem_univ _,fun z => (C.linearEquiv.symm z).1,
      C.linearEquiv.symm.contDiff.fst.contDiffOn,Eventually.of_forall fun y => ?_⟩
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  · refine ⟨univ,isOpen_univ,mem_univ _,fun z => (C.linearEquiv.symm z).2,
      C.linearEquiv.symm.contDiff.snd.contDiffOn,Eventually.of_forall fun y => ?_⟩
    simp only [ContinuousLinearEquiv.symm_apply_apply]

private theorem globalAtlas {X : Type*} [TopologicalSpace X]
    (h : X ≃ₜ ModelSpace d .euclidean) :
    IsContDiffAtlas ⊤ ({h.toOpenPartialHomeomorph} : Set (Chart d X)) := by
  refine ⟨fun x => ⟨_,mem_singleton _,mem_univ x⟩,?_⟩
  rintro _ (rfl : _ = h.toOpenPartialHomeomorph) _ (rfl : _ = h.toOpenPartialHomeomorph)
  apply contDiffCompatible_of_germs <;> intro p _ _ <;>
    exact LocalCoordinateExtension.self _ (fun x => (h x).val) p

private theorem vertex (T : Manifold n .euclidean (E n)) :
    ∃ S : Manifold 0 .euclidean ({0} : Set (E n)), IsSmoothEmbedding S T Subtype.val := by
  let h := (Homeomorph.homeomorphOfUnique ({0} : Set (E n)) (Euclidean 0)).trans
    (Homeomorph.Set.univ _).symm
  apply build T _ (globalAtlas h)
  intro x
  obtain ⟨c,hc,hx⟩ := T.smoothStructure.property.1.1 x.val
  refine ⟨_,mem_singleton _,mem_univ _,c,hc,hx,?_,?_⟩
  · exact ⟨univ,isOpen_univ,mem_univ _,fun _ => (c x.val).val,contDiffOn_const,
      Eventually.of_forall fun y => by rw [Subsingleton.elim y x]⟩
  · exact ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,
      Eventually.of_forall fun _ => Subsingleton.elim _ _⟩

private theorem euclideanEmbedded {s : Set M} {T : Manifold n .euclidean M}
    {j : ModelKind} {S : Manifold d j s}
    (hs : IsBoundaryless S) (h : IsSmoothEmbedding S T Subtype.val) :
    ∃ R : Manifold d .euclidean s, IsSmoothEmbedding R T Subtype.val := by
  obtain ⟨R,h1,h2⟩ := exists_boundaryless_euclidean_smoothManifold S hs
  apply build T _ R.smoothStructure.property.1
  intro x
  obtain ⟨e,he,hx⟩ := R.smoothStructure.property.1.1 x
  obtain ⟨a,ha,hy⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨c,hc,hz⟩ := T.smoothStructure.property.1.1 x.val
  exact ⟨e,he,hx,c,hc,hz,
    LocalCoordinateExtension.comp ((h.1 x).2 a ha c hc hy hz) ((h2 x).2 e he a ha hx hy),
    LocalCoordinateExtension.comp ((h1 x).2 a ha e he hy hx) (retract h x hc hz ha hy)⟩


private theorem scaleExt {X : Type*} [TopologicalSpace X] {x : X}
    {f : X → Euclidean d} {g : X → Euclidean 1} {k : X → Euclidean n}
    (h : Ext f g x) (h' : Ext f k x) :
    Ext f (fun y => Real.exp (g y 0) • k y) x := by
  obtain ⟨U,hU,hx,F,hF,he⟩ := h
  obtain ⟨V,hV,hy,G,hG,hg⟩ := h'
  refine ⟨U ∩ V,hU.inter hV,⟨hx,hy⟩,fun z => Real.exp (F z 0) • G z,
    ((contDiffOn_pi.mp (hF.mono inter_subset_left) 0).exp.smul
      (hG.mono inter_subset_right)),?_⟩
  filter_upwards [he,hg] with y hy hz
  rw [hy,hz]

private theorem radialExt (hu : ∀ x ∈ L, ‖x‖ = 1)
    (x : rays L) (c : Chart n (E n)) (hid : ∀ y, coords c y = y) :
    Ext (fun y : rays L => (c y.val).val)
      (fun y => (fun _ : Fin 1 => Real.log ‖y.val‖)) x ∧
    Ext (fun y : rays L => (c y.val).val)
      (fun y => (c (dir y.val)).val) x := by
  let U := {z : Euclidean n | Lp n z ≠ 0}
  have ho : IsOpen U := isOpen_ne_fun (Lp n).continuous continuous_const
  have eq (y : E n) : Lp n (c y).val = y := hid y
  have eq' (y : E n) : (c y).val = (Lp n).symm y :=
    ((Lp n).symm_apply_eq.mpr (eq y).symm).symm
  have hx : (c x.val).val ∈ U := by
    change Lp n (c x.val).val ≠ 0
    rw [eq]
    exact ((polar hu).mp x.property).1
  have hn : ContDiffOn ℝ ∞ (fun z => ‖Lp n z‖) U :=
    (Lp n).contDiff.contDiffOn.norm ℝ (fun _ h => h)
  have hne : ∀ z ∈ U, ‖Lp n z‖ ≠ 0 := fun _ h => norm_ne_zero_iff.mpr h
  constructor
  · refine ⟨U,ho,hx,fun z _ => Real.log ‖Lp n z‖,
      contDiffOn_pi.mpr (fun _ => hn.log hne),Eventually.of_forall fun y => ?_⟩
    simp only [eq]
  · refine ⟨U,ho,hx,fun z => (Lp n).symm (‖Lp n z‖⁻¹ • Lp n z),
      (Lp n).symm.contDiff.comp_contDiffOn ((hn.inv hne).smul (Lp n).contDiff.contDiffOn),
      Eventually.of_forall fun y => ?_⟩
    simp only [eq,dir]
    exact (eq' _).symm

private theorem rayEmbedding {T : Manifold n .euclidean (E n)}
    (c : Chart n (E n)) (hc : c ∈ T.smoothStructure.val)
    (hs : c.source = univ) (hid : ∀ y, coords c y = y)
    (hu : ∀ x ∈ L, ‖x‖ = 1) {S : Manifold d .euclidean L}
    (h : IsSmoothEmbedding S T Subtype.val) :
    ∃ B : Manifold (1+d) .euclidean (rays L), IsSmoothEmbedding B T Subtype.val := by
  obtain ⟨C⟩ := exists_euclidean_productCoordinates 1 d
  let a : ℝ ≃ₜ ModelSpace 1 .euclidean :=
    (Homeomorph.funUnique (Fin 1) ℝ).symm.trans (Homeomorph.Set.univ _).symm
  let H := polarHomeo hu
  have ha := productAtlas_isContDiffAtlas C ⊤ _ _ (globalAtlas a) S.smoothStructure.property.1
  apply build T _ (transportAtlas_isContDiffAtlas ⊤ _ H ha)
  intro x
  let u : rays L → L := fun y => (H.symm y).2
  have cu : ContinuousAt u x := H.symm.continuous.snd.continuousAt
  obtain ⟨e,he,hx⟩ := S.smoothStructure.property.1.1 (u x)
  have hall (z : E n) : z ∈ c.source := hs.symm ▸ mem_univ z
  let b := productChart C a.toOpenPartialHomeomorph e
  refine ⟨H.symm.toOpenPartialHomeomorph.trans b,
    ⟨b,⟨_,mem_singleton _,e,he,rfl⟩,rfl⟩,?_,c,hc,hall _,?_,?_⟩
  · apply (mem_transportedChart_source H b x).mpr
    rw [show b = _ from rfl,productChart_source]
    exact ⟨mem_univ _,hx⟩
  · have hf := LocalCoordinateExtension.precomp
      ((h.1 (u x)).2 e he c hc hx (hall _)) cu rfl
    have sp := splitExt x C (fun y : rays L => fun _ => Real.log ‖y.val‖)
      (fun y => (e (u y)).val)
    apply LocalCoordinateExtension.congr
      (scaleExt sp.1 (LocalCoordinateExtension.comp hf sp.2))
    refine Eventually.of_forall fun y => ?_
    have hy := norm_pos_iff.mpr ((polar hu).mp y.property).1
    apply (Lp n).injective
    change Lp n (Real.exp (Real.log ‖y.val‖) • (c (dir y.val)).val) = Lp n (c y.val).val
    have eq (z : E n) : Lp n (c z).val = z := hid z
    rw [map_smul,eq,eq,Real.exp_log hy,dir,smul_inv_smul₀ hy.ne']
  · have hr := LocalCoordinateExtension.precomp (retract h (u x) hc (hall _) he hx) cu rfl
    have hd := radialExt hu x c hid
    exact pairExt C hd.1 (LocalCoordinateExtension.comp hr hd.2)

private def prodHomeo (s : Set (E n)) : (M × s) ≃ₜ (univ ×ˢ s : Set (M × E n)) where
  toFun z := ⟨(z.1,z.2.val),mem_univ _,z.2.property⟩
  invFun z := (z.val.1,⟨z.val.2,z.property.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem productEmbedding {s : Set (E n)} {T : Manifold n .euclidean (E n)}
    {S : Manifold d .euclidean s} (h : IsSmoothEmbedding S T Subtype.val)
    (F : Manifold m .euclidean M) (C : PC m n) (P : Manifold (m+n) .euclidean (M × E n))
    (hp : ∀ a ∈ F.smoothStructure.val, ∀ b ∈ T.smoothStructure.val,
      productChart C a b ∈ P.smoothStructure.val) :
    ∃ R : Manifold (m+d) .euclidean (univ ×ˢ s : Set (M × E n)),
      IsSmoothEmbedding R P Subtype.val := by
  obtain ⟨D⟩ := exists_euclidean_productCoordinates m d
  let H := prodHomeo (M := M) s
  have ha := productAtlas_isContDiffAtlas D ⊤ _ _ F.smoothStructure.property.1
    S.smoothStructure.property.1
  apply build P _ (transportAtlas_isContDiffAtlas ⊤ _ H ha)
  intro x
  let u := fun y => (H.symm y).2
  have cu : ContinuousAt u x := H.symm.continuous.snd.continuousAt
  obtain ⟨a,ha',hx⟩ := F.smoothStructure.property.1.1 x.val.1
  obtain ⟨e,he,hy⟩ := S.smoothStructure.property.1.1 (u x)
  obtain ⟨b,hb,hz⟩ := T.smoothStructure.property.1.1 x.val.2
  let g := productChart D a e
  have sp := splitExt x D (fun y => (a y.val.1).val) (fun y => (e (u y)).val)
  have sq := splitExt x C (fun y => (a y.val.1).val) (fun y => (b y.val.2).val)
  refine ⟨H.symm.toOpenPartialHomeomorph.trans g,⟨g,⟨a,ha',e,he,rfl⟩,rfl⟩,?_,
    _,hp a ha' b hb,?_,?_,?_⟩
  · apply (mem_transportedChart_source H g x).mpr
    rw [show g = _ from rfl,productChart_source]
    exact ⟨hx,hy⟩
  · rw [productChart_source]
    exact ⟨hx,hz⟩
  · have hh := LocalCoordinateExtension.precomp ((h.1 (u x)).2 e he b hb hy hz) cu rfl
    exact pairExt C sp.1 (LocalCoordinateExtension.comp hh sp.2)
  · have hh := LocalCoordinateExtension.precomp (retract h (u x) hb hz he hy) cu rfl
    exact pairExt D sq.1 (LocalCoordinateExtension.comp hh sq.2)

private theorem zeroClosure (h : (rays L).Nonempty) : (0 : E n) ∈ closure (rays L) := by
  obtain ⟨_,r,hr,u,hu,_⟩ := h
  have ht : Tendsto (fun t : ℝ => t • u) (𝓝[>] 0) (𝓝 (0 : E n)) := by
    simpa using! (continuous_id.smul (continuous_const (y := u))).continuousWithinAt
      (x := (0 : ℝ)) (s := Ioi 0) |>.tendsto
  exact mem_closure_of_tendsto ht (eventually_mem_nhdsWithin.mono fun t h =>
    ⟨t,h,u,hu,rfl⟩)

private theorem tests {T : Manifold n .euclidean M} (A B : Stratum T)
    (a : A.carrier) (c : Chart n M) (hc : c ∈ T.smoothStructure.val)
    (hx : a.val ∈ c.source)
    (h : ∀ (p : A.carrier) (b : B.carrier), p.val ∈ c.source → b.val ∈ c.source →
      coords c b.val - coords c p.val ∈ tangentPlane c B b) :
    ∀ e ∈ T.smoothStructure.val, a.val ∈ e.source →
      ConditionA e A B a ∧ ConditionB e A B a := by
  have h0 := intrinsicBoundary_euclidean T
  have ht : ConditionB c A B a := by
    intro b τ hb p hp ℓ hl v hv
    apply memOfLimit hb.2 (projectLimit hl hv)
    filter_upwards [hp.eventually (c.open_source.eventually_mem hx),
      hb.1.eventually (c.open_source.eventually_mem hx)] with i hi hj
    have le : secant c (p i).val (b i).val ≤ tangentPlane c B (b i) :=
      Submodule.span_le.mpr (singleton_subset_iff.mpr (h _ _ hi hj))
    exact le ((secant c (p i).val (b i).val).starProjection_apply_mem _)
  intro e he hy
  have h' := (coordinateIndependence h0 A B a c e hc he hx hy).2.mp ht
  exact ⟨secantTest h0 A B a e he hy h',h'⟩

private theorem assemble {T : Manifold n .euclidean M}
    {A B X : Set M} (hx : IsClosed X) (ha : IsClosed A)
    (he : X = A ∪ B) (hd : Disjoint A B) (hf : B.Nonempty → A ⊆ closure B)
    {S : Manifold m .euclidean A} {R : Manifold d .euclidean B}
    (hs : IsSmoothEmbedding S T Subtype.val) (hr : IsSmoothEmbedding R T Subtype.val)
    (hlt : m < d)
    (ht : ∀ U V : Stratum T, U.carrier = A → V.carrier = B →
      ∀ a : U.carrier, ∀ c ∈ T.smoothStructure.val, a.val ∈ c.source →
        ConditionA c U V a ∧ ConditionB c U V a) :
    Pieces T X A B m d := by
  have hb : IsLocallyClosed B := by
    have eq : B = X ∩ Aᶜ := by
      rw [he]
      ext x
      exact ⟨fun h => ⟨Or.inr h,fun h' => disjoint_left.mp hd h' h⟩,
        fun h => h.1.resolve_left h.2⟩
    rw [eq]
    exact hx.isLocallyClosed.inter ha.isOpen_compl.isLocallyClosed
  let I := PLift A.Nonempty ⊕ PLift B.Nonempty
  let p : I → Stratum T := Sum.elim
    (fun a => ⟨A,a.down,ha.isLocallyClosed,m,_,S,intrinsicBoundary_euclidean S,hs⟩)
    (fun b => ⟨B,b.down,hb,d,_,R,intrinsicBoundary_euclidean R,hr⟩)
  have inc (i j : I) (h : Incident X (p i) (p j)) :
      (p i).carrier = A ∧ (p j).carrier = B ∧ (p i).dim < (p j).dim := by
    rcases i with a|b <;> rcases j with a'|b'
    · exact (h.1 rfl).elim
    · exact ⟨rfl,rfl,hlt⟩
    · obtain ⟨x,hb',_,ha'⟩ := h.2
      exact (disjoint_left.mp hd (ha.closure_subset ha') hb').elim
    · exact (h.1 rfl).elim
  have cov : (⋃ i, (p i).carrier) = X := by
    rw [he]
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨a|b,h⟩
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h|h)
      · exact ⟨.inl ⟨⟨x,h⟩⟩,h⟩
      · exact ⟨.inr ⟨⟨x,h⟩⟩,h⟩
  have dis : Pairwise fun i j => Disjoint (p i).carrier (p j).carrier := by
    rintro (a|b) (a'|b') h
    · exact (h (congrArg Sum.inl (Subsingleton.elim _ _))).elim
    · exact hd
    · exact hd.symm
    · exact (h (congrArg Sum.inr (Subsingleton.elim _ _))).elim
  have fr (i j : I) (h : Incident X (p i) (p j)) :
      (p i).carrier ⊆ relativeClosure X (p j).carrier \ (p j).carrier ∧
      (p i).dim < (p j).dim := by
    obtain ⟨hi,hj,hlt'⟩ := inc i j h
    refine ⟨?_,hlt'⟩
    have hn : B.Nonempty := hj ▸ (p j).nonempty
    rw [hi,hj,he]
    exact fun x h => ⟨⟨Or.inl h,hf hn h⟩,disjoint_left.mp hd h⟩
  let D : Stratification T X I := ⟨intrinsicBoundary_euclidean T,hx.isLocallyClosed,
    p,cov,dis,locallyFinite_of_finite _,fr⟩
  refine ⟨I,D,?_,?_,fun h => ⟨.inl ⟨h⟩,rfl⟩,fun h => ⟨.inr ⟨h⟩,rfl⟩⟩
  · intro i j h
    exact ht _ _ (inc i j h).1 (inc i j h).2.1
  · rintro (a|b)
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩

private theorem radialCurve {x : E n} (h : x ∈ rays L) :
    ∀ t : ℝ, Real.exp t • x ∈ rays L := by
  obtain ⟨r,hr,u,hu,rfl⟩ := h
  exact fun t => ⟨_,mul_pos (Real.exp_pos t) hr,_,hu,smul_smul _ _ _⟩

private theorem radialDeriv (x : E n) :
    HasDerivAt (fun t => Real.exp t • x) x 0 := by
  simpa using (Real.hasDerivAt_exp 0).smul_const x

private theorem tangentPath {T : Manifold n .euclidean M} (B : Stratum T)
    {c : Chart n M} (hc : c ∈ T.smoothStructure.val)
    (b : B.carrier) (hb : b.val ∈ c.source) (p : ℝ → M) (hp : ContinuousAt p 0)
    (hz : p 0 = b.val) (hm : ∀ t, p t ∈ B.carrier)
    {v : E n} (hv : HasDerivAt (fun t => coords c (p t)) v 0) :
    v ∈ tangentPlane c B b := by
  let q : ℝ → B.carrier := fun t => ⟨p t,hm t⟩
  have hq : q 0 = b := Subtype.ext hz
  have hcq : ContinuousAt q 0 := tendsto_subtype_rng.mpr hp
  have hh := tangentOfCurve B hc q hcq (by rw [hq]; exact hb) hv
  rwa [hq] at hh

private theorem factorCurve (a : Chart m M) (x : M) (hx : x ∈ a.source)
    (v : Euclidean m) :
    ∃ q : ℝ → M, q 0 = x ∧ ContinuousAt q 0 ∧
      HasDerivAt (fun t => (a (q t)).val) v 0 := by
  let l : ℝ → Euclidean m := fun t => (a x).val + t • v
  have hd : HasDerivAt l v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (a x).val)
  let z : ℝ → ModelSpace m .euclidean := fun t => ⟨l t,mem_univ _⟩
  have hz : z 0 = a x := Subtype.ext (by change l 0 = _; simp [l])
  have hc : ContinuousAt z 0 := tendsto_subtype_rng.mpr hd.continuousAt
  have ht : z 0 ∈ a.target := hz.symm ▸ a.map_source hx
  refine ⟨a.symm ∘ z,by simp only [Function.comp_apply,hz,a.left_inv hx],
    (a.symm.continuousAt ht).comp hc,hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [hc.eventually (a.open_target.eventually_mem ht)] with t h
  exact congrArg Subtype.val (a.right_inv h)

private theorem productSecant {P : Manifold (m+n) .euclidean (M × E n)}
    (A B : Stratum P) (ha : A.carrier = univ ×ˢ ({0} : Set (E n)))
    (hb : B.carrier = univ ×ˢ rays L)
    (a : Chart m M) (c : Chart n (E n)) (hid : ∀ y, coords c y = y)
    (C : PC m n) (hc : productChart C a c ∈ P.smoothStructure.val)
    (p : A.carrier) (b : B.carrier) (hx : b.val ∈ (productChart C a c).source) :
    coords (productChart C a c) b.val - coords (productChart C a c) p.val ∈
      tangentPlane (productChart C a c) B b := by
  have hp : p.val.2 = 0 := (show p.val ∈ univ ×ˢ ({0} : Set (E n)) by
    rw [← ha]; exact p.property).2
  have hr : b.val.2 ∈ rays L := (show b.val ∈ univ ×ˢ rays L by
    rw [← hb]; exact b.property).2
  let v := (a b.val.1).val - (a p.val.1).val
  obtain ⟨q,hq,hcont,hder⟩ := factorCurve a b.val.1
    ((productChart_source C a c ▸ hx : b.val ∈ a.source ×ˢ c.source).1) v
  apply tangentPath B hc b hx (fun t => (q t,Real.exp t • b.val.2))
    (hcont.prodMk_nhds (radialDeriv _).continuousAt) (by simp [hq])
    (fun t => subset_of_eq hb.symm ⟨mem_univ _,radialCurve hr t⟩)
  have eq (y : E n) : (c y).val = (Lp n).symm y :=
    ((Lp n).symm_apply_eq.mpr (hid y).symm).symm
  have hd := (Lp n).symm.hasFDerivAt.comp_hasDerivAt 0 (radialDeriv b.val.2)
  have h := (Lp (m+n)).hasFDerivAt.comp_hasDerivAt 0
    (C.linearEquiv.hasFDerivAt.comp_hasDerivAt 0 (hder.prodMk hd))
  change HasDerivAt (fun t => Lp (m+n) (C.linearEquiv
    ((a (q t)).val,(c (Real.exp t • b.val.2)).val)))
    (Lp (m+n) (C.linearEquiv ((a b.val.1).val,(c b.val.2).val)) -
     Lp (m+n) (C.linearEquiv ((a p.val.1).val,(c p.val.2).val))) 0
  simp only [eq,hp,map_zero,← map_sub,Prod.mk_sub_mk,sub_zero]
  exact h

theorem cone : coneType.{u} := by
  intro n d T c hc hs hid L hl hu j S hS h
  obtain ⟨S',h'⟩ := euclideanEmbedded hS h
  obtain ⟨R,hR⟩ := rayEmbedding c hc hs hid hu h'
  obtain ⟨V,hV⟩ := vertex T
  have hcl := coneClosed hl hu
  have hall (z : E n) : z ∈ c.source := hs.symm ▸ mem_univ z
  have he : closedCone L = {0} ∪ rays L := by ext; simp [closedCone]
  have hd : Disjoint ({0} : Set (E n)) (rays L) :=
    disjoint_left.mpr fun _ hx hy => ((polar hu).mp hy).1 hx
  refine ⟨hcl,assemble hcl isClosed_singleton he hd
    (fun hn => singleton_subset_iff.mpr (zeroClosure hn)) hV hR (by omega) ?_,?_⟩
  · intro A B ha hb a
    apply tests A B a c hc (hall _)
    intro p b _ _
    have hp : p.val = 0 := subset_of_eq ha p.property
    have hr : b.val ∈ rays L := subset_of_eq hb b.property
    rw [hid,hid,hp,sub_zero]
    apply tangentPath B hc b (hall _) (fun t => Real.exp t • b.val)
      (radialDeriv _).continuousAt (by simp)
      (fun t => subset_of_eq hb.symm (radialCurve hr t))
    simpa only [hid] using radialDeriv b.val
  intro m k M _ F hF
  obtain ⟨G,hg,hg'⟩ := exists_boundaryless_euclidean_smoothManifold F hF
  obtain ⟨C⟩ := exists_euclidean_productCoordinates m n
  obtain ⟨P,_,hP⟩ := exists_product_smoothManifold G T C
  have hp : ∀ a ∈ G.smoothStructure.val, ∀ b ∈ T.smoothStructure.val,
      productChart C a b ∈ P.smoothStructure.val := by
    intro a ha b hb
    rw [hP]
    exact subset_maximalExtension (productAtlas_isContDiffAtlas C ⊤ _ _
      G.smoothStructure.property.1 T.smoothStructure.property.1) ⟨a,ha,b,hb,rfl⟩
  obtain ⟨V',hv⟩ := productEmbedding hV G C P hp
  obtain ⟨R',hr⟩ := productEmbedding hR G C P hp
  refine ⟨G,hg,hg',C,P,hP,assemble (isClosed_univ.prod hcl)
    (isClosed_univ.prod isClosed_singleton) ?_ ?_ ?_ hv hr (by omega) ?_⟩
  · rw [he,prod_union]
  · exact disjoint_left.mpr fun _ ha hb => disjoint_left.mp hd ha.2 hb.2
  · rintro ⟨z,_,hz⟩ x hx
    rw [closure_prod_eq,closure_univ]
    exact ⟨mem_univ _,singleton_subset_iff.mpr (zeroClosure ⟨z.2,hz⟩) hx.2⟩
  · intro A B ha hb a
    obtain ⟨e,he',hx⟩ := G.smoothStructure.property.1.1 a.val.1
    apply tests A B a (productChart C e c) (hp _ he' _ hc)
    · rw [productChart_source]
      exact ⟨hx,hall _⟩
    · exact fun p b _ hy => productSecant A B ha hb e c hid C (hp _ he' _ hc) p b hy

/-- Differentiate the radius and direction of an arbitrary upper curve.
Conversely, vary the radius and the link point separately. -/
theorem rayTangent : rayTangentType := by
  intro n T c hc hs hid U B hu hb u b r hr he
  have hall (x : E n) : x ∈ c.source := hs.symm ▸ mem_univ x
  have unscale (w : E n) (hw : r • w ∈ tangentPlane c B b) :
      w ∈ tangentPlane c B b := by
    simpa only [inv_smul_smul₀ hr.ne'] using (tangentPlane c B b).smul_mem r⁻¹ hw
  apply le_antisymm
  · intro v hv
    obtain ⟨p,hp,_,hd⟩ := tangentCurve B b hc (hall _) hv
    let f : ℝ → E n := fun t => (p t).val
    have hf : HasDerivAt f v 0 := by simpa only [hid] using hd
    have hm (t : ℝ) := (polar hu).mp (subset_of_eq hb (p t).property)
    have hn (t : ℝ) : ‖f t‖ ≠ 0 := norm_ne_zero_iff.mpr (hm t).1
    have hd₁ := hf.differentiableAt.norm ℝ (hm 0).1
    have hd₂ : DifferentiableAt ℝ (fun t => dir (f t)) 0 :=
      (hd₁.inv (hn 0)).smul hf.differentiableAt
    have hz : dir (f 0) = u.val := by
      change dir (p 0).val = _
      rw [hp,he,dir,normRay hu hr u.property,inv_smul_smul₀ hr.ne']
    have hmem := tangentPath U hc u (hall _) _ hd₂.continuousAt hz
      (fun t => (hm t).2) (by simpa only [hid] using hd₂.hasDerivAt)
    have eq := (hd₁.hasDerivAt.smul hd₂.hasDerivAt).unique
      (hf.congr_of_eventuallyEq (Eventually.of_forall fun t => smul_inv_smul₀ (hn t) (f t)))
    rw [hz] at eq
    rw [← eq, add_comm]
    exact Submodule.add_mem_sup
      (show _ ∈ Submodule.span ℝ {u.val} from
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _)))
      ((tangentPlane c U u).smul_mem _ hmem)
  · apply sup_le
    · apply Submodule.span_le.mpr
      apply singleton_subset_iff.mpr
      apply unscale
      rw [← he]
      have hray := subset_of_eq hb b.property
      apply tangentPath B hc b (hall _) (fun t => Real.exp t • b.val)
        (radialDeriv _).continuousAt (by simp)
        (fun t => subset_of_eq hb.symm (radialCurve hray t))
      simpa only [hid] using radialDeriv b.val
    · intro w hw
      obtain ⟨p,hp,_,hd⟩ := tangentCurve U u hc (hall _) hw
      simp only [hid] at hd
      have h := hd.const_smul r
      apply unscale
      apply tangentPath B hc b (hall _) (fun t => r • (p t).val) h.continuousAt
        (by rw [hp,he]) (fun t => subset_of_eq hb.symm ⟨r,hr,_,(p t).property,rfl⟩)
      simpa only [hid] using! h

end
end JointTopology.Whitney.Cone
