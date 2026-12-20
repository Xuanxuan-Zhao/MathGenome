import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LeafPrincipalCharts
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LeafAction
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LeafRadialSection
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.InteriorInverse
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.BoundaryRegularLevels

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LeafAction
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LeafRadialSection
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false
noncomputable section

namespace Geo0702.Holonomy.LeafPrincipalCharts

open Set Bundle Filter
open SmoothManifolds (differential tangent_dimension exists_productCoordinates
  manifoldContDiff_of_le manifoldContDiffAt_congr manifoldContDiff_id differential_spec
  differential_exists differential_comp differential_product differential_pair differential_id)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
  SmoothManifolds.LieBracketData SmoothManifolds.ProductData SmoothManifolds.DifferentialData
open P202.ConnectionData
open Geo0702.FrameData Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (Mat O dim)
open Specs.Geo0702.Holonomy.Accessible Specs.Geo0702.Holonomy.Horizontal
  Specs.Geo0702.Holonomy.ImmersedGroup Specs.Geo0702.Holonomy.LeafBundle
  Specs.Geo0702.Holonomy.LeafPrincipalCharts Specs.Geo0702.Holonomy.LeafAction
  Specs.Geo0702.Holonomy.LeafRadialSection

open private smooth_pair from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal
open private smooth_comp smooth_to_open lieGroup_topological from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

universe u v

private theorem smooth_equiv_symm_of_differential
    {k l : ℕ} {A B' : Type u} [TopologicalSpace A] [TopologicalSpace B']
    (R : SmoothManifold k .euclidean A) (T : SmoothManifold l .euclidean B')
    (e : A ≃ B') (he : IsSmoothMap R T e)
    (hd : ∀ a, Function.Bijective (differential R T e he a)) :
    IsSmoothMap T R e.symm := by
  have interior_point {d : ℕ} {W : Type u} [TopologicalSpace W]
      (U : SmoothManifold d .euclidean W) (w : W) :
      w ∈ SmoothManifolds.BoundaryData.manifoldInterior U := by
    obtain ⟨c, hc, hw⟩ := U.smoothStructure.property.1.1 w
    exact ⟨c, hc, hw, by simp [modelSet]⟩
  intro b
  let a := e.symm b
  have he₁ := SmoothManifolds.manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ (⇑e) (by simp) he
  obtain ⟨V, W, J, hJ⟩ := SmoothManifolds.MapClasses.exists_differential_model R T e he₁ a
  letI := V.group
  letI := V.module
  letI := W.group
  letI := W.module
  obtain ⟨ER, hER⟩ := SmoothManifolds.FiniteRegularity.smooth_compatibility R a V
  obtain ⟨ET, hET⟩ := SmoothManifolds.FiniteRegularity.smooth_compatibility T (e a) W
  have hJ' := SmoothManifolds.FiniteRegularity.smooth_differential_compatibility R T e he a
    V W ER ET hER hET J _ hJ (SmoothManifolds.differential_spec R T e he a)
  have hbij : Function.Bijective J := by
    have hfun : ⇑J = fun x => ET.symm (differential R T e he a (ER x)) := by
      funext x
      exact ET.injective ((hJ' x).trans (ET.apply_symm_apply _).symm)
    rw [hfun]
    exact ET.symm.bijective.comp ((hd a).comp ER.bijective)
  obtain ⟨f, haf, _, _, hforward, _, hinv⟩ :=
    SmoothManifolds.InteriorInverse.interior_inverse (⊤ : ℕ∞) le_top R T
      e he a (interior_point R a) (interior_point T (e a)) V W J hJ hbij
  have hb : b ∈ f.target := by
    have h := f.map_source haf
    rwa [hforward haf, e.apply_symm_apply] at h
  apply SmoothManifolds.manifoldContDiffAt_congr (hinv b hb)
  filter_upwards [f.open_target.mem_nhds hb] with y hy
  apply e.injective
  rw [e.apply_symm_apply, ← hforward (f.map_target hy), f.right_inv hy]

/-- If a composite sends a tangent vector to zero under its differential,
this follows already from vanishing under the differential of its first map. -/
private theorem differential_comp_apply_eq_zero
    {A B Q : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Q]
    {a b c : ℕ} {R : SmoothManifold a .euclidean A} {T : SmoothManifold b .euclidean B}
    {U : SmoothManifold c .euclidean Q}
    (f : A → B) (g : B → Q) (k : A → Q) (hk : k = g ∘ f)
    (hf : IsSmoothMap R T f) (hg : IsSmoothMap T U g) (hs : IsSmoothMap R U k)
    (p : A) (w : TangentSpace R p) (hw : differential R T f hf p w = 0) :
    differential R U k hs p w = 0 := by
  subst k
  have h := (differential_exists R U (g ∘ f) hs p).unique
    (differential_spec R U (g ∘ f) hs p)
    (differential_comp R T U f g hf hg p _ _
      (differential_spec R T f hf p) (differential_spec T U g hg (f p)))
  rw [h, LinearMap.comp_apply, hw, map_zero]

/-- The base projection detects the base tangent component. The remaining
component lies in the image of the tangent map of the fibre slice. -/
private theorem product_map_differential_injective
    {U G Q : Type u} [TopologicalSpace U] [TopologicalSpace G] [TopologicalSpace Q]
    {n d k : ℕ} {S : SmoothManifold n .euclidean U} {L : SmoothManifold d .euclidean G}
    {T : SmoothManifold k .euclidean Q} (R : PrincipalProduct (c := .euclidean) S L)
    (f : U × G → Q) (hf : IsSmoothMap R.manifold T f)
    (proj : Q → U) (hproj : IsSmoothMap T S proj) (hbase : ∀ z, proj (f z) = z.1)
    (hfiber : ∀ x, ∃ h : IsSmoothMap L T (fun a => f (x, a)),
      ∀ a, Function.Injective (differential L T (fun a => f (x, a)) h a)) :
    ∀ z, Function.Injective (differential R.manifold T f hf z) := by
  rintro ⟨x, a⟩
  let df : TangentSpace R.manifold (x, a) →ₗ[ℝ] TangentSpace T (f (x, a)) :=
    differential R.manifold T f hf (x, a)
  change Function.Injective df
  have hker (w : TangentSpace R.manifold (x, a)) (hw : df w = 0) : w = 0 := by
    change differential R.manifold T f hf (x, a) w = 0 at hw
    obtain ⟨hfst, hsnd, hsplit⟩ := differential_product S L R.coordinates R.manifold R.atlas_eq
    obtain ⟨E, hE₁, hE₂⟩ := hsplit (x, a)
    have hfirst : differential R.manifold S Prod.fst hfst (x, a) w = 0 :=
      differential_comp_apply_eq_zero f proj Prod.fst (funext hbase).symm
        hf hproj hfst (x, a) w hw
    have hzero : (E w).1 = 0 := by
      have heq := (differential_exists R.manifold S Prod.fst hfst (x, a)).unique
        (differential_spec R.manifold S Prod.fst hfst (x, a)) hE₁
      rwa [heq] at hfirst
    let slice : G → U × G := fun b => (x, b)
    obtain ⟨hslice, hpair⟩ := differential_pair S L L R.coordinates R.manifold R.atlas_eq
      (fun _ => x) id (SmoothManifolds.LieBrackets.constant_smooth L x)
      (manifoldContDiff_id _ _ L.smoothStructure.property.1)
    change IsSmoothMap L R.manifold slice at hslice
    have hsplit_slice := hpair a 0 LinearMap.id
      (differential L R.manifold slice hslice a) E
      (SmoothManifolds.BoundaryRegularLevels.constant_differential L S (fun _ => x) a (fun _ => rfl))
      (differential_id L a) (differential_spec L R.manifold slice hslice a) hE₁ hE₂
    let b := (E w).2
    have hw_slice : differential L R.manifold slice hslice a b = w := by
      apply E.injective
      have hz := DFunLike.congr_fun hsplit_slice b
      change E (differential L R.manifold slice hslice a b) = (0, b) at hz
      rw [hz, ← hzero]
    obtain ⟨hfa, hfa_inj⟩ := hfiber x
    have hchain := (differential_exists L T (f ∘ slice) hfa a).unique
      (differential_spec L T (f ∘ slice) hfa a)
      (differential_comp L R.manifold T slice f hslice hf a _ _
        (differential_spec L R.manifold slice hslice a)
        (differential_spec R.manifold T f hf (slice a)))
    have hb : differential L T (fun a => f (x, a)) hfa a b = 0 :=
      (DFunLike.congr_fun hchain b).trans ((congrArg (fun t => df t) hw_slice).trans hw)
    have hbzero : b = 0 := hfa_inj a (hb.trans (map_zero _).symm)
    rw [← hw_slice, hbzero, map_zero]
  intro v w h
  have hz : df (v + -w) = 0 := calc
    df (v + -w) = df v + df (-w) := df.map_add v (-w)
    _ = df w + df (-w) := congrArg (fun y => y + df (-w)) h
    _ = df (w + -w) := (df.map_add w (-w)).symm
    _ = 0 := (congrArg (fun z => df z) (add_neg_cancel w)).trans (map_zero df)
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hker (v + -w) hz)

private theorem differential_injective_of_comp
    {A B' C' : Type u} [TopologicalSpace A] [TopologicalSpace B'] [TopologicalSpace C']
    {l₁ l₂ l₃ : ℕ} (R : SmoothManifold l₁ .euclidean A)
    (T : SmoothManifold l₂ .euclidean B') (U : SmoothManifold l₃ .euclidean C')
    (f : A → B') (g : B' → C') (k : A → C') (hk : k = g ∘ f)
    (hf : IsSmoothMap R T f) (hg : IsSmoothMap T U g) (hsm : IsSmoothMap R U k)
    (a : A) (hi : Function.Injective (differential R U k hsm a)) :
    Function.Injective (differential R T f hf a) := by
  subst k
  have h := (SmoothManifolds.differential_exists R U (g ∘ f) hsm a).unique
    (SmoothManifolds.differential_spec R U (g ∘ f) hsm a)
    (SmoothManifolds.differential_comp R T U f g hf hg a _ _
      (SmoothManifolds.differential_spec R T f hf a)
      (SmoothManifolds.differential_spec T U g hg (f a)))
  rw [h] at hi
  intro v w hvw
  exact hi (congrArg (differential T U g hg (f a)) hvw)

private def ChartSmooth
    {M Q G : Type u} [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace G] [Group G]
    {n d : ℕ} (S : SmoothManifold n .euclidean M) (L : SmoothManifold d .euclidean G)
    (T : SmoothManifold (n + d) .euclidean Q) {proj : Q → M} (hproj : Continuous proj)
    {A : RightAction G Q} (c : PrincipalChart proj A) : Prop :=
  let base := openManifold S c.baseSet c.isOpen_baseSet
  let total := openManifold T (proj ⁻¹' c.baseSet) (c.isOpen_baseSet.preimage hproj)
  ∃ prod : PrincipalProduct (c := .euclidean) base L,
    IsSmoothMap total prod.manifold c.trivialization ∧
      IsSmoothMap prod.manifold total c.trivialization.symm

/-- A smooth section over an open set gives a principal chart, with
inverse trivialization obtained by applying the right action to the section. -/
private theorem principalChart_of_section
    {M Q G : Type u} [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace G] [Group G]
    {n d : ℕ} (S : SmoothManifold n .euclidean M) (L : SmoothManifold d .euclidean G)
    (T : SmoothManifold (n + d) .euclidean Q) (proj : Q → M) (hp : IsSmoothMap T S proj)
    (A : RightAction G Q)
    (hproj_act : ∀ q a, proj (A.act q a) = proj q)
    (htorsor : ∀ q q', proj q = proj q' → ∃! a, A.act q a = q')
    (hact : ∀ R : PrincipalProduct (c := .euclidean) T L,
      IsSmoothMap R.manifold T (fun z => A.act z.1 z.2))
    (horbit : ∀ q, ∃ h : IsSmoothMap L T (A.act q),
      ∀ a, Function.Injective (differential L T (A.act q) h a))
    (U : Set M) (hU : IsOpen U) (s : U → Q)
    (hs : IsSmoothMap (openManifold S U hU) T s) (hsection : ∀ x, proj (s x) = x.val) :
    ∃ c : PrincipalChart proj A,
      ChartSmooth S L T (continuous_iff_continuousAt.mpr fun q => (hp q).1) c ∧
      ∃ hbase : c.baseSet = U, ∀ (x : c.baseSet) a,
        (c.trivialization.symm (x, a)).val = A.act (s ⟨x.val, hbase ▸ x.property⟩) a := by
  classical
  let hpcont : Continuous proj := continuous_iff_continuousAt.mpr fun q => (hp q).1
  let Y := openManifold S U hU
  let V := proj ⁻¹' U
  let hV : IsOpen V := hU.preimage hpcont
  let W := openManifold T V hV
  let f (z : U × G) : V :=
    ⟨A.act (s z.1) z.2, by rw [mem_preimage, hproj_act, hsection]; exact z.1.property⟩
  have hbase (z : U × G) : proj (f z).val = z.1.val :=
    (hproj_act _ _).trans (hsection _)
  have hinj : Function.Injective f := by
    rintro ⟨x, a⟩ ⟨y, b⟩ he
    have hxy : x = y := Subtype.ext ((hbase (x, a)).symm.trans
      ((congrArg (fun q : V => proj q.val) he).trans (hbase (y, b))))
    subst y
    obtain ⟨_, _, huniq⟩ := htorsor (s x) (A.act (s x) a) (hproj_act _ _).symm
    exact congrArg (Prod.mk x)
      ((huniq a rfl).trans (huniq b (congrArg Subtype.val he.symm)).symm)
  have hsurj : Function.Surjective f := by
    intro q
    let x : U := ⟨proj q.val, q.property⟩
    obtain ⟨a, ha, _⟩ := htorsor (s x) q.val (hsection x)
    exact ⟨(x, a), Subtype.ext ha⟩
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  let R : PrincipalProduct (c := .euclidean) Y L :=
    principalProduct Y L (exists_productCoordinates (Or.inr (Or.inl rfl))).some
  let R' : PrincipalProduct (c := .euclidean) T L :=
    principalProduct T L (exists_productCoordinates (Or.inr (Or.inl rfl))).some
  have hprod := differential_product Y L R.coordinates R.manifold R.atlas_eq
  have hforward : IsSmoothMap R.manifold W e := by
    have hpair : IsSmoothMap R.manifold R'.manifold (fun z => (s z.1, z.2)) :=
      smooth_pair R' _ _ (smooth_comp (f := Prod.fst) (g := s) hprod.1 hs) hprod.2.1
    exact smooth_to_open hV (fun z => A.act (s z.1) z.2)
      (smooth_comp hpair (hact R')) (fun z => (f z).property)
  have hinc : IsSmoothMap W T Subtype.val :=
    Specs.Geo0702.Holonomy.OrbitData.openManifold_inclusion T ⟨V, hV⟩
  let base (q : V) : U := ⟨proj q.val, q.property⟩
  have hbase_smooth : IsSmoothMap W Y base :=
    smooth_to_open hU (fun q : V => proj q.val) (smooth_comp hinc hp) (fun q => q.property)
  have hd := product_map_differential_injective R e hforward base hbase_smooth
    (fun z => Subtype.ext (hbase z)) (by
      intro x
      have hslice := smooth_pair (R := L) R (fun _ => x) id
        (SmoothManifolds.LieBrackets.constant_smooth L x) (manifoldContDiff_id _ _ L.smoothStructure.property.1)
      have h := smooth_comp (f := fun a => (x, a)) (g := ⇑e) hslice hforward
      obtain ⟨ha, hinj⟩ := horbit (s x)
      exact ⟨h, fun a => differential_injective_of_comp L W T
        (fun a => e (x, a)) Subtype.val (A.act (s x)) rfl h hinc ha a (hinj a)⟩)
  have hbij (z : U × G) : Function.Bijective (differential R.manifold W e hforward z) := by
    letI : FiniteDimensional ℝ (TangentSpace R.manifold z) :=
      (tangent_dimension R.manifold z).1
    letI : FiniteDimensional ℝ (TangentSpace W (e z)) :=
      (tangent_dimension W (e z)).1
    have heq := ((tangent_dimension R.manifold z).2).trans
      ((tangent_dimension W (e z)).2).symm
    let df : TangentSpace R.manifold z →ₗ[ℝ] TangentSpace W (e z) :=
      differential R.manifold W e hforward z
    change Function.Bijective df
    exact ⟨hd z, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (V := TangentSpace R.manifold z) (V₂ := TangentSpace W (e z)) heq).mp (hd z)⟩
  have hback := smooth_equiv_symm_of_differential R.manifold W e hforward hbij
  let H : V ≃ₜ (U × G) := ⟨e.symm,
    continuous_iff_continuousAt.mpr (fun q => (hback q).1),
    continuous_iff_continuousAt.mpr (fun z => (hforward z).1)⟩
  have hover (q : V) : (H q).1.val = proj q.val := by
    change (e.symm q).1.val = proj q.val
    have h := hbase (e.symm q)
    change proj (e (e.symm q)).val = _ at h
    rw [e.apply_symm_apply] at h
    exact h.symm
  have hequiv (q : V) (a : G) (hq : proj (A.act q.val a) ∈ U) :
      (H ⟨A.act q.val a, hq⟩).2 = (H q).2 * a := by
    change (e.symm ⟨A.act q.val a, hq⟩).2 = (e.symm q).2 * a
    have hq' : A.act (s (e.symm q).1) (e.symm q).2 = q.val := by
      exact congrArg Subtype.val (e.apply_symm_apply q)
    have hz : e ((e.symm q).1, (e.symm q).2 * a) = ⟨A.act q.val a, hq⟩ :=
      Subtype.ext ((A.act_mul _ _ _).symm.trans (congrArg (fun t => A.act t a) hq'))
    exact congrArg Prod.snd (e.symm_apply_eq.mpr hz.symm)
  exact ⟨⟨U, hU, H, hover, hequiv⟩, ⟨R, hback, hforward⟩, rfl, fun _ _ => rfl⟩

private theorem smooth_cast_source
    {Q M : Type u} [TopologicalSpace Q] [TopologicalSpace M] {d e n : ℕ}
    (h : d = e) (T : SmoothManifold e .euclidean Q) (S : SmoothManifold n .euclidean M)
    (f : Q → M) (hf : IsSmoothMap T S f) :
    IsSmoothMap (cast (congrArg (fun i => SmoothManifold i .euclidean Q) h.symm) T) S f := by
  subst d
  exact hf

private theorem smooth_cast_target
    {Q M : Type u} [TopologicalSpace Q] [TopologicalSpace M] {d e n : ℕ}
    (h : d = e) (T : SmoothManifold e .euclidean Q) (S : SmoothManifold n .euclidean M)
    (f : M → Q) (hf : IsSmoothMap S T f) :
    IsSmoothMap S (cast (congrArg (fun i => SmoothManifold i .euclidean Q) h.symm) T) f := by
  subst d
  exact hf

private theorem cast_action_smooth
    {Q G : Type u} [TopologicalSpace Q] [TopologicalSpace G] {d e k : ℕ}
    (h : d = e) (T : SmoothManifold e .euclidean Q) (L : SmoothManifold k .euclidean G)
    (act : Q × G → Q)
    (hs : ∀ R : PrincipalProduct (c := .euclidean) T L, IsSmoothMap R.manifold T act) :
    let T' := cast (congrArg (fun i => SmoothManifold i .euclidean Q) h.symm) T
    ∀ R : PrincipalProduct (c := .euclidean) T' L, IsSmoothMap R.manifold T' act := by
  subst d
  exact hs

private theorem cast_orbit_immersion
    {Q G : Type u} [TopologicalSpace Q] [TopologicalSpace G] {d e k : ℕ}
    (h : d = e) (T : SmoothManifold e .euclidean Q) (L : SmoothManifold k .euclidean G)
    (f : G → Q) (hs : ∃ hf : IsSmoothMap L T f,
      ∀ a, Function.Injective (differential L T f hf a)) :
    let T' := cast (congrArg (fun i => SmoothManifold i .euclidean Q) h.symm) T
    ∃ hf : IsSmoothMap L T' f, ∀ a, Function.Injective (differential L T' f hf a) := by
  subst d
  exact hs

private theorem chart_has_small_ball {n : ℕ} {M : Type u} [TopologicalSpace M]
    (c : ModelChart n .euclidean M) {p : M} (hp : p ∈ c.source) :
    ∃ ε > 0, ∀ z ∈ Metric.ball (c p).val ε,
      (⟨z, mem_univ z⟩ : ModelSpace n .euclidean) ∈ c.target := by
  let embed (z : Euclidean n) : ModelSpace n .euclidean := ⟨z, mem_univ z⟩
  have he : Continuous embed := continuous_id.subtype_mk _
  exact Metric.mem_nhds_iff.mp
    ((c.open_target.preimage he).mem_nhds (c.map_source hp))

/-- Assemble the radial charts into a principal bundle on the given orbit. -/
theorem exists_leafPrincipalCharts_conditional
    (hdimension : OrbitDimensionEqAddFiberDimension.{u,v})
    (haction : LeafActionExists.{u,v})
    (hradial : SmoothRadialSection.{u,v})
    (htransport : FrameTransportRight.{u,v}) :
    LeafPrincipalChartsExists.{u,v} := by
  classical
  intro n r M _ _ S ι E _ _ _ B g C L H F ω hC X u₀ D K hlifts hprojection
  letI := F.topology
  letI := D.topology
  letI := K.topology
  have hpdata := hprojection
  obtain ⟨hp, honto, _⟩ := hpdata
  obtain ⟨A, hA, hproj_act, htorsor, hact, horbit⟩ := haction hC X u₀ D K
  let Q := OrbitPoints X u₀
  let proj : Q → M := fun q => F.bundle.proj q.val
  let d := orbitDimension X u₀ - n
  have hdim : n + d = orbitDimension X u₀ := hdimension X u₀ D hprojection
  let T : SmoothManifold (n + d) .euclidean Q :=
    cast (congrArg (fun i => SmoothManifold i .euclidean Q) hdim.symm) D.manifold
  have hproj : IsSmoothMap T S proj := smooth_cast_source hdim D.manifold S proj hp
  have hpcont : Continuous proj := continuous_iff_continuousAt.mpr fun q => (hproj q).1
  have hact' : ∀ R : PrincipalProduct (c := .euclidean) T K.manifold,
      IsSmoothMap R.manifold T (fun z => A.act z.1 z.2) :=
    cast_action_smooth hdim D.manifold K.manifold _ hact
  have horbit' : ∀ q, ∃ hf : IsSmoothMap K.manifold T (A.act q),
      ∀ a, Function.Injective (differential K.manifold T (A.act q) hf a) :=
    fun q => cast_orbit_immersion hdim D.manifold K.manifold _ (horbit q)
  let charts : Set (PrincipalChart proj A) := {c | ChartSmooth S K.manifold T hpcont c}
  have radial :
      ∀ (c : ModelChart n .euclidean M), c ∈ S.smoothStructure.val →
        ∀ p ∈ c.source, ∀ ε > 0,
          (∀ z ∈ Metric.ball (c p).val ε,
            (⟨z, mem_univ z⟩ : ModelSpace n .euclidean) ∈ c.target) →
          ∃ (J : PrincipalChart proj A), J ∈ charts ∧
            J.baseSet = coordinateBall c p ε ∧
            ∃ q₀ : Q, proj q₀ = p ∧
              ∀ (x : J.baseSet) (a : K.subgroup),
                let q := (J.trivialization.symm (x, a)).val
                ∃ γ : PiecewiseSmoothPath S 0 1,
                  IsRadialPath c p x.val γ ∧
                  FrameTransport C γ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
                    (A.act q₀ a).val q.val ∧
                  FrameTransport C γ ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
                    q.val (A.act q₀ a).val := by
    intro c hc p hpc ε hε hball
    let U := coordinateBall c p ε
    have hpU : p ∈ U := ⟨hpc, Metric.mem_ball_self hε⟩
    obtain ⟨q₀, hq₀⟩ := honto p
    obtain ⟨hU, s, hs, hsection⟩ := hradial (F := F) (ω := ω) hC X u₀ D (@hlifts) c hc p ε hpU hball q₀ hq₀
    have hs' : IsSmoothMap (openManifold S U hU) T s :=
      smooth_cast_target hdim D.manifold _ s hs
    obtain ⟨J, hj, heq, hJ⟩ := principalChart_of_section
      S K.manifold T proj hproj A hproj_act htorsor hact' horbit' U hU s hs'
      (fun x => (hsection x).1)
    refine ⟨J, hj, heq, q₀, hq₀, fun x a => ?_⟩
    let y : U := ⟨x.val, heq ▸ x.property⟩
    obtain ⟨γ, hγ, hforward, hback⟩ := (hsection y).2
    refine ⟨γ, hγ, ?_, ?_⟩
    · rw [hJ x a, hA q₀ a, hA (s y) a]
      exact htransport (F := F) γ hforward a.val
    · rw [hJ x a, hA q₀ a, hA (s y) a]
      exact htransport (F := F) γ hback a.val
  let R : PrincipalProduct (c := .euclidean) T K.manifold :=
    principalProduct T K.manifold (exists_productCoordinates (Or.inr (Or.inl rfl))).some
  let bundle : SmoothPrincipalBundle S K.manifold K.lieGroup Q := {
    group_topology := lieGroup_topological K.lieGroup
    proj := proj
    continuous_proj := hpcont
    action := A
    continuous_action := continuous_iff_continuousAt.mpr fun z => (hact' R z).1
    proj_act := hproj_act
    charts := charts
    covers := by
      intro p
      obtain ⟨c, hc, hpc⟩ := S.smoothStructure.property.1.1 p
      obtain ⟨ε, hε, hball⟩ := chart_has_small_ball c hpc
      obtain ⟨J, hJ, heq, _⟩ := radial c hc p hpc ε hε hball
      refine ⟨J, hJ, ?_⟩
      rw [heq]
      exact ⟨hpc, Metric.mem_ball_self hε⟩
    totalManifold := T
    smooth_proj := hproj
    actionProduct := R
    smooth_action := hact' R
    smooth_charts := fun _ h => h }
  refine ⟨⟨bundle, hdim, ?_, fun _ => rfl, hA, htorsor, radial⟩⟩
  change cast (congrArg (fun i => SmoothManifold i .euclidean Q) hdim) T = D.manifold
  simp [T]

end Geo0702.Holonomy.LeafPrincipalCharts

universe v8_closure_23fff5b26b6ae7e1_u0 v8_closure_23fff5b26b6ae7e1_u1
theorem _root_.«Geo0702».«Holonomy».«LeafPrincipalCharts».«exists_leafPrincipalCharts» : _root_.«Specs».«Geo0702».«Holonomy».«LeafPrincipalCharts».«LeafPrincipalChartsExists».{v8_closure_23fff5b26b6ae7e1_u0, v8_closure_23fff5b26b6ae7e1_u1} :=
  @_root_.«Geo0702».«Holonomy».«LeafPrincipalCharts».«exists_leafPrincipalCharts_conditional».{v8_closure_23fff5b26b6ae7e1_u0, v8_closure_23fff5b26b6ae7e1_u1} (@_root_.«Geo0702».«Holonomy».«LeafAction».«orbit_dimension_eq_add_fiber_dimension».{v8_closure_23fff5b26b6ae7e1_u0, v8_closure_23fff5b26b6ae7e1_u1}) (@_root_.«Geo0702».«Holonomy».«LeafAction».«leafActionExists».{v8_closure_23fff5b26b6ae7e1_u0, v8_closure_23fff5b26b6ae7e1_u1}) (@_root_.«Geo0702».«Holonomy».«LeafRadialSection».«exists_smooth_radial_section».{v8_closure_23fff5b26b6ae7e1_u0, v8_closure_23fff5b26b6ae7e1_u1}) (@_root_.«Geo0702».«Holonomy».«LeafRadialSection».«frameTransport_right».{v8_closure_23fff5b26b6ae7e1_u0, v8_closure_23fff5b26b6ae7e1_u1})
