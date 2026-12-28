import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.CurvatureDistribution
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeSections
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BMaurer
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLieAtlas
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BForms
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MaurerForm
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.TranslationCalculus
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.InfinitesimalAdjoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.SmoothTangentFamilies
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.Exponential
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PrincipalHorizontalLift
import Batteries.Tactic.OpenPrivate

open scoped Manifold ContDiff
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.LieBrackets
open Specs.Geo0702.Core.Principal GeoEleven GeoEleven.GenomeAtlas GeoEleven.GenomeTangent
open Specs.GeoEleven.MaurerForm Specs.GeoEleven.Exponential
open private castTangent smooth_conjugation smooth_orbit smooth_rightAction from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal
namespace JointTopology.Bundles.BMaurer
noncomputable section
local notation "TS" => SmoothManifolds.TangentData.TangentSpace
set_option maxHeartbeats 1400000
set_option linter.overlappingInstances false

private theorem transport {m : ℕ} {M : Type*} [TopologicalSpace M]
    {S : Manifold m .euclidean M} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] (K : ∀ p : M, TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ] TS S p)
    {x y : M} (e : x = y) (v : E) :
    castTangent (T := S) e (K x v) = K y v := by cases e; rfl

theorem groupTheorem : groupType := by
  intro d G _ _ L E _ _ _ _ _ _ _ _ H a K ha hk
  let I := 𝓘(ℝ, E)
  have adEq (g : G) (v : TangentSpace I (1 : G)) :
      principalAdjoint H g (K 1 v) = K 1 (Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) g v) := by
    have hs := (GenomeAtlas.smoothMaps ha ha _).1.mpr (smooth_conjugation H g)
    unfold principalAdjoint
    rw [LinearMap.comp_apply, GenomeTangent.naturality a a L L ha ha K K hk hk _ hs 1 _
      (differential_spec _ _ _ _ _) v]
    exact transport K _ _
  let θ (g : G) (v : TangentSpace I g) := K 1 (maurerFormValue (E := E) g (fun _ => v))
  have right (g h : G) (u : TangentSpace I g) :
      θ (g*h) (mfderiv I I (fun x => x*h) g u) = principalAdjoint H h⁻¹ (θ g u) := by
    unfold θ
    exact (congrArg (K 1) (maurerForm_rightEquivariant (E := E) h g (fun _ => u))).trans (adEq h⁻¹ _).symm
  refine ⟨maurerForm_smooth, ?_, right, ?_, ?_⟩
  · intro g v
    have hs : ContMDiff I I ∞ (fun x : G => g⁻¹ * x) := contMDiff_mul_left
    rw [GenomeTangent.naturality a a L L ha ha K K hk hk _ hs g _
      (differential_spec _ _ _ _ _) v]
    have aux {x y : G} (e : x = y) (w : E) :
        (e ▸ K x w : TS L y) = K y w := by cases e; rfl
    exact (aux _ _).symm
  · intro g h u v
    change θ _ _ = _ + _
    rw [mfderiv_mul_apply g h u v, ← right]
    have left := congrArg (fun f : Specs.GeoEleven.Forms.FormValue (M := G) I 1 E =>
      K 1 (f h (fun _ => v))) (maurerForm_leftInvariant (E := E) g)
    change θ (g*h) (mfderiv I I (fun x => g*x) h v) = θ h v at left
    refine Eq.trans ?_ (congrArg₂ (· + ·) rfl left)
    exact (congrArg (K 1) (map_add (mfderiv I I (fun x => (g*h)⁻¹*x) (g*h)) _ _)).trans (map_add (K 1) _ _)
  · letI := FiniteDimensional.complete ℝ E
    obtain ⟨A,hA,hval⟩ := exists_adjoint (G := G) (E := E)
    refine ⟨A,hA,fun g v => ?_,fun X Y => ?_⟩
    · rw [hval, adEq]
    rw [adjointDifferential_eq_ad A hval X Y]
    let T := (Specs.Geo0702.Euler.ExteriorCalculus.cotangentValue L).tangent
    let e := Classical.choose (leftInvariant_correspondence L T H)
    have he := Classical.choose_spec (leftInvariant_correspondence L T H)
    let b := Classical.choose (bracket_exists L T).exists
    have hb := Classical.choose_spec (bracket_exists L T).exists
    let V (u : GroupLieAlgebra I G) (g : G) : TangentSpace I g :=
      mfderiv I I (fun x => g * x) (1 : G) u
    have hx (u : GroupLieAlgebra I G) (g : G) :
        (e (K 1 u)).val.val g = K g (V u g) := by
      have eq := he.2 (K 1 u) g _ (differential_spec L L _ (left_translation_smooth H g) 1)
      have hs : ContMDiff I I ∞ (fun x => g * x) := contMDiff_mul_left
      rw [GenomeTangent.naturality a a L L ha ha K K hk hk _ hs 1 _
        (differential_spec _ _ _ _ _) u] at eq
      have h := congrArg (fun z : TangentBundleData.TotalSpace L => (K z.1).symm z.2 : _ → E) eq
      apply (K g).symm.injective
      exact h.trans (((K (g * 1)).symm_apply_apply _).trans ((K g).symm_apply_apply (V u g)).symm)
    exact (GenomeFields.globalBracketComparison a ha T K hk b hb (V X) (V Y)
      (leftInvariantExtension (E := E) X).1 (leftInvariantExtension (E := E) Y).1
      (e (K 1 X)).val (e (K 1 Y)).val (hx X) (hx Y) 1).symm

theorem orbitTheorem : orbitType := by
  intro n d G M P _ _ _ _ L S H B E F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b K D ha hb hk hd X
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, F)
  let f (z : P × G) := B.action.act z.1 z.2
  have hs (p : P) : ContMDiff I J ∞ (B.action.act p) :=
    (GenomeAtlas.smoothMaps ha hb _).1.mpr (smooth_orbit B p)
  have eq (p : P) : principalFundamental B p (K 1 X) =
      D p (mfderiv I J (B.action.act p) 1 X) := by
    unfold principalFundamental
    exact (congrArg (castTangent (T := B.totalManifold) (B.action.act_one p))
      (GenomeTangent.naturality a b L B.totalManifold ha hb K D hk hd
        _ (hs p) _ _ (differential_spec _ _ _ (smooth_orbit B p) _) X)).trans
      (transport D (B.action.act_one p) _)
  constructor
  · have hf : ContMDiff (J.prod I) J ∞ f := by
      let : ChartedSpace (F × E) (P × G) := prodChartedSpace F P E G
      have : IsManifold 𝓘(ℝ, F × E) ∞ (P × G) := by
        rw [modelWithCornersSelf_prod]
        exact IsManifold.prod P G
      let C := B.actionProduct.coordinates
      obtain ⟨Q,hq,hm,matchQ⟩ := GenomeAtlas.product hb ha C
      have hprod := hm.trans (congrArg (AtlasData.maximalExtension (⊤ : ℕ∞)) hq)
      have hmatch : Matches ((b.prodCongr a).trans C.linearEquiv) B.actionProduct.manifold :=
        (B.actionProduct.atlas_eq.trans hprod.symm).trans matchQ
      have h := (GenomeAtlas.smoothMaps hmatch hb f).1
      rw [modelWithCornersSelf_prod] at h
      exact h.mpr B.smooth_action
    have ht := GeoEleven.contMDiff_tangentMapFamily hf
    have h := ht.comp (contMDiff_id.prodMk (contMDiff_const (c := (⟨1,X⟩ : TangentBundle I G))))
    apply h.congr
    intro p
    refine Bundle.TotalSpace.ext (B.action.act_one p).symm ?_
    exact heq_of_eq ((congrArg (D p).symm (eq p)).trans ((D p).symm_apply_apply _))
  · intro p
    have hγ := GeoEleven.Exponential.gamma_hasInitialVelocity X
    have e : (fun t : ℝ => expValue (t • X)) = GeoEleven.Exponential.gamma X :=
      funext fun t => (GeoEleven.Exponential.gamma_eq_exp_smul X t).symm
    change B.action.act p ((fun t : ℝ => expValue (t • X)) 0) = p ∧
      ContMDiff 𝓘(ℝ, ℝ) J ∞ (B.action.act p ∘ (fun t : ℝ => expValue (t • X))) ∧
      D p (mfderiv 𝓘(ℝ, ℝ) J (B.action.act p ∘ (fun t : ℝ => expValue (t • X))) 0 (1 : ℝ)) = _
    rw [e]
    refine ⟨(congrArg (B.action.act p) hγ.2.1).trans (B.action.act_one p),
      (hs p).comp hγ.1, Eq.trans (congrArg (D p) ?_) (eq p).symm⟩
    exact (mfderiv_comp_apply_of_eq 0 ((hs p).mdifferentiableAt (by simp))
      (hγ.1.mdifferentiableAt (by simp)) hγ.2.1 (1 : ℝ)).trans
        (congrArg (mfderiv I J (B.action.act p) 1) hγ.2.2.2)


open Geo0702.Holonomy.PrincipalHorizontalLift
open private differential_openInclusion_surjective from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PrincipalHorizontalLift
open private smooth_comp smooth_to_open from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
universe u
section Chain
variable {m n k : ℕ} {U V W : Type u} [TopologicalSpace U] [TopologicalSpace V]
  [TopologicalSpace W] {R : Manifold m .euclidean U} {S : Manifold n .euclidean V}
  {T : Manifold k .euclidean W}

private theorem chain {f : U → V} {g : V → W} (hf : IsSmoothMap R S f)
    (hg : IsSmoothMap S T g) (p : U) (v : TS R p) :
    differential S T g hg (f p) (differential R S f hf p v) =
    differential R T (fun x => g (f x)) (smooth_comp hf hg) p v :=
  LinearMap.congr_fun ((differential_exists R T _ (smooth_comp hf hg) p).unique
    (differential_comp _ _ _ f g hf hg p _ _ (differential_spec _ _ _ hf _)
      (differential_spec _ _ _ hg _)) (differential_spec _ _ _ _ _)) v

private theorem splitInj {f : U → V} {g : V → U} (hf : IsSmoothMap R S f)
    (hg : IsSmoothMap S R g) (h : g ∘ f = id) (p : U) :
    Function.Injective (differential R S f hf p) := by
  have inj {l : U → U} (hl : IsSmoothMap R R l) (e : l = id) :
      Function.Injective (differential R R l hl p) := by
    subst l
    rw [(differential_exists R R _ hl p).unique (differential_spec _ _ _ _ _) (differential_id R p)]
    exact Function.injective_id
  intro v w eq
  apply inj (smooth_comp hf hg) h
  exact (chain hf hg p v).symm.trans ((congrArg _ eq).trans (chain hf hg p w))
end Chain


variable {n d : ℕ} {G M P : Type u} [Group G] [TopologicalSpace G]
  [TopologicalSpace M] [TopologicalSpace P] {L : Manifold d .euclidean G}
  {S : Manifold n .euclidean M} {H : LieStructure L}
  (B : SmoothData.SmoothPrincipalBundle S L H P)

private theorem sameDim {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) (a : FiniteDimensional ℝ V)
    (b : FiniteDimensional ℝ W) (e : Module.finrank ℝ V = Module.finrank ℝ W)
    (h : Function.Surjective f) : Function.Injective f :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mpr h

private theorem dimensions {V W U : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U]
    (f : V →ₗ[ℝ] W) (r : W →ₗ[ℝ] U) (a : FiniteDimensional ℝ W)
    (h : Function.Injective f) (s : Function.Surjective r) (z : ∀ x, r (f x) = 0)
    (e : Module.finrank ℝ W = Module.finrank ℝ U + Module.finrank ℝ V) :
    LinearMap.range f = LinearMap.ker r := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x,rfl⟩
    exact z x
  · have t := r.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr s,finrank_top,e] at t
    rw [LinearMap.finrank_range_of_inj h, Nat.add_left_cancel t]

private theorem orbitInjective (p : P) :
    Function.Injective (principalFundamental B p) := by
  obtain ⟨c,hc,hp⟩ := B.covers (B.proj p)
  let U := B.proj ⁻¹' c.baseSet
  have hu : IsOpen U := c.isOpen_baseSet.preimage B.continuous_proj
  let T := openManifold B.totalManifold U hu
  let f : G → U := fun x => ⟨B.action.act p x, by
    change B.proj (B.action.act p x) ∈ c.baseSet
    rwa [B.proj_act]⟩
  have hf : IsSmooth L T f := smooth_to_open hu _ (smooth_orbit B p) (fun x => (f x).property)
  obtain ⟨R,hr,_⟩ := B.smooth_charts c hc
  let g := (c.trivialization ⟨p,hp⟩).2
  let k (q : U) := g⁻¹ * (c.trivialization q).2
  have hk : IsSmooth T L k :=
    smooth_comp (smooth_comp hr (differential_product _ _ R.coordinates R.manifold R.atlas_eq).2.1)
      (left_translation_smooth H g⁻¹)
  have he : k ∘ f = id := by
    funext x
    change g⁻¹ * (c.trivialization (f x)).2 = x
    rw [c.equivariant ⟨p,hp⟩ x (f x).property]
    exact inv_mul_cancel_left g x
  have hi : IsSmooth T B.totalManifold Subtype.val :=
    (exists_openSubset_smoothManifold B.totalManifold U hu).choose_spec.2.2
  have h1 := tangent_dimension T (f 1)
  have h2 := tangent_dimension B.totalManifold (f 1).val
  have hi' : Function.Injective (differential T B.totalManifold Subtype.val hi (f 1)) :=
    sameDim (differential T B.totalManifold Subtype.val hi (f 1)) h1.1 h2.1 (h1.2.trans h2.2.symm)
      (differential_openInclusion_surjective B.totalManifold hu (f 1))
  have hcast {x y : P} (h : x = y) :
      Function.Injective (castTangent (T := B.totalManifold) h) := by
    cases h
    exact Function.injective_id
  intro v w h
  apply splitInj hf hk he 1
  apply hi'
  exact (chain hf hi 1 v).trans ((hcast (B.action.act_one p) h).trans (chain hf hi 1 w).symm)

theorem verticalTheorem : verticalType := by
  intro n d G M P _ _ _ _ L S H B p
  have hi := orbitInjective B p
  refine ⟨hi, ?_⟩
  have hv := tangent_dimension B.totalManifold p
  have hm := tangent_dimension S (B.proj p)
  have hg := tangent_dimension L (1 : G)
  exact dimensions (V := PrincipalLieAlgebra L) (W := TS B.totalManifold p) (U := TS S (B.proj p)) (principalFundamental B p) (differential B.totalManifold S B.proj B.smooth_proj p)
    hv.1 hi (principalProjection_differential_surjective B p) (principalFundamental_differential_zero B p)
    (hv.2.trans (congrArg₂ Nat.add hm.2 hg.2).symm)

private theorem castChain {m k l : ℕ} {U V W : Type u}
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
    {R : Manifold m .euclidean U} {T : Manifold k .euclidean V}
    {Z : Manifold l .euclidean W} {f : U → V} {g : V → W}
    (hf : IsSmoothMap R T f) (hg : IsSmoothMap T Z g) {p : U} {x : V} {y : W}
    (e : f p = x) (h : g x = y) (v : TS R p) :
    castTangent (T := Z) h (differential T Z g hg x
      (castTangent (T := T) e (differential R T f hf p v))) =
    castTangent (T := Z) ((congrArg g e).trans h)
      (differential R Z (fun z => g (f z)) (smooth_comp hf hg) p v) := by
  subst x y
  exact chain hf hg p v

private theorem castCongr {f g : G → P} (hf : IsSmooth L B.totalManifold f)
    (hg : IsSmooth L B.totalManifold g) (e : f = g) {q : P}
    (a : f 1 = q) (b : g 1 = q) (v : PrincipalLieAlgebra L) :
    castTangent (T := B.totalManifold) a (differential L B.totalManifold f hf 1 v) =
    castTangent (T := B.totalManifold) b (differential L B.totalManifold g hg 1 v) := by
  subst g
  rfl

theorem fundamentalRight (p : P) (g : G) (v : PrincipalLieAlgebra L) :
    principalRightDifferential B g p (principalFundamental B p v) =
      principalFundamental B (B.action.act p g) (principalAdjoint H g⁻¹ v) := by
  refine (castChain (smooth_orbit B p) (smooth_rightAction B g) (B.action.act_one p)
    rfl v).trans (Eq.trans ?_ (castChain (smooth_conjugation H g⁻¹)
      (smooth_orbit B (B.action.act p g)) (by simp) (B.action.act_one _) v).symm)
  refine castCongr B (smooth_comp (smooth_orbit B p) (smooth_rightAction B g))
    (smooth_comp (smooth_conjugation H g⁻¹) (smooth_orbit B (B.action.act p g))) ?_ _ _ v
  funext x
  simp only [B.action.act_mul, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]

private theorem splitCompl {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) (r : W →ₗ[ℝ] V)
    (h : ∀ x, r (f x) = x) : IsCompl (LinearMap.range f) (LinearMap.ker r) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro _ ⟨v,rfl⟩ hv
    have e : v = 0 := (h v).symm.trans hv
    rw [e,map_zero]
  · apply codisjoint_iff.mpr
    apply top_unique
    intro v _
    refine Submodule.mem_sup.mpr ⟨f (r v),⟨_,rfl⟩,v - f (r v),?_,add_sub_cancel _ _⟩
    rw [LinearMap.mem_ker,map_sub,h,sub_self]

private theorem uniqueCoefficient {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) (r : W →ₗ[ℝ] V)
    (C : Submodule ℝ W) (hi : Function.Injective f) (hc : IsCompl (LinearMap.range f) C)
    (hr : ∀ v, v - f (r v) ∈ C) (v : W) (x : V) : r v = x ↔ v - f x ∈ C := by
  constructor
  · rintro rfl
    exact hr v
  intro hx
  apply hi
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp hc.disjoint
  · exact ⟨r v - x, map_sub _ _ _⟩
  · simpa only [sub_sub_sub_cancel_left] using C.sub_mem hx (hr v)

private theorem residual {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) (r : W →ₗ[ℝ] V)
    (h : ∀ x, r (f x) = x) (v : W) : v - f (r v) ∈ LinearMap.ker r := by
  rw [LinearMap.mem_ker,map_sub,h,sub_self]

private theorem subImage {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) (C : Submodule ℝ W)
    (v w : V) (h : f (v - w) ∈ C) : f v - f w ∈ C := by
  rwa [← map_sub]

theorem horizontalTheorem : horizontalType := by
  intro n d G M P _ _ _ _ L S H B
  have vert := verticalTheorem B
  constructor
  · intro conn
    have rep (p : P) (x : PrincipalLieAlgebra L) :
        principalOneForm B conn.form p (principalFundamental B p x) = x :=
      conn.reproduces p x
    refine ⟨⟨fun p => ?_,conn.form,fun p v => ?_⟩,fun p g v hv => ?_⟩
    · rw [← (vert p).2]
      exact splitCompl (V := PrincipalLieAlgebra L) (W := TS B.totalManifold p) (principalFundamental B p) (principalOneForm B conn.form p) (rep p)
    · exact residual (V := PrincipalLieAlgebra L) (W := TS B.totalManifold p)
        (principalFundamental B p) (principalOneForm B conn.form p) (rep p) v
    · change principalOneForm B conn.form p v = 0 at hv
      exact (conn.equivariant p g v).trans
        ((congrArg (principalAdjoint H g⁻¹) hv).trans (map_zero _))
  · rintro C ⟨hc,α,hα⟩ hi
    have coeff (p : P) := uniqueCoefficient (V := PrincipalLieAlgebra L) (W := TS B.totalManifold p) (principalFundamental B p)
      (principalOneForm B α p) (C p) (vert p).1 (by rw [(vert p).2]; exact hc p) (hα p)
    have rep (p : P) (x : PrincipalLieAlgebra L) :
        principalOneForm B α p (principalFundamental B p x) = x :=
      (coeff p _ _).mpr (by rw [sub_self]; exact (C p).zero_mem)
    have equiv (p : P) (g : G) (v : TS B.totalManifold p) :
        principalOneForm B α _ (principalRightDifferential B g p v) =
        principalAdjoint H g⁻¹ (principalOneForm B α p v) := by
      apply (coeff _ _ _).mpr
      rw [← fundamentalRight]
      exact subImage (V := TS B.totalManifold p) (W := TS B.totalManifold (B.action.act p g))
        (principalRightDifferential B g p) (C _) v _ (hi p g _ (hα p v))
    let conn : PrincipalConnection B := ⟨α,rep,equiv⟩
    refine ⟨conn,?_,coeff⟩
    funext p
    ext v
    change principalOneForm B α p v = 0 ↔ v ∈ C p
    rw [coeff,map_zero]
    exact iff_of_eq (congrArg (fun x => x ∈ C p) (sub_zero v))

open SmoothManifolds.TangentBundleData SmoothManifolds.VectorFieldData
open SmoothManifolds.FrameData Specs.Geo0702.Euler.ExteriorCalculus
open scoped Topology
set_option backward.isDefEq.respectTransparency false

private theorem changeField {m : ℕ} {Q : Type u} [TopologicalSpace Q]
    {T : Manifold m .euclidean Q} {U : TangentBundleStructure T}
    (V : TangentBundleStructure T) (X : SmoothField U) :
    ∃ Y : SmoothField V, Y.val = X.val := by
  let D := VectorFields.derivationOfField T U X
  refine ⟨VectorFields.fieldOfDerivation T V D, ?_⟩
  exact congrArg (fun Z : SmoothField U => Z.val) ((VectorFields.fieldDerivationEquiv T U).symm_apply_apply X)

private theorem fundamentalField (v : PrincipalLieAlgebra L) :
    ∃ Y : SmoothField (cotangentValue B.totalManifold).tangent,
      Y.val = fun p => principalFundamental B p v := by
  let a := ContinuousLinearEquiv.refl ℝ (ModelData.Euclidean d)
  let b := ContinuousLinearEquiv.refl ℝ (ModelData.Euclidean (n+d))
  obtain ⟨_,_,c,im,lg,ha,_⟩ := GenomeGroup.fromGenome a L H
  obtain ⟨c',im',hb⟩ := GenomeAtlas.fromGenome b B.totalManifold
  haveI := B.totalManifold.topologicalManifold.hausdorff
  haveI := B.totalManifold.topologicalManifold.secondCountable
  obtain ⟨K,hk,_⟩ := GenomeTangent.fiberComparison a L ha
  obtain ⟨U,D,hd,⟨⟨e,he⟩,_⟩,_⟩ := GenomeSections.sectionComparison.{0,u,0,u} b B.totalManifold hb
  have hs := (orbitTheorem B a b K D ha hb hk hd ((K 1).symm v)).1
  rw [LinearEquiv.apply_symm_apply] at hs
  let X (p : P) := (D p).symm (principalFundamental B p v)
  obtain ⟨Y,hY⟩ := changeField (cotangentValue B.totalManifold).tangent (e ⟨X,hs⟩)
  refine ⟨Y,hY.trans ?_⟩
  funext p
  exact (he _ p).trans ((D p).apply_symm_apply _)

private theorem solveProjection {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) (C : Submodule ℝ W)
    (hi : Function.Injective f) (hc : IsCompl (LinearMap.range f) C) :
    ∃ r : W →ₗ[ℝ] V, ∀ v, v - f (r v) ∈ C := by
  let e := LinearEquiv.ofInjective f hi
  let g := (LinearMap.range f).projectionOnto C hc
  refine ⟨e.symm.toLinearMap.comp g, fun v => ?_⟩
  have h : f (e.symm (g v)) = (LinearMap.range f).projection C hc v :=
    congrArg Subtype.val (e.apply_symm_apply (g v))
  change v - f (e.symm (g v)) ∈ C
  rw [h, ← Submodule.projection_eq_self_sub_projection]
  exact Submodule.projection_apply_mem _ _

local notation "RVec" => ModelData.Euclidean

private theorem smoothMatrix {m : ℕ} {Q : Type u} [TopologicalSpace Q]
    {T : Manifold m .euclidean Q} (p : Q) (A : Q → RVec d →L[ℝ] RVec d)
    (h : ∀ x, VectorSmoothAt T.smoothStructure.val (fun q => A q x) p) :
    VectorSmoothAt T.smoothStructure.val A p := by
  let M (i : Fin d) (q : Q) : RVec d →L[ℝ] RVec d :=
    (ContinuousLinearMap.proj i).smulRight (A q (Pi.single i 1))
  have eq : (fun q => ∑ i, M i q) = A := by
    funext q
    apply ContinuousLinearMap.ext
    intro x
    change (∑ i, M i q) x = A q x
    have hx := (Pi.basisFun ℝ (Fin d)).sum_repr x
    simp only [Pi.basisFun_repr, Pi.basisFun_apply] at hx
    conv => rhs; rw [← hx]
    simp only [M, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, map_sum, map_smul]
  rw [← eq]
  exact VectorSmoothAt.sum (f := M) (fun i => (h _).postcomp
    (contDiff_const.smulRight contDiff_id))

private theorem invertibleOfInj (A : RVec d →L[ℝ] RVec d) (h : Function.Injective A) :
    A.IsInvertible := by
  let e := LinearEquiv.ofBijective A.toLinearMap
    ⟨h,(LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp h⟩
  exact ⟨e.toContinuousLinearEquiv,rfl⟩

private theorem tailSmooth {m : ℕ} {Q : Type u} [TopologicalSpace Q]
    {T : Manifold (m+d) .euclidean Q} {U : Set Q} {hU : IsOpen U}
    (b : letI := (cotangentValue T).realization.space.topology
         LocalFrame (cotangentValue T).realization.space.bundle U hU)
    (p : Q) (hp : p ∈ U) (X : SmoothField (cotangentValue T).tangent)
    (f : ∀ q, TS T q →ₗ[ℝ] RVec d)
    (hf : letI := (cotangentValue T).realization.space.topology
          ∀ q (hq : q ∈ U) v i, f q v i =
      (b.basis ⟨q,hq⟩).equivFun v (Fin.natAdd m i)) :
    VectorSmoothAt T.smoothStructure.val (fun q => f q (X.val q)) p := by
  let K := cotangentValue T
  letI := K.realization.space.topology
  letI := K.tangent.topology
  let E := K.realization.space.bundle
  let s (q : U) := X.val q.val
  have hs := (Frames.smooth_section_iff_coefficients E U hU b s).mp (fun q =>
    manifoldContDiffAt_comp T.smoothStructure.property.1.1
      (VectorFields.open_inclusion_smooth T U hU q)
      (manifoldContDiffAt_comp K.tangent.manifold.smoothStructure.property.1.1
        (X.smooth q.val) (K.realization.smooth_from_original ⟨q.val,X.val q.val⟩)))
  apply VectorSmoothAt.pi
  intro i
  apply ((hs (Fin.natAdd m i) ⟨p,hp⟩).totalize hU).congr
  filter_upwards [hU.mem_nhds hp] with q hq
  rw [totalize_of_mem _ _ hq,hf q hq]
  rfl

private theorem coefficientSmooth
    (D : DistributionData.SmoothDistribution (cotangentValue B.totalManifold) n)
    (hc : ∀ p, IsCompl (vertical B p) (D.fiber p))
    (r : ∀ p, TS B.totalManifold p →ₗ[ℝ] PrincipalLieAlgebra L)
    (hr : ∀ p v, v - principalFundamental B p (r p v) ∈ D.fiber p)
    (X : SmoothField (cotangentValue B.totalManifold).tangent) (p : P) :
    VectorSmoothAt B.totalManifold.smoothStructure.val
      (fun q => principalLieCoordinates L (r q (X.val q))) p := by
  classical
  let T := B.totalManifold
  letI := (cotangentValue T).realization.space.topology
  obtain ⟨_,U,hU,hp,b,hb⟩ := D.smooth p
  let f (q : P) : TS T q →ₗ[ℝ] RVec d :=
    if hq : q ∈ U then LinearMap.pi fun i =>
      (LinearMap.proj (Fin.natAdd n i)).comp (b.basis ⟨q,hq⟩).equivFun.toLinearMap
    else 0
  have hf (q : P) (hq : q ∈ U) (v : TS T q) (i : Fin d) :
      f q v i = (b.basis ⟨q,hq⟩).equivFun v (Fin.natAdd n i) := by
    unfold f
    rw [dite_eq_left hq]
    rfl
  have ker (q : P) (hq : q ∈ U) (v : TS T q) : v ∈ D.fiber q ↔ f q v = 0 := by
    rw [hb ⟨q,hq⟩ v]
    constructor
    · intro h
      funext i
      rw [hf q hq]
      exact h _ (Nat.le_add_right n _)
    · intro h j hj
      let i : Fin d := ⟨j.val - n, by omega⟩
      have eq : j = Fin.natAdd n i := Fin.ext (Nat.add_sub_of_le hj).symm
      rw [eq, ← hf q hq, h]
      rfl
  let e := principalLieCoordinates L
  let A (q : P) : RVec d →L[ℝ] RVec d :=
    ((f q).comp ((principalFundamental B q).comp e.symm.toLinearMap)).toContinuousLinearMap
  have inv (q : P) (hq : q ∈ U) : (A q).IsInvertible := by
    apply invertibleOfInj
    intro x y h
    apply e.symm.injective
    apply (verticalTheorem B q).1
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp (hc q).disjoint
    · rw [← (verticalTheorem B q).2]
      exact ⟨_, map_sub (principalFundamental B q) (e.symm x) (e.symm y)⟩
    · rw [ker q hq,map_sub]
      exact sub_eq_zero.mpr h
  have sm : VectorSmoothAt T.smoothStructure.val A p := by
    apply smoothMatrix (T := T)
    intro x
    obtain ⟨Y,hY⟩ := fundamentalField B (e.symm x)
    have s := tailSmooth (T := T) b p hp Y f hf
    rw [hY] at s
    exact s
  apply ((sm.inverse (inv p hp)).clm_apply (tailSmooth (T := T) b p hp X f hf)).congr
  filter_upwards [hU.mem_nhds hp] with q hq
  have eq : f q (X.val q) = A q (e (r q (X.val q))) := by
    have h := (ker q hq _).mp (hr q (X.val q))
    change f q (X.val q) = f q (principalFundamental B q (e.symm (e (r q (X.val q)))))
    rw [LinearEquiv.symm_apply_apply]
    exact sub_eq_zero.mp ((map_sub (f q) (X.val q) (principalFundamental B q (r q (X.val q)))).symm.trans h)
  rw [eq]
  exact (inv q hq).inverse_apply_self _

private theorem rankCompl {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) (C : Submodule ℝ W)
    (hi : Function.Injective f) (hc : IsCompl (LinearMap.range f) C)
    (hw : FiniteDimensional ℝ W) (ew : Module.finrank ℝ W = n + d)
    (ev : Module.finrank ℝ V = d) : Module.finrank ℝ C = n := by
  have t := Submodule.finrank_add_eq_of_isCompl hc
  rw [LinearMap.finrank_range_of_inj hi, ev, ew, Nat.add_comm n d] at t
  exact Nat.add_left_cancel t

private theorem supZero {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) (C : Submodule ℝ W) :
    C ⊔ Submodule.map f ⊥ = C := by rw [Submodule.map_bot, sup_bot_eq]

theorem distributionTheorem : distributionType := by
  intro n d G M P _ _ _ _ L S H B
  let T := B.totalManifold
  let K := cotangentValue T
  have vert := verticalTheorem B
  constructor
  · intro conn
    have rank (q : P) : Module.finrank ℝ (horizontalSpace B conn q) = n := by
      have h := ((horizontalTheorem B).1 conn).1.1 q
      rw [← (vert q).2] at h
      exact rankCompl (V := PrincipalLieAlgebra L) (W := TS T q) (principalFundamental B q)
        (horizontalSpace B conn q) (vert q).1 h (tangent_dimension T q).1
        (tangent_dimension T q).2 (tangent_dimension L (1 : G)).2
    have z (q : P) := supZero (V := PrincipalLieAlgebra L) (W := TS T q)
      (principalFundamental B q) (horizontalSpace B conn q)
    obtain ⟨D,hD⟩ := Geo0702.Holonomy.CurvatureDistribution.smooth_horizontal_fundamental
      B conn ⊥ n (fun q => (congrArg (fun C : Submodule ℝ (TS T q) => Module.finrank ℝ C) (z q)).trans (rank q))
    exact ⟨D,funext fun q => (hD q).trans (z q)⟩
  intro D hc
  refine ⟨hc,?_⟩
  choose r hr using fun p => solveProjection (V := PrincipalLieAlgebra L) (W := TS T p)
    (principalFundamental B p) (D.fiber p) (vert p).1 (by rw [(vert p).2]; exact hc p)
  let α (i : Fin d) (p : P) := (LinearMap.proj i).comp
    ((principalLieCoordinates L).toLinearMap.comp (r p))
  have hα (i : Fin d) : CovectorData.IsOneForm K (α i) := by
    apply Geo0702.Holonomy.FrameConnectionForm.oneForm_of_smoothEvaluations
    intro X p
    obtain ⟨Y,hY⟩ := changeField K.tangent (P202.ConnectionData.originalField T X)
    have h := coefficientSmooth B D hc r hr Y p
    rw [hY] at h
    exact h.postcomp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).contDiff
  let form : PrincipalForm B 1 := fun i =>
    ⟨fun p => (exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TS T p))).symm (α i p),
      ((canonicalCalculusValue T).val.mem_forms 1 _).mpr
        (ExteriorDerivativeResults.oneForm_isForm K (formBundleValue T 1) (α i) (hα i))⟩
  refine ⟨form,fun p v => ?_⟩
  have eq : principalOneForm B form p v = r p v := by
    change (principalLieCoordinates L).symm (fun i =>
      ExteriorData.evaluate (TS T p) 1 ((form i).val p) (fun _ => v)) = r p v
    apply (principalLieCoordinates L).symm_apply_eq.mpr
    funext i
    rw [CartanResults.evaluate_degree_one]
    change exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TS T p))
      ((exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TS T p))).symm (α i p)) v = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [eq]
  exact hr p v

end
end JointTopology.Bundles.BMaurer
