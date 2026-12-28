import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBPantsSmooth
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DAnnulusArc
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DAnnulusFlow
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DAnnulusPassage
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DAnnulusCoordinates
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Applications.InvarianceDomain
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DAnnulusArc
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DAnnulusFlow
/-! Smooth annuli for the two incoming circles in the band construction
(TOP02-5.10-A2). A topological cylinder identifies the two rims by invariance
of domain. Change the parametrization in collars of both rims, allowing a
separate reflection at each end. The spanning arc and flow constructions
then let the planar passage and coordinate theorems cover the whole cylinder. -/

noncomputable section
namespace JointTopology.Bands.Annulus
open HandleData SmoothManifolds ModelData Set Filter Topology DGlue
open scoped ContDiff
universe u v

abbrev Line := ModelData.Euclidean 1
def H : Set Line := {v | 0 ≤ v 0}
def o : H := ⟨0,le_refl (0:ℝ)⟩
abbrev R := (univ : Set Line)
def z : R := ⟨0,trivial⟩
def inc (x : H) : R := ⟨x.val,trivial⟩

def Extends {X : Type u} (P : Plots X) (p : X) : Prop :=
  ∀ f : H → X, f o = p → P H f o →
    ∃ g : R → X, P R g z ∧ (g ∘ inc) =ᶠ[𝓝 o] f

theorem transport {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {P : Plots X} {Q : Plots Y} (e : X ≃ₜ Y)
    (h : ∀ p, matchesAt P Q e p) (p : X) :
    Extends P p ↔ Extends Q (e p) := by
  constructor
  · intro a f eq hf
    have b := h _ 1 H (e.symm ∘ f) o rfl
    rw [← Function.comp_assoc, Homeomorph.self_comp_symm, Function.id_comp] at b
    obtain ⟨g,hg,eg⟩ := a _ (by simp [eq]) (b.mpr hf)
    refine ⟨e ∘ g,(h _ 1 R g z rfl).mp hg,?_⟩
    filter_upwards [eg] with x hx
    exact (congrArg e hx).trans (e.apply_symm_apply _)
  · intro a f eq hf
    obtain ⟨g,hg,eg⟩ := a _ (congrArg e eq) ((h _ 1 H f o rfl).mp hf)
    refine ⟨e.symm ∘ g,(h _ 1 R _ z rfl).mpr ?_,?_⟩
    · simpa [Function.comp_def] using hg
    · filter_upwards [eg] with x hx
      exact (congrArg e.symm hx).trans (e.symm_apply_apply _)

theorem obstruction (q : R → ℝ) (a : ambient id R q z)
    (pos : ∀ x, 0 ≤ q x) (right : ∀ᶠ x in 𝓝 o, q (inc x) = x.val 0) : False := by
  let l : ℝ → Line := fun t _ => t
  let r : ℝ → R := fun t => ⟨l t,trivial⟩
  let b : ℝ → H := fun t => ⟨l (max t 0),le_max_right t (0:ℝ)⟩
  have cl : ContDiff ℝ ∞ l := contDiff_pi.mpr fun _ => contDiff_id
  have cr : Tendsto r (𝓝 0) (𝓝 z) := (cl.continuous.subtype_mk _).continuousAt
  have cb : Tendsto b (𝓝 0) (𝓝 o) := by
    have h : Continuous b := (cl.continuous.comp (continuous_id.max continuous_const)).subtype_mk _
    rw [show o = b 0 by ext i; simp [b,o,l]]; exact h.tendsto 0
  obtain ⟨U,u,m,F,d,e⟩ := a
  have df : DifferentiableAt ℝ (q ∘ r) 0 := by
    apply ((d.contDiffAt (u.mem_nhds m)).comp (f := l) 0 cl.contDiffAt).differentiableAt
      (by simp) |>.congr_of_eventuallyEq
    exact (cr.eventually e).mono fun _ h => h.symm
  have mn : IsLocalMin (q ∘ r) 0 := by
    have h : q (r 0) = 0 := right.self_of_nhds
    exact Eventually.of_forall fun x => h.le.trans (pos _)
  have dr : HasDerivWithinAt (q ∘ r) 1 (Ici 0) 0 := by
    apply (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ le_rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (cb.eventually right),self_mem_nhdsWithin]
      with t ht ht'
    simpa [b,inc,l,r,max_eq_left (show 0 ≤ t from ht')] using ht
  exact zero_ne_one (mn.deriv_eq_zero.symm.trans
    (((df.hasDerivAt.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans (dr.derivWithin (uniqueDiffWithinAt_Ici 0))))

theorem localLift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : H → s} (a : ambient Subtype.val H f o)
    (m : (f o).val ∈ interior s) :
    ∃ g : R → s, ambient Subtype.val R g z ∧ (g ∘ inc) =ᶠ[𝓝 o] f := by
  classical
  obtain ⟨U,u,h,F,d,e⟩ := a
  let g : R → s := fun x => if t : F x.val ∈ s then ⟨F x.val,t⟩ else f o
  have eq : ∀ᶠ x in 𝓝 z, F x.val = (g x).val := by
    have m' : F z.val ∈ interior s := e.eq_of_nhds.symm ▸ m
    filter_upwards [((d.continuousOn.continuousAt (u.mem_nhds (show z.val ∈ U from h))).comp
      (continuousAt_subtype_val (x := z))).eventually (mem_interior_iff_mem_nhds.mp m')] with x hx
    simp [g,dite_eq_left (show F x.val ∈ s from hx)]
  refine ⟨g,⟨U,u,h,F,d,eq⟩,?_⟩
  have ci : Continuous inc := continuous_subtype_val.subtype_mk _
  filter_upwards [ci.continuousAt.eventually eq,e] with x hx ex
  exact Subtype.ext (hx.symm.trans ex)

theorem surface (T : Body.{u} 2) (p : T.X) :
    Extends (charts T.smooth) p ↔ p ∉ boundary T.smooth := by
  obtain ⟨c,hp,test,mark,_⟩ := standard T.smooth p
  rw [mark p hp]
  change _ ↔ (c p).val (Fin.last 1) ≠ 0
  let i := Fin.last 1
  constructor
  · intro h hz
    let F : Line → ModelData.Euclidean 2 := fun x j => (c p).val j + x 0
    have d : ContDiff ℝ ∞ F := contDiff_pi.mpr fun j =>
      contDiff_const.add (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0)
    let k : H → ModelData.ModelSpace 2 .halfSpace := fun x =>
      ⟨F x.val,show 0 ≤ (c p).val i + x.val 0 from add_nonneg (c p).property x.property⟩
    have ck : Continuous k := (d.continuous.comp continuous_subtype_val).subtype_mk _
    have ko : k o = c p := by ext j; simp [k,F,o]
    have kt : k o ∈ c.target := ko.symm ▸ c.map_source hp
    have near := ck.continuousAt.eventually (c.open_target.eventually_mem kt)
    let f := c.symm ∘ k
    have fo : f o = p := by simp [f,ko,c.left_inv hp]
    have hf : charts T.smooth H f o := by
      apply (test H f o (fo.symm ▸ hp)).mpr
      refine ⟨(c.symm.continuousAt kt).comp ck.continuousAt,univ,isOpen_univ,
        mem_univ _,F,d.contDiffOn,?_⟩
      exact near.mono fun x hx => congrArg Subtype.val (c.right_inv hx).symm
    obtain ⟨g,hg,eg⟩ := h f fo hf
    have gz : g z = p := eg.eq_of_nhds.trans fo
    obtain ⟨U,u,m,G,D,e⟩ := ((test R g z (gz.symm ▸ hp)).mp hg).2
    apply obstruction (fun t => (c (g t)).val i) _ (fun t => (c (g t)).property)
    · filter_upwards [near,eg] with x hx ex
      change (c ((g ∘ inc) x)).val i = _
      rw [ex]
      change (c (c.symm (k x))).val i = _
      rw [c.right_inv hx]
      exact (congrArg (· + x.val 0) hz).trans (zero_add _)
    · exact ⟨U,u,m,fun x => G x i,contDiffOn_pi.mp D i,
        e.mono fun x hx => congrFun hx i⟩
  · intro hi f fo hf
    have fs : f o ∈ c.source := fo.symm ▸ hp
    have m : (c (f o)).val ∈ interior (ModelData.modelSet 2 .halfSpace) := by
      rw [fo]
      exact mem_interior.mpr ⟨{v | 0 < v i},fun v hv => le_of_lt (show 0 < v i from hv),
        isOpen_lt continuous_const (continuous_apply _),lt_of_le_of_ne (c p).property (Ne.symm hi)⟩
    obtain ⟨k,⟨U,u,t,F,d,e⟩,ek⟩ := localLift (f := c ∘ f) ((test H f o fs).mp hf).2 m
    have ck : ContinuousAt k z := IsInducing.subtypeVal.continuousAt_iff.mpr
      (((d.continuousOn.continuousAt (u.mem_nhds t)).comp continuousAt_subtype_val).congr e)
    have kt : k z ∈ c.target := by rw [show k z = c (f o) from ek.eq_of_nhds]; exact c.map_source fs
    refine ⟨c.symm ∘ k,(test R (c.symm ∘ k) z (c.map_target kt)).mpr
      ⟨(c.symm.continuousAt kt).comp ck,U,u,t,F,d,?_⟩,?_⟩
    · filter_upwards [ck.eventually (c.open_target.eventually_mem kt),e] with x hx ex
      exact ex.trans (congrArg Subtype.val (c.right_inv hx).symm)
    · filter_upwards [hf.1.eventually (c.open_source.eventually_mem fs),ek] with x hx ex
      exact (congrArg c.symm ex).trans (c.left_inv hx)

theorem sphereExtends (p : HandleData.Sphere 2) : Extends (ambient Subtype.val) p := by
  classical
  rintro f fo ⟨U,u,h,F,d,e⟩
  let g : R → HandleData.Sphere 2 := fun x => if t : F x.val ≠ 0 then
    ⟨‖F x.val‖⁻¹ • F x.val,by rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr t)]⟩ else p
  have n (x : H) : (f x).val ≠ 0 := norm_ne_zero_iff.mp (by rw [(f x).property]; norm_num)
  have nz : F z.val ≠ 0 := e.eq_of_nhds.symm ▸ n o
  let W := U ∩ F ⁻¹' ({0}ᶜ : Set (V 2))
  have w : IsOpen W := d.continuousOn.isOpen_inter_preimage u isClosed_singleton.isOpen_compl
  have m : z.val ∈ W := ⟨h,nz⟩
  have D : ContDiffOn ℝ ∞ F W := d.mono inter_subset_left
  have N : ∀ x ∈ W, F x ≠ 0 := fun _ hx => hx.2
  refine ⟨g,⟨W,w,m,fun x => ‖F x‖⁻¹ • F x,
    ((D.norm ℝ N).inv (fun x hx => norm_ne_zero_iff.mpr (N x hx))).smul D,?_⟩,?_⟩
  · filter_upwards [(continuousAt_subtype_val (x := z)).eventually (w.eventually_mem m)] with x hx
    simp [g,N _ hx]
  · filter_upwards [e] with x hx
    have E : F (inc x).val = (f x).val := hx
    apply Subtype.ext
    simp [g,E,n x,(f x).property]

abbrev Cylinder := HandleData.Sphere 2 × unitInterval
def plots : Plots Cylinder := pair (ambient Subtype.val) (ambient Subtype.val)

theorem cylinder (p : Cylinder) :
    Extends plots p ↔ ¬ (p.2 = 0 ∨ p.2 = 1) := by
  constructor
  · intro a
    let t : H → unitInterval := fun x =>
      ⟨min (x.val 0) 1,le_min x.property zero_le_one,min_le_right _ _⟩
    have near : ∀ᶠ x in 𝓝 o, (t x).val = x.val 0 := by
      filter_upwards [((continuous_apply (0 : Fin 1)).comp
        (continuous_subtype_val (p := fun x => x ∈ H))).continuousAt.eventually
          (gt_mem_nhds (show o.val 0 < 1 from zero_lt_one))] with x hx
      exact min_eq_left (le_of_lt hx)
    have d : ContDiff ℝ ∞ (fun x : Line => x 0) := contDiff_apply ℝ _ _
    have c : ambient Subtype.val H (fun _ => p.1) o :=
      ⟨univ,isOpen_univ,mem_univ _,fun _ => p.1.val,contDiffOn_const,.rfl⟩
    rintro (h|h)
    · obtain ⟨g,⟨_,b⟩,eg⟩ := a (fun x => (p.1,t x)) (Prod.ext rfl (by
        rw [h]; exact Subtype.ext near.self_of_nhds)) ⟨c,univ,isOpen_univ,
        mem_univ _,_,d.contDiffOn,near.mono fun _ hx => hx.symm⟩
      apply obstruction (fun x => (g x).2.val) b (fun x => (g x).2.property.1)
      filter_upwards [near,eg] with x hx ex
      exact (congrArg (fun y : Cylinder => y.2.val) ex).trans hx
    · let s : H → unitInterval := fun x =>
        ⟨1 - (t x).val,sub_nonneg.mpr (t x).property.2,sub_le_self _ (t x).property.1⟩
      obtain ⟨g,⟨_,U,u,m,F,D,e⟩,eg⟩ := a (fun x => (p.1,s x)) (Prod.ext rfl (by
        rw [h]; apply Subtype.ext; change 1 - (t o).val = 1
        rw [near.self_of_nhds]; exact sub_zero _)) ⟨c,univ,isOpen_univ,
        mem_univ _,fun x => 1 - x 0,(contDiff_const.sub d).contDiffOn,
        near.mono fun _ hx => congrArg (1 - ·) hx.symm⟩
      apply obstruction (fun x => 1 - (g x).2.val)
        ⟨U,u,m,fun x => 1 - F x,contDiffOn_const.sub D,e.mono fun _ hx => congrArg (1 - ·) hx⟩
        (fun x => sub_nonneg.mpr (g x).2.property.2)
      filter_upwards [near,eg] with x hx ex
      change 1 - ((g ∘ inc) x).2.val = _
      rw [ex]
      exact (sub_sub_cancel 1 (t x).val).trans hx
  · intro h f fo hf
    obtain ⟨g,b,e⟩ := sphereExtends p.1 _ (congrArg Prod.fst fo) hf.1
    have m : (f o).2.val ∈ interior (Icc (0:ℝ) 1) := by
      rw [fo,interior_Icc]
      exact ⟨lt_of_le_of_ne p.2.property.1 (fun k => h (.inl (Subtype.ext k.symm))),
        lt_of_le_of_ne p.2.property.2 (fun k => h (.inr (Subtype.ext k)))⟩
    obtain ⟨k,d,r⟩ := localLift (f := Prod.snd ∘ f) hf.2 m
    refine ⟨fun x => (g x,k x),⟨b,d⟩,?_⟩
    filter_upwards [e,r] with x hx hy
    exact Prod.ext hx hy

theorem boundary_iff {T : Body.{u} 2} (e : Cylinder ≃ₜ T.X)
    (h : ∀ p, matchesAt plots (charts T.smooth) e p) (p : Cylinder) :
    e p ∈ boundary T.smooth ↔ p.2 = 0 ∨ p.2 = 1 :=
  not_iff_not.mp ((surface T _).symm.trans ((transport e h p).symm.trans (cylinder p)))

theorem annuli_of_matches {T : Body.{u} 2} (e : Cylinder ≃ₜ T.X)
    (h : ∀ p, matchesAt plots (charts T.smooth) e p) : Annuli T 1 :=
  ⟨(Homeomorph.uniqueProd (Fin 1) Cylinder).trans e,fun _ => h,fun _ => boundary_iff e h⟩

abbrev RingRegion := {v : V 2 // 1 ≤ ‖v‖ ∧ ‖v‖ ≤ 2}

def radial (x : Cylinder) : RingRegion :=
  ⟨(1 + x.2.val) • x.1.val,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (add_nonneg zero_le_one x.2.property.1),
      x.1.property,mul_one]
    constructor <;> linarith [x.2.property.1,x.2.property.2]⟩

theorem radius (x : Cylinder) : ‖(radial x).val‖ = 1 + x.2.val := by
  simp [radial,norm_smul,x.1.property,abs_of_nonneg (add_nonneg zero_le_one x.2.property.1)]

theorem positive (v : RingRegion) : ‖v.val‖ ≠ 0 :=
  (lt_of_lt_of_le zero_lt_one v.property.1).ne'

def polar : Cylinder ≃ₜ RingRegion where
  toFun := radial
  invFun v := (⟨‖v.val‖⁻¹ • v.val,by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (positive v)]⟩,
    ⟨‖v.val‖ - 1,sub_nonneg.mpr v.property.1,by linarith [v.property.2]⟩)
  left_inv x := by
    apply Prod.ext <;> apply Subtype.ext
    · change ‖(radial x).val‖⁻¹ • ((1 + x.2.val) • x.1.val) = x.1.val
      rw [radius,inv_smul_smul₀ (by linarith [x.2.property.1] : 1 + x.2.val ≠ 0)]
    · change ‖(radial x).val‖ - 1 = x.2.val
      rw [radius,add_sub_cancel_left]
  right_inv v := by
    apply Subtype.ext
    change (1 + (‖v.val‖ - 1)) • (‖v.val‖⁻¹ • v.val) = v.val
    rw [add_sub_cancel,smul_inv_smul₀ (positive v)]
  continuous_toFun := ((continuous_const.add continuous_snd.subtype_val).smul
    continuous_fst.subtype_val).subtype_mk _
  continuous_invFun := by
    have c : Continuous (fun v : RingRegion => v.val) := continuous_subtype_val
    exact (((c.norm.inv₀ positive).smul c).subtype_mk _).prodMk
      ((c.norm.sub continuous_const).subtype_mk _)

theorem polarPlots (p : Cylinder) : matchesAt plots (ambient Subtype.val) polar p := by
  intro d s f x _
  constructor
  · rintro ⟨⟨U,u,m,F,D,e⟩,W,w,n,G,B,r⟩
    refine ⟨U ∩ W,u.inter w,⟨m,n⟩,fun v => (1 + G v) • F v,
      (contDiffOn_const.add (B.mono inter_subset_right)).smul (D.mono inter_subset_left),?_⟩
    filter_upwards [e,r] with y hy ry
    exact congrArg₂ (fun a b => (1 + b) • a) hy ry
  · rintro ⟨U,u,m,F,D,e⟩
    let W := U ∩ F ⁻¹' ({0}ᶜ : Set (V 2))
    have w : IsOpen W := D.continuousOn.isOpen_inter_preimage u isClosed_singleton.isOpen_compl
    have n : x.val ∈ W := ⟨m,show F x.val ≠ 0 from
      e.eq_of_nhds.symm ▸ norm_ne_zero_iff.mp (positive (polar (f x)))⟩
    have B : ContDiffOn ℝ ∞ F W := D.mono inter_subset_left
    have N : ∀ y ∈ W, F y ≠ 0 := fun _ h => h.2
    have A := B.norm ℝ N
    refine ⟨⟨W,w,n,fun y => ‖F y‖⁻¹ • F y,
      (A.inv fun y h => norm_ne_zero_iff.mpr (N y h)).smul B,?_⟩,
      W,w,n,fun y => ‖F y‖ - 1,A.sub contDiffOn_const,?_⟩
    · filter_upwards [e] with y hy
      exact (congrArg (fun v : V 2 => ‖v‖⁻¹ • v) hy).trans
        (congrArg (fun q : Cylinder => q.1.val) (polar.symm_apply_apply (f y)))
    · filter_upwards [e] with y hy
      exact (congrArg (fun v : V 2 => ‖v‖ - 1) hy).trans
        (congrArg (fun q : Cylinder => q.2.val) (polar.symm_apply_apply (f y)))

theorem annuli_of_ring {T : Body.{u} 2} (e : RingRegion ≃ₜ T.X)
    (h : ∀ p, matchesAt (ambient Subtype.val) (charts T.smooth) e p) : Annuli T 1 := by
  apply annuli_of_matches (polar.trans e)
  intro p d s f x hx
  exact (polarPlots p d s f x hx).trans (h _ d s (polar ∘ f) x rfl)

/-- Local smooth extension in ambient coordinates, on a single open set for all orders. -/
def ExtendsIn {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : X → E) (j : X → F) (p : X) : Prop :=
  ∃ U : Set E, IsOpen U ∧ i p ∈ U ∧ ∃ G : E → F, ContDiffOn ℝ ∞ G U ∧
    (G ∘ i) =ᶠ[𝓝 p] j

theorem applyExtension {X : Type u} [TopologicalSpace X]
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {i : X → E} {j : X → F}
    {d : ℕ} {s : Set (ModelData.Euclidean d)} {f : s → X} {x : s}
    (h : ExtendsIn i j (f x)) (c : ContinuousAt f x) (a : ambient i s f x) :
    ambient j s f x := by
  obtain ⟨U,u,m,G,D,e⟩ := h
  obtain ⟨W,w,n,B,A,r⟩ := a
  have y : B x.val ∈ U := by rw [show B x.val = i (f x) from r.eq_of_nhds]; exact m
  refine ⟨W ∩ B ⁻¹' U,A.continuousOn.isOpen_inter_preimage w u,⟨n,y⟩,G ∘ B,
    D.comp (A.mono inter_subset_left) (fun _ hx => hx.2),?_⟩
  filter_upwards [c.eventually e,r] with z hz rz
  exact (congrArg G rz).trans hz

theorem annuli_of_local_coordinates {T : Body.{u} 2} (e : RingRegion ≃ₜ T.X)
    (h : ∀ p, ∃ c ∈ T.smooth.smoothStructure.val, e p ∈ c.source ∧
      ExtendsIn Subtype.val (fun v : RingRegion => (c (e v)).val) p ∧
      ExtendsIn (fun v : RingRegion => (c (e v)).val) Subtype.val p) : Annuli T 1 := by
  apply annuli_of_ring e
  intro p d s f x hx
  subst p
  obtain ⟨c,hc,m,a,b⟩ := h (f x)
  rw [testChart T.smooth hc s (e ∘ f) x m]
  constructor
  · intro q
    have cf : ContinuousAt f x := by
      obtain ⟨U,u,y,G,D,r⟩ := q
      exact IsInducing.subtypeVal.continuousAt_iff.mpr
        (((D.continuousOn.continuousAt (u.mem_nhds y)).comp continuousAt_subtype_val).congr r)
    exact ⟨e.continuous.continuousAt.comp cf,by have t := applyExtension a cf q; exact t⟩
  · rintro ⟨cf,q⟩
    exact applyExtension b (e.isEmbedding.isInducing.continuousAt_iff.mpr cf) q

end JointTopology.Bands.Annulus

namespace JointTopology.Bands.Annulus
open HandleData SmoothManifolds ModelData Set Filter Topology DGlue
universe u

/-- A partial homeomorphism of planar subsets carries ambient interior to
ambient interior. Both ambient spaces may use different norms. -/
theorem interior_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (a : V 2 ≃ₜ X) (b : V 2 ≃ₜ Y) {s : Set X} {t : Set Y}
    (c : OpenPartialHomeomorph s t) {p : s} (hp : p ∈ c.source)
    (hi : p.val ∈ interior s) : (c p).val ∈ interior t := by
  obtain ⟨U,u,hu⟩ := isOpen_induced_iff.mp c.open_source
  let W := a ⁻¹' (interior s ∩ U)
  have o : IsOpen W := (isOpen_interior.inter u).preimage a.continuous
  let i : W → s := fun x => ⟨a x.val,interior_subset x.property.1⟩
  have ci : Continuous i := (a.continuous.comp continuous_subtype_val).subtype_mk _
  have m (x : W) : i x ∈ c.source := by rw [← hu]; exact x.property.2
  let f : W → V 2 := fun x => b.symm (c (i x)).val
  have cf : Continuous f := b.symm.continuous.comp (continuous_subtype_val.comp
    (c.continuousOn.comp_continuous ci m))
  have inj : Function.Injective f := by
    intro x y e
    have k := c.injOn (m x) (m y) (Subtype.ext (b.symm.injective e))
    exact Subtype.ext (a.injective (congrArg Subtype.val k))
  have op := (P202.InvarianceDomain.invarianceDomain 2 (by decide) W o f cf inj).2.1
  refine mem_interior.mpr ⟨b '' range f,?_,b.isOpenMap _ op,?_⟩
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact (b.apply_symm_apply (c (i x)).val).symm ▸ (c (i x)).property
  · have h : p.val ∈ U := by rw [← hu] at hp; exact hp
    let x : W := ⟨a.symm p.val,by simp [W,hi,h]⟩
    have k : i x = p := Subtype.ext (a.apply_symm_apply _)
    exact ⟨f x,mem_range_self _,(b.apply_symm_apply _).trans (congrArg (fun v => (c v).val) k)⟩

def region : Set (V 2) := {v | 1 ≤ ‖v‖ ∧ ‖v‖ ≤ 2}

theorem region_interior : interior region = {v : V 2 | 1 < ‖v‖ ∧ ‖v‖ < 2} := by
  have h : region = (Metric.ball (0 : V 2) 1)ᶜ ∩ Metric.closedBall 0 2 := by
    ext v
    simp [region,Metric.mem_ball,Metric.mem_closedBall]
  rw [h,interior_inter,interior_compl,closure_ball _ (by norm_num : (1:ℝ) ≠ 0),
    interior_closedBall _ (by norm_num : (2:ℝ) ≠ 0)]
  ext v
  simp [Metric.mem_ball,Metric.mem_closedBall]

theorem topological_boundary {T : Body.{u} 2} (e : Cylinder ≃ₜ T.X) (p : Cylinder) :
    e p ∈ boundary T.smooth ↔ p.2 = 0 ∨ p.2 = 1 := by
  obtain ⟨c,hp,_,mark,_⟩ := standard T.smooth (e p)
  let d : OpenPartialHomeomorph region (ModelData.ModelSpace 2 .halfSpace) :=
    (polar.symm.trans e).toOpenPartialHomeomorph.trans c
  have eq : d (polar p) = c (e p) := by
    change c (e (polar.symm (polar p))) = _
    rw [polar.symm_apply_apply]
  have m : polar p ∈ d.source := by
    refine ⟨mem_univ _,?_⟩
    change e (polar.symm (polar p)) ∈ c.source
    rwa [polar.symm_apply_apply]
  let b : V 2 ≃ₜ ModelData.Euclidean 2 := PiLp.homeomorph 2 _
  have I : (polar p).val ∈ interior region ↔ (d (polar p)).val ∈
      interior (ModelData.modelSet 2 .halfSpace) := by
    refine ⟨interior_map (.refl _) b d m,fun h => ?_⟩
    have k := interior_map b (.refl _) d.symm (d.map_source m) h
    rwa [d.left_inv m] at k
  rw [mark _ hp,mem_modelFace_iff_not_mem_interior,← eq,← I,region_interior]
  change ¬ (1 < ‖(radial p).val‖ ∧ ‖(radial p).val‖ < 2) ↔ _
  rw [radius]
  constructor
  · intro h
    by_cases l : p.2.val = 0
    · exact Or.inl (Subtype.ext l)
    · exact Or.inr (Subtype.ext (show p.2.val = 1 by
        by_contra r
        exact h ⟨by linarith [lt_of_le_of_ne p.2.property.1 (Ne.symm l)],by linarith [lt_of_le_of_ne p.2.property.2 r]⟩))
  · rintro (h|h) <;> rw [h] <;> norm_num

open Cap.Polar

def unitCircle : U ≃ₜ HandleData.Sphere 2 where
  toFun z := ⟨plane z,(plane.norm_map _).trans z.norm_coe⟩
  invFun v := ⟨plane.symm v.val,by
    change dist (plane.symm v.val) 0 = 1
    rw [dist_zero_right,plane.symm.norm_map,v.property]⟩
  left_inv z := Subtype.ext (plane.symm_apply_apply z.val)
  right_inv v := Subtype.ext (plane.apply_symm_apply v.val)
  continuous_toFun := (plane.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact plane.symm.continuous.comp continuous_subtype_val

variable {T : Body.{u} 2}

def side (e : Cylinder ≃ₜ T.X) (t : unitInterval) : Set (boundary T.smooth) :=
  {y | (e.symm y.val).2 = t}

theorem side_properties (e : Cylinder ≃ₜ T.X) {t : unitInterval} (ht : t = 0 ∨ t = 1) :
    IsOpen (side e t) ∧ IsConnected (side e t) ∧ IsCompact (side e t) := by
  let f : boundary T.smooth → unitInterval := fun y => (e.symm y.val).2
  have cf : Continuous f := (e.symm.continuous.comp continuous_subtype_val).snd
  have values (y : boundary T.smooth) : f y = 0 ∨ f y = 1 :=
    (topological_boundary e (e.symm y.val)).mp (by rw [e.apply_symm_apply]; exact y.property)
  have op : IsOpen (side e t) := by
    rcases ht with rfl|rfl
    · have eq : side e 0 = (f ⁻¹' {1})ᶜ := by
        ext y
        change f y = 0 ↔ f y ≠ 1
        rcases values y with h|h <;> simp [h]
      rw [eq]
      exact (isClosed_singleton.preimage cf).isOpen_compl
    · have eq : side e 1 = (f ⁻¹' {0})ᶜ := by
        ext y
        change f y = 1 ↔ f y ≠ 0
        rcases values y with h|h <;> simp [h]
      rw [eq]
      exact (isClosed_singleton.preimage cf).isOpen_compl
  let g : U → boundary T.smooth := fun z =>
    ⟨e (unitCircle z,t),(topological_boundary e _).mpr ht⟩
  have cg : Continuous g :=
    (e.continuous.comp (unitCircle.continuous.prodMk continuous_const)).subtype_mk _
  have eq : side e t = range g := by
    ext y
    constructor
    · intro hy
      refine ⟨unitCircle.symm (e.symm y.val).1,Subtype.ext ?_⟩
      change e (unitCircle (unitCircle.symm _),t) = y.val
      rw [unitCircle.apply_symm_apply,← show (e.symm y.val).2 = t from hy,Prod.mk.eta,
        e.apply_symm_apply]
    · rintro ⟨z,rfl⟩
      change (e.symm (e (unitCircle z,t))).2 = t
      rw [e.symm_apply_apply]
  exact ⟨op,eq.symm ▸ isConnected_range cg,eq.symm ▸ isCompact_range cg⟩

abbrev Strip := HandleData.Sphere 2 × Ico (0 : ℝ) 1

def endpoint (b : Bool) : unitInterval := if b then 1 else 0

theorem endpoint_cases (b : Bool) : endpoint b = 0 ∨ endpoint b = 1 := by
  cases b <;> simp [endpoint]

/-- Smooth parametrizations at the two ends. The angular coordinates are free. -/
structure EndCollars (e : Cylinder ≃ₜ T.X) where
  j : Bool → Strip → T.X
  product : ∀ b, openProduct (pair (ambient Subtype.val) (ambient Subtype.val))
    (charts T.smooth) (j b)
  inward : ∀ b x, j b x ∈ boundary T.smooth ↔ x.2.val = 0
  base : ∀ b, range (fun z => j b (z,⟨0,le_rfl,zero_lt_one⟩)) =
    range (fun z => e (z,endpoint b))
  separate : Disjoint (range (j false)) (range (j true))

theorem smooth_ends (e : Cylinder ≃ₜ T.X) : Nonempty (EndCollars e) := by
  obtain ⟨B,_,J,hJ⟩ := DCollar.full T
  let s := fun b => side e (endpoint b)
  have props := fun b => side_properties e (endpoint_cases b)
  choose w hw using fun b => Cap.Rims.component B (s b)
    (props b).1 (props b).2.1 (props b).2.2
  let a : Bool → HandleData.Sphere 2 → boundary T.smooth := fun b z => (w b (unitCircle.symm z)).val
  have emb (b : Bool) : IsOpenEmbedding (a b) :=
    (props b).1.isOpenEmbedding_subtypeVal.comp (unitCircle.symm.trans (w b)).isOpenEmbedding
  have mt (b : Bool) (p : HandleData.Sphere 2) : matchesAt (ambient Subtype.val) (charts B) (a b) p := by
    intro d S f x _
    refine Iff.trans ?_ (hw b _ d S (unitCircle.symm ∘ f) x rfl)
    have eq : (fun z : U => plane z) ∘ (unitCircle.symm ∘ f) = Subtype.val ∘ f :=
      funext fun y => plane.apply_symm_apply (f y).val
    simp only [ambient]
    rw [eq]
  let τ : Ico (0:ℝ) 1 ≃ₜ Ico (0:ℝ) J.width := Homeomorph.setCongr (by rw [hJ])
  let k := fun b => Prod.map (a b) τ
  let j := fun b => J.j ∘ k b
  refine ⟨⟨j,fun b => ⟨J.product.1.comp ((emb b).prodMap τ.isOpenEmbedding),?_⟩,?_,?_,?_⟩⟩
  · intro p d S f x _
    exact (and_congr (mt b _ d S (Prod.fst ∘ f) x rfl) Iff.rfl).trans
      (J.product.2 _ d S (k b ∘ f) x rfl)
  · exact fun b x => J.inward (k b x)
  · intro b
    have base (z : HandleData.Sphere 2) : j b (z,⟨0,le_rfl,zero_lt_one⟩) = (a b z).val :=
      J.base (a b z)
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      change j b (z,⟨0,le_rfl,zero_lt_one⟩) ∈ _
      rw [base]
      have h : (e.symm (a b z).val).2 = endpoint b := (w b (unitCircle.symm z)).property
      exact ⟨(e.symm (a b z).val).1,by rw [← h]; exact e.apply_symm_apply _⟩
    · rintro ⟨z,rfl⟩
      let y : boundary T.smooth := ⟨e (z,endpoint b),(topological_boundary e _).mpr
        (endpoint_cases b)⟩
      have hy : y ∈ s b := by
        change (e.symm (e (z,endpoint b))).2 = endpoint b
        rw [e.symm_apply_apply]
      obtain ⟨q,hq⟩ := (unitCircle.symm.trans (w b)).surjective ⟨y,hy⟩
      exact ⟨q,(base q).trans (congrArg (fun r : s b => r.val.val) hq)⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,h⟩
    have E : a true y.1 = a false x.1 := congrArg Prod.fst (J.product.1.injective h)
    have L : (e.symm (a false x.1).val).2 = 0 := (w false (unitCircle.symm x.1)).property
    have R : (e.symm (a true y.1).val).2 = 1 := (w true (unitCircle.symm y.1)).property
    rw [E,L] at R
    exact zero_ne_one R

namespace Compression
abbrev I := Ico (0:ℝ) 1
abbrev K := Icc (0:ℝ) (1/4)
def start : I := ⟨0,le_rfl,zero_lt_one⟩
def stop : K := ⟨1/4,by norm_num,le_rfl⟩
def includeTime (x : K) : I := ⟨x.val,x.property.1,by linarith [x.property.2]⟩

def shift (x : I) : I :=
  ⟨max x.val (x.val/2+1/4),le_trans x.property.1 (le_max_left _ _),
    max_lt x.property.2 (by linarith [x.property.2])⟩

theorem shift_mono : StrictMono shift := by
  intro x y h
  change x.val < y.val at h
  change max x.val (x.val/2+1/4) < max y.val (y.val/2+1/4)
  exact max_lt (lt_max_of_lt_left h) (lt_max_of_lt_right (by linarith))

theorem shift_cover (t : I) : (∃ s, shift s = t) ∨ (∃ u, includeTime u = t) := by
  by_cases h : t.val ≤ 1/4
  · exact Or.inr ⟨⟨t.val,t.property.1,h⟩,rfl⟩
  left
  by_cases a : t.val ≤ 1/2
  · refine ⟨⟨2*t.val-1/2,by linarith,by linarith⟩,Subtype.ext ?_⟩
    change max (2*t.val-1/2) ((2*t.val-1/2)/2+1/4) = t.val
    rw [max_eq_right (by linarith : 2*t.val-1/2 ≤ (2*t.val-1/2)/2+1/4)]
    ring
  · exact ⟨t,Subtype.ext (max_eq_left (by linarith : t.val/2+1/4 ≤ t.val))⟩

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [CompactSpace A] [T2Space X] {j : A × I → X}

theorem compress (h : IsOpenEmbedding j) :
    ∃ f : X → X, Continuous f ∧ Function.Injective f ∧
      (∀ a t, f (j (a,t)) = j (a,shift t)) ∧ ∀ x ∉ range j, f x = x := by
  classical
  let k : A × I → A × I := Prod.map id shift
  have ck : Continuous k := by
    have c : Continuous shift := by unfold shift; fun_prop
    exact continuous_id.prodMap c
  have ik : Function.Injective k := by
    intro x y e
    have l := congrArg Prod.fst e
    exact Prod.ext l (shift_mono.injective (congrArg Prod.snd e))
  let f : X → X := fun x => if hx : x ∈ range j then j (k hx.choose) else x
  have onJ (p : A × I) : f (j p) = j (k p) := by
    have m := mem_range_self (f := j) p
    simp only [f,dite_eq_left m]
    rw [h.injective m.choose_spec]
  have off (x : X) (m : x ∉ range j) : f x = x := by unfold f; rw [dite_eq_right m]
  refine ⟨f,?_,?_,fun a t => onJ (a,t),off⟩
  · let L := Icc (0:ℝ) (1/2)
    let i : L → I := fun t => ⟨t.val,t.property.1,by linarith [t.property.2]⟩
    have ci : Continuous i := continuous_subtype_val.subtype_mk _
    have cl : IsClosed (range (j ∘ Prod.map (id : A → A) i)) :=
      (isCompact_range (h.continuous.comp (continuous_id.prodMap ci))).isClosed
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ range j
    · obtain ⟨p,rfl⟩ := hx
      apply h.continuousAt_iff.mp
      rw [show f ∘ j = j ∘ k from funext onJ]
      exact (h.continuous.comp ck).continuousAt
    have m : x ∈ (range (j ∘ Prod.map (id : A → A) i))ᶜ := by
      rintro ⟨p,rfl⟩
      exact hx ⟨_,rfl⟩
    apply (continuousAt_id (x := x)).congr
    filter_upwards [cl.isOpen_compl.eventually_mem m] with y hy
    by_cases e : y ∈ range j
    · obtain ⟨⟨a,t⟩,rfl⟩ := e
      have l : ¬t.val ≤ 1/2 := fun ht => hy ⟨(a,⟨t.val,t.property.1,ht⟩),rfl⟩
      have E : shift t = t := Subtype.ext (max_eq_left (by linarith : t.val/2+1/4 ≤ t.val))
      exact (show f (j (a,t)) = j (a,t) by
        rw [onJ]; exact congrArg j (Prod.ext rfl E)).symm
    · exact (off y e).symm
  · intro x y eq
    by_cases a : x ∈ range j
    · obtain ⟨p,rfl⟩ := a
      rw [onJ] at eq
      by_cases b : y ∈ range j
      · obtain ⟨q,rfl⟩ := b
        rw [onJ] at eq
        exact congrArg j (ik (h.injective eq))
      · rw [off y b] at eq
        exact (b ⟨_,eq⟩).elim
    · rw [off x a] at eq
      by_cases b : y ∈ range j
      · obtain ⟨q,rfl⟩ := b
        rw [onJ] at eq
        exact (a ⟨_,eq.symm⟩).elim
      · rwa [off y b] at eq

end Compression


namespace Compression
variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [CompactSpace A] [T2Space X] {j : A × I → X}

/-- The compressed copy of X and a closed strip overlap just at the seam. -/
theorem present (h : IsOpenEmbedding j) :
    ∃ q : X ⊕ A × K → X, Continuous q ∧ Function.Surjective q ∧
      Function.Injective (q ∘ Sum.inl) ∧ Function.Injective (q ∘ Sum.inr) ∧
      (∀ x p, q (.inl x) = q (.inr p) ↔ x = j (p.1,start) ∧ p.2 = stop) ∧
      ∀ p, q (.inr p) = j (p.1,includeTime p.2) := by
  obtain ⟨f,cf,inj,onJ,off⟩ := compress h
  let g := j ∘ Prod.map (id : A → A) includeTime
  have ci : Continuous includeTime := continuous_subtype_val.subtype_mk _
  have cg : Continuous g := h.continuous.comp (continuous_id.prodMap ci)
  have top (a : A) : f (j (a,start)) = g (a,stop) := by
    rw [onJ]
    apply congrArg j
    exact Prod.ext rfl (Subtype.ext (by norm_num [shift,start,includeTime,stop]))
  refine ⟨Sum.elim f g,continuous_sum_dom.mpr ⟨cf,cg⟩,?_,inj,?_,?_,fun _ => rfl⟩
  · intro x
    by_cases m : x ∈ range j
    · obtain ⟨⟨a,t⟩,rfl⟩ := m
      rcases shift_cover t with ⟨s,rfl⟩|⟨s,rfl⟩
      · exact ⟨.inl (j (a,s)),onJ a s⟩
      · exact ⟨.inr (a,s),rfl⟩
    · exact ⟨.inl x,off x m⟩
  · intro p r e
    have eq : (p.1,includeTime p.2) = (r.1,includeTime r.2) := h.injective e
    have a := congrArg Prod.fst eq
    have b := congrArg Prod.snd eq
    have v := congrArg Subtype.val b
    exact Prod.ext a (Subtype.ext v)
  · rintro x ⟨a,t⟩
    change f x = g (a,t) ↔ x = j (a,start) ∧ t = stop
    constructor
    · intro e
      have m : x ∈ range j := by
        by_contra r
        rw [off x r] at e
        exact r ⟨_,e.symm⟩
      obtain ⟨⟨b,s⟩,rfl⟩ := m
      rw [onJ] at e
      have k : (b,shift s) = (a,includeTime t) := h.injective e
      have eq : max s.val (s.val/2+1/4) = t.val := congrArg (fun u : A × I => u.2.val) k
      have ht : t = stop := Subtype.ext (le_antisymm t.property.2 (show 1/4 ≤ t.val by
        linarith [le_max_right s.val (s.val/2+1/4),s.property.1]))
      subst t
      exact ⟨inj ((onJ b s).trans (e.trans (top a).symm)),rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact top a

theorem compare [CompactSpace X] {k : A × I → X} (h : IsOpenEmbedding j)
    (g : IsOpenEmbedding k) (base : ∀ a, j (a,start) = k (a,start)) :
    ∃ e : X ≃ₜ X, ∀ a t, e (j (a,includeTime t)) = k (a,includeTime t) := by
  obtain ⟨p,cp,sp,lp,rp,mp,ep⟩ := present h
  obtain ⟨q,cq,sq,lq,rq,mq,eq⟩ := present g
  have same (x y) : p x = p y ↔ q x = q y := by
    cases x with
    | inl x =>
      cases y with
      | inl y => exact lp.eq_iff.trans lq.eq_iff.symm
      | inr y => rw [mp,mq,base]
    | inr x =>
      cases y with
      | inl y => rw [eq_comm,mp,eq_comm (a := q _),mq,base]
      | inr y => exact rp.eq_iff.trans rq.eq_iff.symm
  choose r hr using (show ∀ y, ∃ x, p x = y from sp)
  let f := q ∘ r
  have fp : f ∘ p = q := funext fun x => (same _ _).mp (hr _)
  have cf : Continuous f := (cp.isClosedMap.isQuotientMap cp sp).continuous_iff.mpr
    (fp.symm ▸ cq)
  have bf : Function.Bijective f := by
    refine ⟨fun x y e => (hr x).symm.trans (((same _ _).mpr e).trans (hr y)),?_⟩
    intro y
    obtain ⟨x,rfl⟩ := sq y
    exact ⟨p x,congrFun fp x⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bf) cf,fun a t => ?_⟩
  change f _ = _
  exact (congrArg f (ep (a,t)).symm).trans ((congrFun fp _).trans (eq (a,t)))

end Compression

open Compression

abbrev SOne := HandleData.Sphere 2

theorem both {X : Type u} [TopologicalSpace X] (j : Bool → Strip → X)
    (op : ∀ b, IsOpenEmbedding (j b)) (sep : Disjoint (range (j false)) (range (j true))) :
    IsOpenEmbedding (fun x : (Bool × SOne) × I => j x.1.1 (x.1.2,x.2)) := by
  let k : Bool × Strip → X := fun x => j x.1 x.2
  have hk : IsOpenEmbedding k := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · exact continuous_prod_of_discrete_left.mpr fun b => (op b).continuous
    · rintro ⟨b,x⟩ ⟨c,y⟩ e
      change j b x = j c y at e
      by_cases h : b = c
      · subst c; exact congrArg (Prod.mk b) ((op b).injective e)
      · cases b <;> cases c
        · contradiction
        · exact (Set.disjoint_left.mp sep (mem_range_self x) ⟨y,e.symm⟩).elim
        · exact (Set.disjoint_left.mp sep ⟨y,e.symm⟩ (mem_range_self x)).elim
        · contradiction
    · intro s hs
      have eq : k '' s = ⋃ b, j b '' (Prod.mk b ⁻¹' s) := by
        ext z
        simp [k]
      rw [eq]
      exact isOpen_iUnion fun b => (op b).isOpenMap _
        (hs.preimage (continuous_const.prodMk continuous_id))
  exact hk.comp (Homeomorph.prodAssoc Bool SOne I).isOpenEmbedding

def halfTime (t : I) : unitInterval :=
  ⟨t.val/2,by linarith [t.property.1],by linarith [t.property.2]⟩

theorem half_open : IsOpenEmbedding halfTime := by
  let s : Set unitInterval := {x | x.val < 1/2}
  have hs : IsOpen s := isOpen_lt continuous_subtype_val continuous_const
  let w : I ≃ₜ s := {
    toFun := fun t => ⟨halfTime t,show t.val/2 < 1/2 by linarith [t.property.2]⟩
    invFun := fun t => ⟨2*t.val.val,by linarith [t.val.property.1],
      by linarith [show t.val.val < 1/2 from t.property]⟩
    left_inv := fun t => Subtype.ext (by change 2*(t.val/2) = t.val; ring)
    right_inv := fun t => Subtype.ext (Subtype.ext (by change 2*t.val.val/2 = t.val.val; ring))
    continuous_toFun := by unfold halfTime; fun_prop
    continuous_invFun := by fun_prop }
  exact hs.isOpenEmbedding_subtypeVal.comp w.isOpenEmbedding

def clock (b : Bool) : I → unitInterval :=
  if b then unitInterval.symm ∘ halfTime else halfTime

theorem clock_open (b : Bool) : IsOpenEmbedding (clock b) := by
  cases b
  · exact half_open
  · exact unitInterval.symmHomeomorph.isOpenEmbedding.comp half_open

theorem clock_start (b : Bool) : clock b start = endpoint b := by
  cases b <;> apply Subtype.ext <;> norm_num [clock,halfTime,endpoint,start,unitInterval.coe_symm_eq]

theorem clock_sep (x y : I) : clock false x ≠ clock true y := by
  intro h
  have e : x.val/2 = 1 - y.val/2 := congrArg Subtype.val h
  linarith [x.property.2,y.property.2]

theorem angleHomeo (e : Cylinder ≃ₜ T.X) (C : EndCollars e) (b : Bool) :
    ∃ a : SOne ≃ₜ SOne, ∀ z, e (a z,endpoint b) = C.j b (z,start) := by
  have : CompactSpace SOne := unitCircle.compactSpace
  let a : SOne → SOne := fun z => (e.symm (C.j b (z,start))).1
  have ca : Continuous a :=
    (e.symm.continuous.comp ((C.product b).1.continuous.comp
      (continuous_id.prodMk continuous_const))).fst
  have ha (z : SOne) : e (a z,endpoint b) = C.j b (z,start) := by
    have m : C.j b (z,start) ∈ range (fun z => e (z,endpoint b)) := by
      rw [← C.base b]; exact ⟨z,rfl⟩
    obtain ⟨w,hw⟩ := m
    change e (w,endpoint b) = _ at hw
    unfold a
    rw [← hw,e.symm_apply_apply]
  have ba : Function.Bijective a := by
    constructor
    · intro x y h
      have r := (C.product b).1.injective
        ((ha x).symm.trans ((congrArg (fun z => e (z,endpoint b)) h).trans (ha y)))
      exact congrArg Prod.fst r
    · intro y
      have m : e (y,endpoint b) ∈ range (fun z => C.j b (z,start)) := by
        unfold start; rw [C.base b]; exact ⟨y,rfl⟩
      obtain ⟨x,hx⟩ := m
      exact ⟨x,congrArg Prod.fst (e.injective ((ha x).trans hx))⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective a ba) ca,ha⟩

theorem straighten (e : Cylinder ≃ₜ T.X) (C : EndCollars e) :
    ∃ (d : Cylinder ≃ₜ T.X) (a : Bool → SOne ≃ₜ SOne), ∀ b z t,
      d (a b z,clock b (includeTime t)) = C.j b (z,includeTime t) := by
  have : CompactSpace SOne := unitCircle.compactSpace
  have : CompactSpace T.X := e.compactSpace
  have := T.smooth.topologicalManifold.hausdorff
  choose a ha using angleHomeo e C
  let j := fun b => e ∘ Prod.map (a b) (clock b)
  have op (b : Bool) : IsOpenEmbedding (j b) :=
    e.isOpenEmbedding.comp ((a b).isOpenEmbedding.prodMap (clock_open b))
  have sep : Disjoint (range (j false)) (range (j true)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    exact clock_sep x.2 y.2 (congrArg Prod.snd (e.injective hy.symm))
  obtain ⟨f,hf⟩ := Compression.compare (both j op sep)
    (both C.j (fun b => (C.product b).1) C.separate) (by
      rintro ⟨b,z⟩
      change e (a b z,clock b start) = _
      rw [clock_start]; exact ha b z)
  exact ⟨e.trans f,a,fun b z t => hf (b,z) t⟩


namespace Angular
open Cap
local instance : Fact (0 < period) := ⟨Real.two_pi_pos⟩
abbrev Cc := Cap.Circle

theorem lift_injective (a : Cc ≃ₜ Cc) :
    ∃ g : ℝ → ℝ, Continuous g ∧ Function.Injective g ∧
      ∀ x : ℝ, (g x : Cc) = a x := by
  let f : C(ℝ,Cc) := ⟨_,a.continuous.comp (AddCircle.continuous_mk' period)⟩
  let b : C(ℝ,Cc) := ⟨_,a.symm.continuous.comp (AddCircle.continuous_mk' period)⟩
  have cover := AddCircle.isCoveringMap_coe period
  obtain ⟨y,_,hy⟩ := AddCircle.eq_coe_Ico (f 0)
  obtain ⟨g,⟨g0,r⟩,_⟩ := cover.existsUnique_continuousMap_lifts f 0 y hy
  have eq (t : ℝ) : (g t : Cc) = a t := congrFun r t
  have z : ((0:ℝ) : Cc) = b (g 0) := by
    change _ = a.symm (g 0)
    rw [eq,a.symm_apply_apply]
  obtain ⟨k,⟨k0,s⟩,_⟩ := cover.existsUnique_continuousMap_lifts b (g 0) 0 z
  have ek (t : ℝ) : (k t : Cc) = a.symm t := congrFun s t
  have inv : (k ∘ g) = id := by
    apply cover.eq_of_comp_eq (k.continuous.comp g.continuous) continuous_id _ 0 k0
    ext1 t
    change (k (g t) : Cc) = t
    rw [ek,eq,a.symm_apply_apply]
  exact ⟨g,g.continuous,Function.LeftInverse.injective (g := ⇑k) (fun x => congrFun inv x),eq⟩

theorem degree_one {a : Cc ≃ₜ Cc} {g : ℝ → ℝ} (cg : Continuous g) (m : StrictMono g)
    (eq : ∀ x : ℝ, (g x : Cc) = a x) : ∀ x, g (x+period) = g x + period := by
  intro x
  have pos : 0 < period := Fact.out
  have xp := lt_add_of_pos_right x pos
  have yp := lt_add_of_pos_right (g x) pos
  have lo := m xp
  have proj : (g (x+period) : Cc) = g x := by rw [eq,eq,AddCircle.coe_add_period]
  apply le_antisymm
  · by_contra! h
    obtain ⟨z,hz,k⟩ := intermediate_value_Icc xp.le cg.continuousOn
      (show g x + period ∈ Icc (g x) (g (x+period)) from ⟨yp.le,h.le⟩)
    have l : z < x + period := m.lt_iff_lt.mp (by rwa [k])
    have u : (z : Cc) = x := a.injective (by rw [← eq,← eq,k,AddCircle.coe_add_period])
    have v := (AddCircle.coe_eq_coe_iff_of_mem_Ico ⟨hz.1,l⟩ ⟨le_rfl,xp⟩).mp u
    exact yp.ne ((congrArg g v).symm.trans k)
  · by_contra! h
    exact lo.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico ⟨le_rfl,yp⟩ ⟨lo.le,h⟩).mp proj.symm)

theorem blend_bijective (f : Cc → Cc) (g : ℝ → ℝ) (cg : Continuous g) (m : StrictMono g)
    (p : g period = g 0 + period) (eq : ∀ x : ℝ, f x = (g x : Cc)) :
    Function.Bijective f := by
  have h : 0 < period := Fact.out
  constructor
  · intro u v e
    obtain ⟨x,hx,rfl⟩ := AddCircle.eq_coe_Ico u
    obtain ⟨y,hy,rfl⟩ := AddCircle.eq_coe_Ico v
    have mem {z : ℝ} (w : z ∈ Ico 0 period) : g z ∈ Ico (g 0) (g 0 + period) :=
      ⟨m.monotone w.1,by rw [← p]; exact m w.2⟩
    rw [eq,eq] at e
    rw [m.injective ((AddCircle.coe_eq_coe_iff_of_mem_Ico (mem hx) (mem hy)).mp e)]
  · intro u
    let y := AddCircle.equivIco period (g 0) u
    obtain ⟨x,_,k⟩ := intermediate_value_Icc h.le cg.continuousOn
      (show y.val ∈ Icc (g 0) (g period) from ⟨y.property.1,by rw [p]; exact y.property.2.le⟩)
    exact ⟨x,by rw [eq,k]; exact AddCircle.coe_equivIco⟩

def PathTo {X : Type} [TopologicalSpace X] (a : X → X) : Prop :=
  ∃ F : unitInterval × X → X, Continuous F ∧
    (∀ s, Function.Bijective (fun x => F (s,x))) ∧ (∀ x, F (0,x) = x) ∧ ∀ x, F (1,x) = a x

theorem interpolate (a : Cc ≃ₜ Cc) {g : ℝ → ℝ} (cg : Continuous g) (m : StrictMono g)
    (eq : ∀ x : ℝ, (g x : Cc) = a x) : PathTo a := by
  have p := degree_one cg m eq
  have per : Function.Periodic (fun x => g x - x) period := by
    intro x
    dsimp
    rw [p]; ring
  let δ : Cc → ℝ := per.lift
  have cδ : Continuous δ :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples period)).continuous_iff.mpr
      (cg.sub continuous_id)
  let F := fun y : unitInterval × Cc => y.2 + (↑(y.1.val * δ y.2) : Cc)
  have cf : Continuous F := continuous_snd.add ((AddCircle.continuous_mk' period).comp
    (continuous_fst.subtype_val.mul (cδ.comp continuous_snd)))
  refine ⟨F,cf,?_,fun x => by simp [F],?_⟩
  · intro s
    let G := fun x => x + s.val * (g x - x)
    have M : StrictMono G := by
      intro x y h
      have A := m h
      unfold G
      nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr h.le),
        mul_nonneg s.property.1 (sub_nonneg.mpr A.le),
        mul_pos (sub_pos.mpr h) (sub_pos.mpr A)]
    apply blend_bijective _ G (by unfold G; fun_prop) M
    · have e : g period = g 0 + period := by simpa using p 0
      unfold G; rw [e]; ring
    · intro x
      unfold G
      rw [AddCircle.coe_add]; rfl
  · intro x
    obtain ⟨y,_,rfl⟩ := AddCircle.eq_coe_Ico x
    change (y : Cc) + (↑((1:ℝ) * (g y - y)) : Cc) = _
    rw [one_mul,AddCircle.coe_sub,add_sub_cancel,eq]

end Angular


namespace Angular
open Cap
local instance : Fact (0 < period) := ⟨Real.two_pi_pos⟩

def coord : Cc ≃ₜ SOne := AddCircle.homeomorphCircle'.trans unitCircle

def reflect : SOne ≃ₜ SOne := (coord.symm.trans (Homeomorph.neg Cc)).trans coord

theorem signedPath (e : SOne ≃ₜ SOne) :
    ∃ r : SOne ≃ₜ SOne, (r = Homeomorph.refl _ ∨ r = reflect) ∧ PathTo (e ∘ r) := by
  let a := (coord.trans e).trans coord.symm
  obtain ⟨g,c,i,p⟩ := lift_injective a
  have transport {r : SOne ≃ₜ SOne} {b : Cc ≃ₜ Cc}
      (eq : ∀ x, coord (b (coord.symm x)) = e (r x)) (h : PathTo b) : PathTo (e ∘ r) := by
    obtain ⟨F,cf,bf,f0,f1⟩ := h
    refine ⟨fun y => coord (F (y.1,coord.symm y.2)),
      coord.continuous.comp (cf.comp (continuous_fst.prodMk
        (coord.symm.continuous.comp continuous_snd))),
      fun s => coord.bijective.comp ((bf s).comp coord.symm.bijective),?_,?_⟩
    · intro x; dsimp only; rw [f0,coord.apply_symm_apply]
    · intro x; dsimp only; rw [f1]; exact eq x
  rcases c.strictMono_of_inj i with m|m
  · refine ⟨.refl _,Or.inl rfl,transport ?_ (interpolate a c m p)⟩
    intro x; simp [a]
  · let b := (Homeomorph.neg Cc).trans a
    have hp : PathTo b := by
      apply interpolate b (g := fun t => g (-t)) (c.comp continuous_neg)
        (fun _ _ h => m (neg_lt_neg h))
      intro x
      rw [p,AddCircle.coe_neg]; rfl
    refine ⟨reflect,Or.inr rfl,transport ?_ hp⟩
    intro x; simp [b,a,reflect]

theorem reflection_value (z : SOne) :
    (reflect z).val = plane (Complex.conjLIE (plane.symm z.val)) := by
  obtain ⟨x,rfl⟩ := coord.surjective z
  have h : reflect (coord x) = coord (-x) := by simp [reflect]
  rw [h]
  change plane (AddCircle.homeomorphCircle' (-x) : ℂ) =
    plane (Complex.conjLIE (plane.symm (plane (AddCircle.homeomorphCircle' x : ℂ))))
  rw [plane.symm_apply_apply]
  have k : AddCircle.homeomorphCircle' (-x) = (AddCircle.homeomorphCircle' x)⁻¹ :=
    Real.Angle.toCircle_neg x
  exact congrArg plane ((congrArg (fun y : U => y.val) k).trans
    (_root_.Circle.coe_inv_eq_conj _))

theorem reflection_plots {r : SOne ≃ₜ SOne} (h : r = Homeomorph.refl _ ∨ r = reflect)
    (z : SOne) : matchesAt (ambient Subtype.val) (ambient Subtype.val) r z := by
  rcases h with rfl|rfl
  · intro d s f x _; exact Iff.rfl
  have step {d : ℕ} {s : Set (ModelData.Euclidean d)} {f : s → SOne} {x : s}
      (a : ambient Subtype.val s f x) : ambient Subtype.val s (reflect ∘ f) x := by
    obtain ⟨V,v,m,F,D,e⟩ := a
    let L := plane ∘ Complex.conjLIE ∘ plane.symm
    refine ⟨V,v,m,L ∘ F, (plane.contDiff.comp
      (Complex.conjLIE.contDiff.comp plane.symm.contDiff)).comp_contDiffOn D,?_⟩
    exact e.mono fun y hy => (congrArg L hy).trans (reflection_value (f y)).symm
  intro d s f x _
  refine ⟨step,fun a => ?_⟩
  have e : reflect ∘ reflect ∘ f = f := by ext1 y; simp [reflect]
  have k := step a
  rwa [e] at k

def weight (t : unitInterval) : unitInterval :=
  ⟨max 0 (min 1 (2 - 4*t.val)),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem cw : Continuous weight := by unfold weight; fun_prop

theorem adjust (a : Bool → SOne ≃ₜ SOne) :
    ∃ (w : Cylinder ≃ₜ Cylinder) (r : Bool → SOne ≃ₜ SOne),
      (∀ b, r b = Homeomorph.refl _ ∨ r b = reflect) ∧
      ∀ b z t, w (z,clock b (includeTime t)) =
        (a b (r b z),clock b (includeTime t)) := by
  choose r hr ht using fun b => signedPath (a b)
  unfold PathTo at ht
  choose F cf bf f0 f1 using ht
  let k := fun p : Cylinder => F false (weight p.2,p.1)
  let l := fun p : Cylinder => F true (weight (unitInterval.symm p.2),k p)
  have ck : Continuous k := cf false |>.comp ((cw.comp continuous_snd).prodMk continuous_fst)
  have cl : Continuous l := (cf true).comp ((cw.comp
    (unitInterval.continuous_symm.comp continuous_snd)).prodMk ck)
  have bi (s : unitInterval) : Function.Bijective (fun z => l (z,s)) :=
    (bf true (weight (unitInterval.symm s))).comp (bf false (weight s))
  let w := fun p : Cylinder => (l p,p.2)
  have bw : Function.Bijective w := by
    constructor
    · rintro ⟨x,s⟩ ⟨y,t⟩ e
      have u : s = t := congrArg Prod.snd e
      subst t
      exact Prod.ext ((bi s).1 (congrArg Prod.fst e)) rfl
    · rintro ⟨y,s⟩
      obtain ⟨x,hx⟩ := (bi s).2 y
      exact ⟨(x,s),Prod.ext hx rfl⟩
  have : CompactSpace SOne := unitCircle.compactSpace
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective w bw)
    (cl.prodMk continuous_snd),r,hr,?_⟩
  intro b z t
  have h : weight (halfTime (includeTime t)) = 1 := by
    apply Subtype.ext
    change max 0 (min 1 (2 - 4*(t.val/2))) = (1:ℝ)
    rw [min_eq_left (by linarith [t.property.2] : 1 ≤ 2 - 4*(t.val/2)),max_eq_right zero_le_one]
  have u : weight (unitInterval.symm (halfTime (includeTime t))) = 0 := by
    apply Subtype.ext
    change max 0 (min 1 (2 - 4*(1-t.val/2))) = (0:ℝ)
    exact max_eq_left (le_trans (min_le_right _ _) (by linarith [t.property.2]))
  refine Prod.ext ?_ rfl
  change l (z,clock b (includeTime t)) = a b (r b z)
  cases b <;> simp [l,k,clock,h,u,f0,f1]

end Angular


def distEnd (b : Bool) (s : unitInterval) : ℝ := if b then 1 - s.val else s.val

theorem cdEnd (b : Bool) : Continuous (distEnd b) := by
  unfold distEnd; cases b <;> simp <;> fun_prop

def timeAt (b : Bool) (s : unitInterval) : K :=
  ⟨min (1/4) (2 * distEnd b s),le_min (by norm_num) (mul_nonneg (by norm_num)
    (by cases b; exact s.property.1; exact sub_nonneg.mpr s.property.2)),min_le_left _ _⟩

theorem time_near (b : Bool) {s : unitInterval} (h : distEnd b s < 1/8) :
    (timeAt b s).val = 2 * distEnd b s :=
  min_eq_right (by linarith)

theorem clock_near (b : Bool) {s : unitInterval} (h : distEnd b s < 1/8) :
    clock b (includeTime (timeAt b s)) = s := by
  apply Subtype.ext
  cases b
  · change (timeAt false s).val / 2 = _
    rw [time_near false h]; change 2 * s.val / 2 = _; ring
  · change 1 - (timeAt true s).val / 2 = _
    rw [time_near true h]; change 1 - 2 * (1 - s.val) / 2 = _; ring

theorem time_plots (b : Bool) {d : ℕ} {s : Set (ModelData.Euclidean d)}
    {f : s → unitInterval} {x : s} (c : ContinuousAt f x) (h : distEnd b (f x) < 1/8) :
    ambient Subtype.val s f x ↔
      ambient Subtype.val s (includeTime ∘ timeAt b ∘ f) x := by
  have m := ((cdEnd b).continuousAt.comp c).eventually (gt_mem_nhds h)
  constructor
  · rintro ⟨W,w,t,F,D,e⟩
    cases b
    · refine ⟨W,w,t,fun y => 2 * F y,contDiffOn_const.mul D,?_⟩
      filter_upwards [m,e] with y hy ey
      exact (congrArg (2 * ·) ey).trans (time_near false hy).symm
    · refine ⟨W,w,t,fun y => 2 * (1 - F y),contDiffOn_const.mul (contDiffOn_const.sub D),?_⟩
      filter_upwards [m,e] with y hy ey
      exact (congrArg (fun z => 2 * (1 - z)) ey).trans (time_near true hy).symm
  · rintro ⟨W,w,t,F,D,e⟩
    cases b
    · refine ⟨W,w,t,fun y => F y / 2,D.div_const 2,?_⟩
      filter_upwards [m,e] with y hy ey
      exact (congrArg (· / 2) ey).trans (congrArg Subtype.val (clock_near false hy))
    · refine ⟨W,w,t,fun y => 1 - F y / 2,contDiffOn_const.sub (D.div_const 2),?_⟩
      filter_upwards [m,e] with y hy ey
      exact (congrArg (fun z => 1 - z / 2) ey).trans (congrArg Subtype.val (clock_near true hy))

theorem plots_continuous {d : ℕ} {s : Set (ModelData.Euclidean d)}
    {f : s → Cylinder} {x : s} (h : plots s f x) : ContinuousAt f x := by
  have cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {P : E → Prop} {g : s → Subtype P} (a : ambient Subtype.val s g x) :
      ContinuousAt g x := by
    obtain ⟨W,w,t,F,D,e⟩ := a
    exact IsInducing.subtypeVal.continuousAt_iff.mpr
      (((D.continuousOn.continuousAt (w.mem_nhds t)).comp continuousAt_subtype_val).congr e)
  exact (cont h.1).prodMk_nhds (cont h.2)

/-- Starting with an arbitrary topological cylinder, produce a new one
smooth with smooth inverse on open neighborhoods of both boundary circles. -/
theorem smooth_near_boundary (e : Cylinder ≃ₜ T.X) :
    ∃ f : Cylinder ≃ₜ T.X, ∀ (p : Cylinder) (b : Bool), distEnd b p.2 < 1/8 →
      matchesAt plots (charts T.smooth) f p := by
  obtain ⟨C⟩ := smooth_ends e
  obtain ⟨d,a,h⟩ := straighten e C
  obtain ⟨w,r,hr,u⟩ := Angular.adjust a
  let f := w.trans d
  have eq (b : Bool) (p : Cylinder) (hp : distEnd b p.2 < 1/8) :
      f p = C.j b (r b p.1,includeTime (timeAt b p.2)) := by
    have l := u b p.1 (timeAt b p.2)
    rw [clock_near b hp,Prod.mk.eta] at l
    have k := h b (r b p.1) (timeAt b p.2)
    rw [clock_near b hp] at k
    exact (congrArg d l).trans k
  refine ⟨f,?_⟩
  intro p b hp n s g x hx
  subst p
  have step (cg : ContinuousAt g x) : plots s g x ↔ charts T.smooth s (f ∘ g) x := by
    let k : s → Strip := fun y => (r b (g y).1,includeTime (timeAt b (g y).2))
    have m : f ∘ g =ᶠ[𝓝 x] C.j b ∘ k :=
      (((cdEnd b).continuousAt.comp cg.snd).eventually (gt_mem_nhds hp)).mono
        fun y hy => eq b (g y) hy
    refine Iff.trans ?_ (((C.product b).2 _ n s k x rfl).trans (chartsCongr T.smooth m).symm)
    exact and_congr (Angular.reflection_plots (hr b) _ n s (Prod.fst ∘ g) x rfl)
      (time_plots b (f := Prod.snd ∘ g) cg.snd hp)
  exact ⟨fun a => (step (plots_continuous a)).mp a,
    fun a => (step (f.isEmbedding.isInducing.continuousAt_iff.mpr a.1)).mpr a⟩

end JointTopology.Bands.Annulus

namespace JointTopology.Bands
open Annulus

/-- Smooth uniqueness of annulus coordinates, conditional on the spanning
arc and flow constructions. The initial homeomorphism can be arbitrary. -/
theorem smoothAnnulus_conditional.{u}
    (arc : Planar.spanningArcType.{u}) (flow : Planar.spanningFlowType.{u}) :
    smoothAnnulusType.{u} := by
  rintro T ⟨e⟩
  obtain ⟨f, near⟩ := smooth_near_boundary (T := T) e
  have hf : Planar.Collared (T := T) f := by
    rintro p (lo | hi)
    · exact near p false lo
    · apply near p true
      change 1 - p.2.val < 1/8
      linarith
  obtain ⟨a, ha⟩ := arc T f hf
  obtain ⟨F, boxes, deck, ends, bridge, tube⟩ := flow T f a hf ha
  have passes := Planar.passage F boxes deck ends bridge
  obtain ⟨g, hg⟩ := Planar.coordinates T f F hf deck ends passes tube
  exact annuli_of_matches (T := T) g hg

end JointTopology.Bands

universe v8_closure_31d4bd0db6768c82_u0
theorem _root_.«JointTopology».«Bands».«smoothAnnulus» : _root_.«JointTopology».«Bands».«smoothAnnulusType».{v8_closure_31d4bd0db6768c82_u0} :=
  @_root_.«JointTopology».«Bands».«smoothAnnulus_conditional».{v8_closure_31d4bd0db6768c82_u0} (@_root_.«JointTopology».«Bands».«Annulus».«Planar».«spanningArc».{v8_closure_31d4bd0db6768c82_u0}) (@_root_.«JointTopology».«Bands».«Annulus».«Planar».«spanningFlow».{v8_closure_31d4bd0db6768c82_u0})
