import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TwistingSmoothCoherence
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Induced
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BParallel
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BConnectionCharts
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGroupODE
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BPrincipal
import Mathlib.Topology.UnitInterval
import Batteries.Tactic.OpenPrivate

open scoped Manifold ContDiff Topology
open Set Filter SmoothManifolds SmoothManifolds.ModelData Specs.Geo0702.Core.Principal
namespace JointTopology.Bundles.BParallel
open GeoEleven ConnectionCharts
open private smooth_comp smooth_to_open from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private castTangent smooth_rightAction from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal
open private chain changeField from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMaurer
noncomputable section
universe u
set_option maxHeartbeats 800000

theorem line : lineType.{u} := by
  obtain ⟨a⟩ := GenomeAtlas.coordinates Time.{u}
  have he : Module.finrank ℝ Time.{u} = 1 := by
    exact (ULift.moduleEquiv : Time.{u} ≃ₗ[ℝ] ℝ).finrank_eq.trans (Module.finrank_self ℝ)
  rw [he] at a
  obtain ⟨T,hT⟩ := GenomeAtlas.toGenome (M := Time.{u}) a
  exact ⟨⟨T,a,hT⟩⟩

variable {a b c i j : ℝ}

theorem Pieces.le {R : ℝ → ℝ → Prop} (h : Pieces R a b) : a ≤ b := by
  induction h with
  | point => exact le_rfl
  | single h _ => exact h.le
  | join _ _ h k => exact h.trans k

theorem Pieces.restrict {R U : ℝ → ℝ → Prop} (h : Pieces R a b)
    (m : ∀ r s, a ≤ r → s ≤ b → R r s → ∀ l k, i ≤ l → k ≤ j →
      r ≤ l → k ≤ s → l < k → U l k)
    (ai : a ≤ i) (ij : i ≤ j) (jb : j ≤ b) : Pieces U i j := by
  induction h generalizing i j with
  | point t =>
    have e := le_antisymm ij (jb.trans ai)
    subst j
    exact .point _
  | single h hr =>
    rcases ij.eq_or_lt with e|lt
    · subst j; exact .point _
    exact .single lt (m _ _ le_rfl le_rfl hr _ _ le_rfl le_rfl ai jb lt)
  | @join a b c h k ih ik =>
    by_cases hj : j ≤ b
    · exact ih (fun r s ar sb => m r s ar (sb.trans k.le)) ai ij hj
    by_cases hi : b ≤ i
    · exact ik (fun r s br sc => m r s (h.le.trans br) sc) hi ij jb
    have ib := le_of_not_ge hi
    have bj := le_of_not_ge hj
    exact .join (ih (fun r s ar sb hr l z il zb =>
      m r s ar (sb.trans k.le) hr l z il (zb.trans bj)) ai ib le_rfl)
      (ik (fun r s br sc hr l z bl zj =>
      m r s (h.le.trans br) sc hr l z (ib.trans bl) zj) le_rfl bj jb)

variable {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G]
  [Group G] [TopologicalSpace P] {S : Manifold n .euclidean M}
  {L : Manifold d .euclidean G} {H : LieStructure L}
  {D : Line.{u}} {B : SmoothPrincipalBundle S L H P} {conn : PrincipalConnection B}
  {x : ℝ → M} {y z : ℝ → P}

theorem Lift.restrict (h : Lift D B conn x y a b) (ai : a ≤ i) (ij : i ≤ j) (jb : j ≤ b)
    (e : EqOn z y (Icc i j)) : Lift D B conn x z i j := by
  refine ⟨h.1.restrict ?_ ai ij jb, fun t ht =>
    (congrArg B.proj (e ht)).trans (h.2 (Icc_subset_Icc ai jb ht))⟩
  rintro r s _ _ ⟨f,hf,ef,hz⟩ l k il kj rl ks _
  exact ⟨f,hf,(e.mono (Icc_subset_Icc il kj)).trans (ef.mono (Icc_subset_Icc rl ks)),
    fun t ht => hz t (Ioo_subset_Ioo rl ks ht)⟩

theorem Lift.join (h : Lift D B conn x y a b) (k : Lift D B conn x z b c)
    (e : y b = z b) : ∃ w, Lift D B conn x w a c ∧ w a = y a ∧ w c = z c := by
  let w := fun t => if t ≤ b then y t else z t
  have hw : EqOn w y (Icc a b) := fun _ ht => ite_eq_left ht.2
  have kw : EqOn w z (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl|lt
    · exact (ite_eq_left le_rfl).trans e
    exact ite_eq_right lt.not_ge
  have l := h.restrict le_rfl h.1.le le_rfl hw
  have r := k.restrict le_rfl k.1.le le_rfl kw
  refine ⟨w,⟨.join l.1 r.1,?_⟩,hw (left_mem_Icc.mpr h.1.le),kw (right_mem_Icc.mpr k.1.le)⟩
  intro t ht
  exact (le_total t b).elim (fun tb => l.2 ⟨ht.1,tb⟩) (fun bt => r.2 ⟨bt,ht.2⟩)

theorem equivariant (h : Lift D B conn x y a b) (g : G) :
    Lift D B conn x (fun t => B.action.act (y t) g) a b := by
  refine ⟨h.1.restrict ?_ le_rfl h.1.le le_rfl, fun t ht =>
    (B.proj_act _ _).trans (h.2 ht)⟩
  rintro r s _ _ ⟨f,hf,ef,hz⟩ l k _ _ rl ks _
  have hg := smooth_rightAction B g
  refine ⟨_,smooth_comp hf hg,fun t ht => congrArg (fun p => B.action.act p g)
    (ef (Icc_subset_Icc rl ks ht)),?_⟩
  intro t ht v
  refine (congrArg (principalOneForm B conn.form _) (chain hf hg ⟨t⟩ v).symm).trans ?_
  exact ((conn_laws conn).2 _ g _).trans ((congrArg (principalAdjoint H g⁻¹) (hz t (Ioo_subset_Ioo rl ks ht) v)).trans (map_zero _))

private theorem reversePieces {R U : ℝ → ℝ → Prop} (s : ℝ)
    (m : ∀ i j, i < j → R i j → U (s-j) (s-i)) (h : Pieces R a b) :
    Pieces U (s-b) (s-a) := by
  induction h with
  | point => exact .point _
  | single lt h => exact .single (by linarith) (m _ _ lt h)
  | join _ _ l r => exact .join r l

theorem reverse (h : Lift D B conn x y a b) :
    Lift D B conn (fun t => x (a+b-t)) (fun t => y (a+b-t)) a b := by
  refine ⟨?_,fun t ht => h.2 (show a+b-t ∈ Icc a b from
    ⟨by linarith [ht.2],by linarith [ht.1]⟩)⟩
  let s := a+b
  let r := fun t : Time.{u} => (⟨s⟩ : Time.{u}) - t
  have hr : IsSmooth D.T D.T r :=
    (GenomeAtlas.smoothMaps D.matchAtlas D.matchAtlas _).1.mp
      ((contDiff_const.sub contDiff_id).contMDiff)
  suffices Horizontal D B conn (fun t => y (a+b-t)) (s-b) (s-a) by
    rwa [show s-b = a by unfold s; ring,show s-a = b by unfold s; ring] at this
  apply reversePieces s _ h.1
  rintro i j _ ⟨f,hf,ef,hz⟩
  refine ⟨_,smooth_comp hr hf,fun t ht => ef (show s-t ∈ Icc i j from
    ⟨by linarith [ht.2],by linarith [ht.1]⟩),?_⟩
  intro t ht v
  refine (congrArg (principalOneForm B conn.form _) (chain hr hf ⟨t⟩ v).symm).trans ?_
  exact hz (s-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩ _

theorem reversal {p q : P} : Transport D B conn x a b p q →
    Transport D B conn (fun t => x (a+b-t)) a b q p := by
  rintro ⟨z,h,l,r⟩
  exact ⟨_,reverse h,by simp [r],by simp [l]⟩

open private smooth_divide_along divide act_divide from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TwistingSmoothCoherence
open private theta_cast from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BConnectionCharts
open private splitInj from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMaurer
open private constant_of_zero from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGroupODE
open Specs.Geo0702.Holonomy.PrincipalDifferential
open LieBrackets
local notation "Euc" => ModelData.Euclidean
local notation "TS" => TangentData.TangentSpace

private theorem theta_inj (H : LieStructure L) (g : G) :
    Function.Injective (theta H g) := by
  intro v w e
  rw [theta_cast,theta_cast] at e
  apply splitInj (left_translation_smooth H g⁻¹) (left_translation_smooth H g)
    (by funext; simp) g
  have aux {p q : G} (h : p = q) :
      Function.Injective (castTangent (T := L) h) := by cases h; exact Function.injective_id
  exact aux _ e

private def up : ℝ ≃L[ℝ] Time.{u} := ContinuousLinearEquiv.ulift.symm

-- Smooth division in a fiber compares the lifts. The chart formula kills
-- its Maurer–Cartan form since both pullbacks vanish.
private theorem flatRatio {f k : Time.{u} → P}
    (hf : IsSmooth D.T B.totalManifold f) (hk : IsSmooth D.T B.totalManifold k)
    (e : ∀ t ∈ Ioo a b, B.proj (f ⟨t⟩) = B.proj (k ⟨t⟩))
    (h : ∀ t ∈ Ioo a b, ∀ v, principalOneForm B conn.form (f ⟨t⟩)
      (differential D.T B.totalManifold f hf ⟨t⟩ v) = 0)
    (l : ∀ t ∈ Ioo a b, ∀ v, principalOneForm B conn.form (k ⟨t⟩)
      (differential D.T B.totalManifold k hk ⟨t⟩ v) = 0)
    (t : ℝ) (ht : t ∈ Ioo a b) :
    ∃ g : Time → G, ∃ hg : IsSmooth D.T L g,
      (∀ᶠ r in 𝓝 t, B.action.act (f ⟨r⟩) (g ⟨r⟩) = k ⟨r⟩) ∧
      ∀ v, differential D.T L g hg ⟨t⟩ v = 0 := by
  obtain ⟨w,hw,hm,ew⟩ := compress D.T ⟨t⟩ (ULift.down ⁻¹' Ioo a b)
    ((isOpen_Ioo.preimage up.symm.continuous).mem_nhds ht)
  have he := fun r => e _ (hm r)
  let g := fun r => divide B.toPrincipalBundle ⟨(f (w r), k (w r)),he r⟩
  have hg : IsSmooth D.T L g :=
    smooth_divide_along B _ _ (smooth_comp hw hf) (smooth_comp hw hk) he
  have eq : (fun r => B.action.act (f r) (g r)) =ᶠ[𝓝 (⟨t⟩ : Time)] k := by
    filter_upwards [ew] with r hr
    have h1 : B.action.act (f (w r)) (g r) = k (w r) :=
      act_divide B.toPrincipalBundle ⟨(f (w r), k (w r)),he r⟩
    rwa [show w r = r from hr] at h1
  refine ⟨g,hg,up.continuous.continuousAt.eventually eq,fun v => ?_⟩
  have h1 := (test_germ (principalOneForm B conn.form)
    (smoothChangeOfSection B f hf g hg) hk eq v).trans (l t ht v)
  have h2 := (ConnectionCharts.chart B 1 conn.form (conn_laws conn) D.T f hf g hg ⟨t⟩ v).symm.trans h1
  rw [h t ht,map_zero,zero_add,one_smul] at h2
  exact theta_inj H _ (h2.trans (map_zero _).symm)

private theorem ratio_constant (D : Line.{u}) (H : LieStructure L)
    (g : ℝ → G) (hg : ∀ t ∈ Ioo a b, ∃ k : Time → G, ∃ hk : IsSmooth D.T L k,
      g =ᶠ[𝓝 t] k ∘ up ∧ ∀ v, differential D.T L k hk ⟨t⟩ v = 0)
    (s : ℝ) (hs : s ∈ Ioo a b) : ∀ t ∈ Ioo a b, g t = g s := by
  let A := ContinuousLinearEquiv.refl ℝ (Euc d)
  obtain ⟨_,_,c,im,lg,ha,_⟩ := GenomeGroup.fromGenome A L H
  obtain ⟨K,hk,_⟩ := GenomeTangent.fiberComparison A L ha
  obtain ⟨W,hw,_⟩ := GenomeTangent.fiberComparison D.coord D.T D.matchAtlas
  apply constant_of_zero (E := Euc d) ordConnected_Ioo _ s hs
  intro t ht
  obtain ⟨k,h,e,hz⟩ := hg t ht
  have sm := (GenomeAtlas.smoothMaps D.matchAtlas ha k).1.mpr h
  have he : mfderiv 𝓘(ℝ,Time) 𝓘(ℝ,Euc d) k (up t) = 0 := by
    ext v
    apply (K _).injective
    rw [← GenomeTangent.naturality D.coord A D.T L D.matchAtlas ha W K hw hk k sm (up t)
      _ (differential_spec _ _ _ h _) v]
    exact (hz _).trans (map_zero _).symm
  have hd := (sm.mdifferentiableAt (x := up t) (by simp)).hasMFDerivAt
  rw [he] at hd
  have h1 := hd.comp (f := up) t up.hasFDerivAt.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ,Euc d) (k ∘ up) t 0 := h1
  exact (h2.congr_of_eventuallyEq_abuse e).hasMFDerivWithinAt

private theorem single_unique {f k : Time.{u} → P} (lt : a < b)
    (hf : IsSmooth D.T B.totalManifold f) (hk : IsSmooth D.T B.totalManifold k)
    (e : ∀ t ∈ Ioo a b, B.proj (f ⟨t⟩) = B.proj (k ⟨t⟩))
    (h : ∀ t ∈ Ioo a b, ∀ v, principalOneForm B conn.form (f ⟨t⟩)
      (differential D.T B.totalManifold f hf ⟨t⟩ v) = 0)
    (l : ∀ t ∈ Ioo a b, ∀ v, principalOneForm B conn.form (k ⟨t⟩)
      (differential D.T B.totalManifold k hk ⟨t⟩ v) = 0)
    (ini : f ⟨a⟩ = k ⟨a⟩) : EqOn (f ∘ up) (k ∘ up) (Icc a b) := by
  have := B.totalManifold.topologicalManifold.hausdorff
  classical
  have ex := fun t ht => API.uniqueAction B.toPrincipalBundle _ _ (e t ht)
  let g := fun t => if ht : t ∈ Ioo a b then (ex t ht).choose else 1
  have act (t) (ht : t ∈ Ioo a b) : B.action.act (f ⟨t⟩) (g t) = k ⟨t⟩ := by
    simp only [g,dite_eq_left ht]
    exact (ex t ht).choose_spec.1
  obtain ⟨s,hs⟩ := nonempty_Ioo.mpr lt
  have hc : ∀ t ∈ Ioo a b, g t = g s := by
    apply ratio_constant D H _ _ s hs
    intro t ht
    obtain ⟨w,hw,ew,hz⟩ := flatRatio (conn := conn) hf hk e h l t ht
    refine ⟨w,hw,?_,hz⟩
    filter_upwards [isOpen_Ioo.mem_nhds ht,ew] with r hr er
    exact (ex r hr).unique (act r hr) er
  have eq : EqOn (fun t => B.action.act (f (up t)) (g s)) (k ∘ up) (Ioo a b) := by
    intro t ht
    rw [← hc t ht]
    exact act t ht
  have h1 := eq.closure
    (B.continuous_action.comp (((continuous_iff_continuousAt.mpr fun p => (hf p).1).comp
      up.continuous).prodMk continuous_const))
    ((continuous_iff_continuousAt.mpr fun p => (hk p).1).comp up.continuous)
  rw [closure_Ioo lt.ne] at h1
  have one : g s = 1 := (API.uniqueAction B.toPrincipalBundle _ _ (congrArg B.proj ini)).unique
    (h1 (left_mem_Icc.mpr lt.le)) ((B.action.act_one _).trans ini)
  intro t ht
  simpa only [one,B.action.act_one,Function.comp_apply] using h1 ht

private def Agree (y z : ℝ → P) (a b : ℝ) :=
  y a = z a → EqOn y z (Icc a b)

omit [TopologicalSpace P] in
private theorem Agree.join (ab : a ≤ b) (h : Agree y z a b) (k : Agree y z b c) :
    Agree y z a c := by
  intro e t ht
  exact (le_total t b).elim (fun tb => h e ⟨ht.1,tb⟩)
    (fun bt => k (h e (right_mem_Icc.mpr ab)) ⟨bt,ht.2⟩)

omit [TopologicalSpace P] in
private theorem Agree.point (t : ℝ) : Agree y z t t := by
  simp [Agree,EqOn]

/-- Compare arbitrary subdivisions by restricting one lift to each piece of
    the other. On a common piece continuity propagates equality to the ends. -/
theorem unique (h : Lift D B conn x y a b) (k : Lift D B conn x z a b)
    (e : y a = z a) : EqOn y z (Icc a b) := by
  suffices Agree y z a b from this e
  clear e
  obtain ⟨hy,py⟩ := h
  induction hy with
  | point => exact Agree.point _
  | @join i j r h1 h2 l m =>
    exact Agree.join h1.le
      (l (k.restrict le_rfl h1.le h2.le (fun _ _ => rfl)) (py.mono (Icc_subset_Icc le_rfl h2.le)))
      (m (k.restrict h1.le h2.le le_rfl (fun _ _ => rfl)) (py.mono (Icc_subset_Icc h1.le le_rfl)))
  | @single i j lt hr =>
    obtain ⟨f,hf,ef,hz⟩ := hr
    obtain ⟨hz',pz⟩ := k
    suffices ∀ a' b', Horizontal D B conn z a' b' →
        EqOn (B.proj ∘ y) x (Icc a' b') → EqOn (B.proj ∘ z) x (Icc a' b') →
        Icc a' b' ⊆ Icc i j → Agree y z a' b' from this i j hz' py pz Subset.rfl
    clear hz' py pz lt
    intro u v hz' py pz sub
    induction hz' with
    | point => exact Agree.point _
    | @join u v w h1 h2 l m =>
      exact Agree.join h1.le
        (l (py.mono (Icc_subset_Icc le_rfl h2.le)) (pz.mono (Icc_subset_Icc le_rfl h2.le))
          ((Icc_subset_Icc le_rfl h2.le).trans sub))
        (m (py.mono (Icc_subset_Icc h1.le le_rfl)) (pz.mono (Icc_subset_Icc h1.le le_rfl))
          ((Icc_subset_Icc h1.le le_rfl).trans sub))
    | @single u v uv hr =>
      obtain ⟨g,hg,eg,hw⟩ := hr
      have su := sub (left_mem_Icc.mpr uv.le)
      have sv := sub (right_mem_Icc.mpr uv.le)
      intro h0
      refine (ef.mono sub).trans (EqOn.trans ?_ eg.symm)
      apply single_unique (conn := conn) uv hf hg _ (fun t ht => hz t (Ioo_subset_Ioo su.1 sv.2 ht))
        hw ((ef su).symm.trans (h0.trans (eg (left_mem_Icc.mpr uv.le))))
      intro t ht
      have hcc := Ioo_subset_Icc_self ht
      exact (congrArg B.proj (ef (sub hcc))).symm.trans
        ((py hcc).trans ((pz hcc).symm.trans (congrArg B.proj (eg hcc))))

open private localPatch from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGroupODE
open private evalSmooth thetaOne from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BConnectionCharts
open private scalarSmooth_iff from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GenomeAffine
open Specs.Geo0702.Euler.ExteriorCalculus FormData
open Specs.GeoEleven.MaurerForm

private theorem solveGroup (D : Line.{u})
    [ChartedSpace (Euc d) G] [LieGroup 𝓘(ℝ,Euc d) ∞ G]
    (ha : GeoEleven.GenomeAtlas.Matches (ContinuousLinearEquiv.refl ℝ (Euc d)) L)
    (ξ : ℝ → Euc d) (hξ : ContDiff ℝ ∞ ξ) (s : ℝ) :
    ∃ g : Time → G, IsSmooth D.T L g ∧
      ∀ᶠ t in 𝓝 s, mfderiv 𝓘(ℝ,Time) 𝓘(ℝ,Euc d) g (up t) (up 1) =
        BGroupODE.rightD (E := Euc d) (g (up t)) (ξ t) := by
  let X := fun z : ℝ × ℝ => ξ z.1
  obtain ⟨U,hs,ho,_,V,_,hp,F,hF⟩ := localPatch (G := G) (p := (0:ℝ))
    isOpen_univ (show ContDiffOn ℝ ∞ X univ from (hξ.comp contDiff_fst).contDiffOn)
    s (mem_univ _)
  obtain ⟨sol,sm⟩ := hF 0 hp
  obtain ⟨w,hw,hm,ew⟩ := compress D.T (up s) (up.symm ⁻¹' U)
    ((ho.preimage up.symm.continuous).mem_nhds hs)
  let v := fun r => (up.symm (w r), (0:ℝ))
  have hv : ContDiff ℝ ∞ v :=
    (up.symm.contDiff.comp ((GenomeAtlas.smoothMaps D.matchAtlas D.matchAtlas w).1.mpr hw).contDiff).prodMk
      contDiff_const
  let g := F ∘ v
  have hg : ContMDiff 𝓘(ℝ,Time) 𝓘(ℝ,Euc d) ∞ g :=
    fun r => (sm _ (hm r)).comp (f := v) r hv.contMDiff.contMDiffAt
  refine ⟨g,(GenomeAtlas.smoothMaps D.matchAtlas ha g).1.mp hg,?_⟩
  have eg : g ∘ up =ᶠ[𝓝 s] fun t => F (t,0) := by
    filter_upwards [up.continuous.continuousAt.eventually ew] with t ht
    change F (up.symm (w (up t)),0) = _
    rw [show w (up t) = up t from ht,up.symm_apply_apply]
  filter_upwards [ho.mem_nhds hs,eventually_eventually_nhds.mpr eg] with t ht et
  have hd := ((sol t ht).hasMFDerivAt (ho.mem_nhds ht)).congr_of_eventuallyEq_abuse et
  have hdu := up.hasFDerivAt.hasMFDerivAt (x := t)
  have h1 := (hg.mdifferentiableAt (x := up t) (by simp)).hasMFDerivAt.comp t hdu
  have eq := h1.mfderiv.symm.trans hd.mfderiv
  have e := DFunLike.congr_fun eq (1:ℝ)
  change _ = BGroupODE.rightD (E := Euc d) (F (t,0)) ((1:ℝ) • ξ t) at e
  rw [one_smul,← show g (up t) = F (t,0) from et.self_of_nhds] at e
  exact e

private theorem theta_right [ChartedSpace (Euc d) G] [LieGroup 𝓘(ℝ,Euc d) ∞ G]
    [T2Space G] [SecondCountableTopology G]
    (H : LieStructure L)
    (ha : GeoEleven.GenomeAtlas.Matches (ContinuousLinearEquiv.refl ℝ (Euc d)) L)
    (K : ∀ g : G, TangentSpace 𝓘(ℝ,Euc d) g ≃ₗ[ℝ] TS L g)
    (hk : ∀ g, GenomeTangent.Evaluates g (K g)) (g : G) (v : Euc d) :
    theta H g (K g (BGroupODE.rightD (E := Euc d) g v)) =
      principalAdjoint H g⁻¹ (K 1 v) := by
  obtain ⟨_,ht,hr,_⟩ := BMaurer.groupTheorem H _ K ha hk
  have eq (p : G) (w : Euc d) :
      theta H p (K p w) = K 1 (maurerFormValue (E := Euc d) p (fun _ => w)) := by
    refine Eq.trans ?_ (ht p w).symm
    rw [theta_cast]
    have aux {p q : G} (e : p = q) (u : TS L p) :
        castTangent (T := L) e u = (e ▸ u : TS L q) := by cases e; rfl
    exact aux _ _
  have r := hr 1 g v
  change K 1 (maurerFormValue (E := Euc d) (1*g)
    (fun _ => BGroupODE.rightD (E := Euc d) g v)) =
      principalAdjoint H g⁻¹ (K 1 (maurerFormValue (E := Euc d) 1 (fun _ => v))) at r
  rw [one_mul,← eq,← eq,thetaOne] at r
  exact r

-- Correct a smooth lift by right evolution with the negative pullback
-- coefficient. Compare Kriegl and Michor, Regular Infinite Dimensional
-- Lie Groups, §6.1. The time tangent space is spanned by the unit velocity.
private theorem adjust (conn : PrincipalConnection B) {f : Time → P}
    (hf : IsSmooth D.T B.totalManifold f) (s : ℝ) :
    ∃ g : Time → G, ∃ hg : IsSmooth D.T L g, ∀ᶠ t in 𝓝 s, ∀ v,
      principalOneForm B conn.form (B.action.act (f ⟨t⟩) (g ⟨t⟩))
        (differential D.T B.totalManifold _ (smoothChangeOfSection B f hf g hg) ⟨t⟩ v) = 0 := by
  let A := ContinuousLinearEquiv.refl ℝ (Euc d)
  obtain ⟨_,_,c,im,lg,ha,_⟩ := GenomeGroup.fromGenome A L H
  obtain ⟨K,hk,_⟩ := GenomeTangent.fiberComparison A L ha
  obtain ⟨U,W,hw,⟨⟨e,he⟩,_⟩,_⟩ :=
    GenomeSections.sectionComparison.{u,u,0,u} D.coord D.T D.matchAtlas
  let X : ∀ p : Time.{u}, TangentSpace 𝓘(ℝ,Time) p := fun _ => up 1
  have hx : Specs.GeoEleven.Fields.SmoothFieldValue 𝓘(ℝ,Time) X :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  obtain ⟨Y,hY⟩ := changeField (cotangentValue D.T).tangent (e ⟨X,hx⟩)
  have hy (p) : Y.val p = W p (up 1) := (congrFun hY p).trans (he _ p)
  let α := vectorPullback f hf conn.form
  let V := fun p => principalLieCoordinates L (ev (L := L) α p (Y.val p))
  have hv : ContMDiff 𝓘(ℝ,Time) 𝓘(ℝ,Euc d) ∞ V :=
    contMDiff_pi_module_iff.mpr fun i =>
      (scalarSmooth_iff D.matchAtlas _).mpr (evalSmooth (L := L) α Y i)
  let R : Euc d ≃L[ℝ] Euc d := ((K 1).trans (principalLieCoordinates L)).toContinuousLinearEquiv
  let ξ := fun t => -R.symm (V (up t))
  have hξ : ContDiff ℝ ∞ ξ := (R.symm.contDiff.comp (hv.contDiff.comp up.contDiff)).neg
  obtain ⟨g,hg,sol⟩ := solveGroup D ha ξ hξ s
  refine ⟨g,hg,?_⟩
  filter_upwards [sol] with t ht
  let p := up.{u} t
  have hK : K 1 (ξ t) = -principalOneForm B conn.form (f p)
      (differential D.T B.totalManifold f hf p (W p (up 1))) := by
    have h : K 1 (R.symm (V p)) = ev (L := L) α p (Y.val p) :=
      (principalLieCoordinates L).injective (R.apply_symm_apply _)
    unfold ξ
    refine (map_neg (K 1) (R.symm (V p))).trans (congrArg Neg.neg (h.trans ?_))
    rw [hy]
    exact ev_pull (L := L) hf conn.form p _
  have base : principalOneForm B conn.form (B.action.act (f p) (g p))
      (differential D.T B.totalManifold _ (smoothChangeOfSection B f hf g hg) p
        (W p (up 1))) = 0 := by
    have hs := (GenomeAtlas.smoothMaps D.matchAtlas ha g).1.mpr hg
    have eq := GenomeTangent.naturality D.coord A D.T L D.matchAtlas ha W K hw hk g hs p _
      (differential_spec _ _ _ hg _) (up 1)
    rw [show mfderiv 𝓘(ℝ,Time) 𝓘(ℝ,Euc d) g p (up 1) = _ from ht] at eq
    rw [ConnectionCharts.chart B 1 conn.form (conn_laws conn) D.T f hf g hg p (W p (up 1)),eq,one_smul,
      theta_right H ha K hk,hK,map_neg (principalAdjoint H (g p)⁻¹),add_neg_cancel]
  intro v
  obtain ⟨w,rfl⟩ := (W p).surjective v
  have ew : w = w.down • up.{u} 1 := by
    apply up.symm.injective
    rw [map_smul,up.symm_apply_apply,smul_eq_mul,mul_one]
    rfl
  erw [ew,map_smul (W p),map_smul,map_smul,base,smul_zero]

private theorem localLift (B : SmoothPrincipalBundle S L H P) (conn : PrincipalConnection B)
    {f : Time → M} (hf : IsSmooth D.T S f) (s : ℝ) :
    ∃ y : Time → P, ∃ hy : IsSmooth D.T B.totalManifold y,
      ∀ᶠ t in 𝓝 s, B.proj (y ⟨t⟩) = f ⟨t⟩ ∧ ∀ v, principalOneForm B conn.form (y ⟨t⟩)
        (differential D.T B.totalManifold y hy ⟨t⟩ v) = 0 := by
  obtain ⟨c,hc,hs⟩ := B.covers (f ⟨s⟩)
  obtain ⟨w,hw,hm,ew⟩ := compress D.T ⟨s⟩ (f ⁻¹' c.baseSet)
    ((hf _).1.preimage_mem_nhds (c.isOpen_baseSet.mem_nhds hs))
  let σ := fun r => c.section ⟨f (w r),hm r⟩
  have hσ : IsSmooth D.T B.totalManifold σ := smooth_comp
    (smooth_to_open c.isOpen_baseSet _ (smooth_comp hw hf) hm)
    (Geo0702.Holonomy.Induced.smooth_chart_section B ⟨c,hc⟩ _ c.isOpen_baseSet rfl)
  obtain ⟨g,hg,h⟩ := adjust conn hσ s
  refine ⟨_,smoothChangeOfSection B σ hσ g hg,?_⟩
  filter_upwards [up.continuous.continuousAt.eventually ew,h] with t ht hz
  exact ⟨(B.proj_act _ _).trans ((c.section_proj _).trans (congrArg f ht)),hz⟩

private def HasLifts (D : Line.{u}) (B : SmoothPrincipalBundle S L H P)
    (conn : PrincipalConnection B) (x : ℝ → M) (a b : ℝ) :=
  ∀ p, B.proj p = x a → ∃ y, Lift D B conn x y a b ∧ y a = p

private theorem HasLifts.join (h : HasLifts D B conn x a b) (k : HasLifts D B conn x b c) :
    HasLifts D B conn x a c := by
  intro p hp
  obtain ⟨y,hy,ey⟩ := h p hp
  obtain ⟨z,hz,ez⟩ := k (y b) (hy.2 (right_mem_Icc.mpr hy.1.le))
  obtain ⟨w,hw,ew,_⟩ := hy.join hz ez.symm
  exact ⟨w,hw,ew.trans ey⟩

private theorem HasLifts.point (a : ℝ) : HasLifts D B conn x a a := by
  intro p hp
  refine ⟨fun _ => p,⟨.point _,?_⟩,rfl⟩
  simpa [EqOn] using hp

/-- Cover each compact piece by local solutions, subdivide and normalize
    each new piece by a constant right translation at its left endpoint. -/
theorem existence (B : SmoothPrincipalBundle S L H P) (conn : PrincipalConnection B)
    (h : PathOn D S x a b) : ∀ p, B.proj p = x a → ∃ y, Lift D B conn x y a b ∧ y a = p := by
  change HasLifts D B conn x a b
  induction h with
  | point => exact HasLifts.point _
  | join _ _ l r => exact l.join r
  | @single a b lt h =>
    obtain ⟨f,hf,ef⟩ := h
    have loc (s : Icc a b) : ∃ U : Set (Icc a b), IsOpen U ∧ s ∈ U ∧
        ∀ i j : Icc a b, i ≤ j → Icc i j ⊆ U → HasLifts D B conn x i j := by
      obtain ⟨y,hy,ey⟩ := localLift B conn hf s
      obtain ⟨U,hU,ho,hs⟩ := mem_nhds_iff.mp ey
      refine ⟨Subtype.val ⁻¹' U,ho.preimage continuous_subtype_val,hs,?_⟩
      intro i j ij sub
      rcases ij.eq_or_lt with rfl|hij
      · exact HasLifts.point _
      have hu (t : ℝ) (ht : t ∈ Icc i.val j.val) : t ∈ U :=
        sub (a := ⟨t,Icc_subset_Icc i.property.1 j.property.2 ht⟩) ht
      have ly : Lift D B conn x (y ∘ up) i j := by
        refine ⟨.single hij ⟨y,hy,(fun _ _ => rfl),fun t ht => (hU (hu t (Ioo_subset_Icc_self ht))).2⟩,
          fun t ht => (hU (hu t ht)).1.trans (ef (Icc_subset_Icc i.property.1 j.property.2 ht)).symm⟩
      intro p hp
      obtain ⟨g,eg,_⟩ := API.uniqueAction B.toPrincipalBundle (y ⟨i⟩) p
        ((ly.2 (left_mem_Icc.mpr ly.1.le)).trans hp.symm)
      exact ⟨_,equivariant ly g,eg⟩
    choose U ho hs hl using loc
    obtain ⟨t,h0,hm,⟨n,hn⟩,ht⟩ := exists_monotone_Icc_subset_open_cover_Icc lt.le ho
      (fun s _ => mem_iUnion.mpr ⟨s,hs s⟩)
    have aux (k : ℕ) : HasLifts D B conn x a (t k) := by
      induction k with
      | zero => rw [h0]; exact HasLifts.point _
      | succ k ih =>
        obtain ⟨s,sub⟩ := ht k
        exact ih.join (hl s _ _ (hm (Nat.le_succ k)) sub)
    rw [← hn n le_rfl]
    exact aux n

theorem parallel : parallelType.{u} := by
  intro n d M G P _ _ _ _ S L H D B conn
  refine ⟨?_,fun _ _ _ _ h => equivariant h,?_,?_,?_⟩
  · intro x a b h p hp
    obtain ⟨y,hy,ey⟩ := existence B conn h p hp
    exact ⟨y,hy,ey,fun z hz ez => unique hz hy (ez.trans ey.symm)⟩
  · intro x a b h p q hp hq
    obtain ⟨y,hy,ey⟩ := existence B conn h p hp
    obtain ⟨k,ek,_⟩ := API.uniqueAction B.toPrincipalBundle q (y b)
      (hq.trans (hy.2 (right_mem_Icc.mpr hy.1.le)).symm)
    refine ⟨_,left_translation_smooth H k,fun g r => ⟨?_,?_⟩⟩
    · rintro ⟨z,hz,ez,er⟩
      have eq := unique (equivariant hy g) hz (by simp [ey,ez])
      have he : B.action.act q (k*g) = B.action.act q r := by
        rw [← B.action.act_mul,ek]
        exact (eq (right_mem_Icc.mpr hy.1.le)).trans er
      exact (API.uniqueAction B.toPrincipalBundle q _ (B.proj_act q r).symm).unique he rfl
    · intro e
      exact ⟨_,equivariant hy g,by rw [ey],by rw [← e,← B.action.act_mul,ek]⟩
  · intro x a b p q
    refine ⟨reversal,fun h => ?_⟩
    simpa only [sub_sub_cancel] using reversal h
  · intro x a b c ab bc p r
    constructor
    · rintro ⟨y,h,l,k⟩
      exact ⟨y b,⟨y,h.restrict le_rfl ab bc (fun _ _ => rfl),l,rfl⟩,
        ⟨y,h.restrict ab bc le_rfl (fun _ _ => rfl),rfl,k⟩⟩
    · rintro ⟨q,⟨y,h,l,e⟩,⟨z,k,f,r'⟩⟩
      obtain ⟨w,hw,ew,fw⟩ := h.join k (e.trans f.symm)
      exact ⟨w,hw,ew.trans l,fw.trans r'⟩

end
end JointTopology.Bundles.BParallel
