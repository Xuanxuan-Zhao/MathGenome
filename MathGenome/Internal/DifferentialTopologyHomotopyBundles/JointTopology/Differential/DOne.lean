import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DOne
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DArclength
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

namespace JointTopology.DOne
open Arc JointTopology.One DArclength SmoothManifolds Filter Topology Set
open scoped ContDiff
noncomputable section
universe u
variable {M : Type u} [TopologicalSpace M] {A : Atlas M} {c : ℝ → M}
variable {a : ModelKind} {S : Manifold 1 a M} {f : M → Euclidean 3}

lemma inverseGerm {w : ℝ → ℝ} {t : ℝ} (hw : ContDiffAt ℝ ∞ w t)
    (hn : deriv w t ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g (w t) ∧
      (∀ᶠ s in 𝓝 t, g (w s) = s) ∧ ∀ᶠ z in 𝓝 (w t), w (g z) = z := by
  obtain ⟨j,hj,rfl⟩ := inverseChart hw hn
  refine ⟨j.symm,?_,(j.open_source.eventually_mem hj).mono fun _ h => j.left_inv h,
    (j.open_target.eventually_mem (j.map_source hj)).mono fun _ h => j.right_inv h⟩
  apply j.contDiffAt_symm_deriv hn (j.map_source hj)
  · rw [j.left_inv hj]; exact (hw.differentiableAt (by simp)).hasDerivAt
  · rwa [j.left_inv hj]

lemma coordinates (F : Frames A) (hf : ∀ e ∈ A, Chart S f e)
    (hc : Trajectory A c) : SmoothCoordinates S c := by
  intro t
  obtain ⟨e,he,hm⟩ := F.cover (c t)
  obtain ⟨b,k,hk,H⟩ := hc t e he hm
  obtain ⟨ht,eq⟩ := H.self_of_nhds
  obtain ⟨⟨d,hd,hp,sm,ne⟩,_⟩ := hf e he _ ht
  rw [← eq] at hp
  let v := fun p => (d p).val 0
  let w := v ∘ c
  let l := fun s : ℝ => b+k*s
  have E : w =ᶠ[𝓝 t] (v ∘ e) ∘ l := H.mono fun _ h => congrArg v h.2
  have dl : HasDerivAt l k t := by
    simpa [l] using (((hasDerivAt_id' t).const_mul k).const_add b)
  have ds : ContDiffAt ℝ ∞ (v ∘ e) (l t) := sm
  have dw : ContDiffAt ℝ ∞ w t :=
    (ds.comp t (f := l) (by unfold l; fun_prop)).congr_of_eventuallyEq E
  have nw : deriv w t ≠ 0 := by
    rw [E.deriv_eq, (((ds.differentiableAt (by simp)).hasDerivAt).comp t dl).deriv]
    exact mul_ne_zero ne (by intro h; simp [h] at hk)
  obtain ⟨g,dg,L,R⟩ := inverseGerm dw nw
  refine ⟨d,hd,hp,dw,g,dg,L,?_⟩
  have dv : ContinuousAt v (c t) :=
    (continuous_apply (0 : Fin 1)).continuousAt.comp (continuous_subtype_val.continuousAt.comp (d.continuousAt hp))
  have dt : Tendsto (g ∘ v) (𝓝 (c t)) (𝓝 t) := by
    have h := dg.continuousAt.tendsto.comp dv.tendsto
    rwa [L.self_of_nhds] at h
  filter_upwards [d.open_source.eventually_mem hp,dv.eventually R,
    dt.eventually ((cont F (hc t)).eventually (d.open_source.eventually_mem hp))] with p hx hz hy
  refine ⟨hx,d.injOn hy hx (Subtype.ext ?_)⟩
  funext i
  rw [Subsingleton.elim i 0]
  exact hz

lemma openCurve (hs : SmoothCoordinates S c) : IsOpenMap c := by
  intro U ho
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨d,_,hp,_,g,dg,L,R⟩ := hs t
  let v := fun p => (d p).val 0
  have dv : ContinuousAt v (c t) :=
    (continuous_apply (0 : Fin 1)).continuousAt.comp
      (continuous_subtype_val.continuousAt.comp (d.continuousAt hp))
  have dt : Tendsto (g ∘ v) (𝓝 (c t)) (𝓝 t) := by
    have h := dg.continuousAt.tendsto.comp dv.tendsto
    rwa [L.self_of_nhds] at h
  filter_upwards [dt.eventually (ho.eventually_mem ht),R] with p h h'
  exact ⟨_,h,h'.2⟩

lemma injectiveNear (hs : SmoothCoordinates S c) (t : ℝ) :
    ∃ U ∈ 𝓝 t, InjOn c U := by
  obtain ⟨d,_,_,_,g,_,L,_⟩ := hs t
  refine ⟨_,L,?_⟩
  intro x hx y hy h
  exact hx.symm.trans ((congrArg (fun p => g ((d p).val 0)) h).trans hy)

lemma noReflection (hs : SmoothCoordinates S c) (x y : ℝ)
    (h : ∀ u, c (x+u) = c (y-u)) : False := by
  let m := (x+y)/2
  obtain ⟨U,hU,hi⟩ := injectiveNear hs m
  have ha : Tendsto (fun z : ℝ => m+z) (𝓝 0) (𝓝 m) := by
    simpa using (show ContinuousAt (fun z : ℝ => m+z) 0 by fun_prop).tendsto
  have hb : Tendsto (fun z : ℝ => m-z) (𝓝 0) (𝓝 m) := by
    simpa using (show ContinuousAt (fun z : ℝ => m-z) 0 by fun_prop).tendsto
  have E : ∀ᶠ z : ℝ in 𝓝[>] 0, m+z ∈ U ∧ m-z ∈ U :=
    ((ha.eventually (eventually_mem_set.mpr hU)).and
      (hb.eventually (eventually_mem_set.mpr hU))).filter_mono nhdsWithin_le_nhds
  obtain ⟨z,⟨hz,hw⟩,hz'⟩ := (E.and self_mem_nhdsWithin).exists
  have eq := h (m+z-x)
  rw [show x+(m+z-x) = m+z by ring, show y-(m+z-x) = m-z by unfold m; ring] at eq
  have := hi hz hw eq
  change 0 < z at hz'
  linarith

lemma sameVelocity [T2Space M] (F : Frames A) (hc : Trajectory A c)
    (hs : SmoothCoordinates S c) (x y : ℝ) (eq : c x = c y) :
    (fun s => c (x+s)) = (fun s => c (y+s)) ∧ Function.Periodic c (y-x) := by
  obtain ⟨e,he,hm⟩ := F.cover (c x)
  obtain ⟨b,k,hk,X,H⟩ := local_line he (hc x) hm
  obtain ⟨a,l,hl,Y,G⟩ := local_line he (hc y) (eq ▸ hm)
  rw [eq,← Y] at X
  have aux (r : ℝ) (hr : |r| = 1) (h : k = l*r) (s : ℝ) :
      c (x+s) = c (y+r*s) := by
    have tx : Tendsto (fun z : ℝ => x+z) (𝓝 0) (𝓝 x) := by
      simpa using (show ContinuousAt (fun z : ℝ => x+z) 0 by fun_prop).tendsto
    have ty : Tendsto (fun z : ℝ => y+r*z) (𝓝 0) (𝓝 y) := by
      simpa using (show ContinuousAt (fun z : ℝ => y+r*z) 0 by fun_prop).tendsto
    have germ : (fun z => c (x+z)) =ᶠ[𝓝 0] fun z => c (y+r*z) := by
      filter_upwards [tx.eventually H,ty.eventually G] with z hz hw
      exact hz.trans ((congrArg e (show b+k*(x+z) = a+l*(y+r*z) by
        rw [mul_add,← add_assoc,X,h]; ring)).trans hw.symm)
    have left (t : ℝ) : Straight A (fun z => c (x+z)) t := by
      simpa using affine (hc (x+1*t)) x 1 t (by simp) rfl
    exact (unique F isPreconnected_univ (fun t _ => left t)
      (fun t _ => affine (hc (y+r*t)) y r t hr rfl)
      (mem_univ 0) germ s (mem_univ s)).eq_of_nhds
  have kl : k = l ∨ k = -l := abs_eq_abs.mp (hk.trans hl.symm)
  rcases kl with h|h
  · have E (z : ℝ) : c (x+z) = c (y+z) := by
      simpa using aux 1 (by simp) (by simp [h]) z
    refine ⟨funext E,fun t => ?_⟩
    convert (E (t-x)).symm using 2 <;> ring
  · exact (noReflection hs x y (fun z => by
      simpa [sub_eq_add_neg] using aux (-1) (by simp) (by simp [h]) z)).elim

def periods (c : ℝ → M) : AddSubgroup ℝ where
  carrier := {p | Function.Periodic c p}
  zero_mem' := by intro x; simp
  add_mem' := fun ha hb => Function.Periodic.add_period ha hb
  neg_mem' := fun ha => Function.Periodic.neg ha

lemma periodGroup (hs : SmoothCoordinates S c) :
    DiscreteTopology (periods c) ∧
      (periods c = ⊥ ∨ ∃ P : ℝ, 0 < P ∧ periods c = AddSubgroup.zmultiples P) := by
  obtain ⟨U,hU,hi⟩ := injectiveNear hs 0
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp hU
  have dis : Disjoint (periods c : Set ℝ) (Ioo 0 δ) := by
    apply disjoint_left.mpr
    intro p hp ht
    have h : Function.Periodic c p := hp
    have hm : p ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos ht.1]
      exact ht.2
    exact ht.1.ne' (hi (sub hm) (mem_of_mem_nhds hU) h.eq)
  obtain ⟨g,hg⟩ := (periods c).isAddCyclic_iff_exists_zmultiples_eq_top.mp
    (AddSubgroup.isAddCyclic_of_disjoint_Ioo_zero hδ dis)
  rw [← hg]
  refine ⟨inferInstance,?_⟩
  rcases lt_trichotomy g 0 with h|h|h
  · exact Or.inr ⟨-g,neg_pos.mpr h,AddSubgroup.zmultiples_neg.symm⟩
  · exact Or.inl (by simp [h])
  · exact Or.inr ⟨g,h,rfl⟩

lemma descend (hs : SmoothCoordinates S c) (hc : Continuous c)
    (ontoC : Function.Surjective c)
    (fib : ∀ x y, c x = c y → Function.Periodic c (y-x)) : Models S c := by
  have op := openCurve hs
  refine ⟨hs,?_⟩
  rcases (periodGroup hs).2 with h|⟨P,hP,h⟩
  · left
    have inj : Function.Injective c := by
      intro x y he
      have hm : y-x ∈ periods c := fib _ _ he
      rw [h,AddSubgroup.mem_bot] at hm
      exact (sub_eq_zero.mp hm).symm
    exact ⟨(Equiv.ofBijective c ⟨inj,ontoC⟩).toHomeomorphOfContinuousOpen hc op,rfl⟩
  right
  have per : Function.Periodic c P := by
    change P ∈ periods c
    rw [h]
    exact AddSubgroup.mem_zmultiples P
  let q : ℝ → AddCircle P := QuotientAddGroup.mk
  let g : AddCircle P → M := per.lift
  have sur : Function.Surjective q := QuotientAddGroup.mk_surjective
  have inj : Function.Injective g := by
    intro a b
    obtain ⟨x,rfl⟩ := sur a
    obtain ⟨y,rfl⟩ := sur b
    intro he
    apply QuotientAddGroup.eq.mpr
    rw [← h,add_comm,← sub_eq_add_neg]
    exact fib x y he
  have sg : Function.Surjective g := fun p => by
    obtain ⟨t,ht⟩ := ontoC p
    exact ⟨q t,ht⟩
  have hq : Topology.IsQuotientMap q :=
    QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples P)
  have cg : Continuous g := hq.continuous_iff.mpr hc
  have og : IsOpenMap g := by
    intro U ho
    have he : g '' U = c '' (q ⁻¹' U) := by
      change g '' U = (g ∘ q) '' (q ⁻¹' U)
      rw [image_comp,image_preimage_eq _ sur]
    rw [he]
    exact op _ (ho.preimage hq.continuous)
  exact ⟨P,hP,(Equiv.ofBijective g ⟨inj,sg⟩).toHomeomorphOfContinuousOpen cg og,fun _ => rfl⟩

theorem trajectory : JointTopology.One.trajectoryType.{u} := by
  intro a M _ _ S _ f A coverA chartsA flowA c hc
  let := S.topologicalManifold.hausdorff
  have F : Frames A := ⟨coverA,fun e he => (chartsA e he).2⟩
  have hs := coordinates F (S := S) (f := f) (fun e he => (chartsA e he).1) hc
  have vel := sameVelocity F hc hs
  exact ⟨vel,⟨periods c,fun _ => Iff.rfl,periodGroup hs⟩,
    descend hs (continuous_iff_continuousAt.mpr fun t => cont F (hc t))
      (flowA.2 c hc).1 (fun x y h => (vel x y h).2)⟩

theorem classification : JointTopology.One.classificationType.{u} := by
  intro a M _ _ S hb
  obtain ⟨_,_,f,_,_,_,A,coverA,chartsA,flowA⟩ := arclength S hb
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨e,he,hm⟩ := coverA p
  obtain ⟨c,⟨hc,_⟩,_⟩ := flowA.1 e he _ (e.map_target hm) 1 (by simp)
  exact ⟨c,(trajectory S hb f A coverA chartsA flowA c hc).2.2⟩

end
end JointTopology.DOne
