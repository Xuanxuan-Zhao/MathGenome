import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMovePoints
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Module

namespace JointTopology.MovePoints
open SmoothManifolds Set Filter Topology
open scoped NNReal ContDiff
noncomputable section
universe u
variable {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]

private theorem perturb {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : E → E} {C : ℝ≥0} (hg : ContDiff ℝ ∞ g)
    (hl : LipschitzWith C g) (hc : C < 1) :
    ∃ f : E ≃ₜ E, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧ ∀ x, f x = x + g x := by
  let e := ContinuousLinearEquiv.refl ℝ E
  have ha : ApproximatesLinearOn (fun x => x + g x) (e : E →L[ℝ] E) univ C := by
    intro x _ y _
    change ‖x + g x - (y + g y) - (x - y)‖ ≤ _
    rw [show x + g x - (y + g y) - (x - y) = g x - g y by abel]
    simpa only [dist_eq_norm] using hl.dist_le_mul x y
  have hb : Subsingleton E ∨ C < ‖(e.symm : E →L[ℝ] E)‖₊⁻¹ := by
    cases subsingleton_or_nontrivial E with
    | inl h => exact .inl h
    | inr h =>
      right
      change C < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
      simpa using hc
  let f := ha.toHomeomorph _ hb
  have hf : ContDiff ℝ ∞ f := contDiff_id.add hg
  refine ⟨f,hf,contDiff_iff_contDiffAt.mpr fun x => ?_, fun _ => rfl⟩
  let D := fderiv ℝ g (f.symm x)
  have hd : ‖D‖₊ < 1 :=
    lt_of_le_of_lt (show ‖D‖₊ ≤ C from NNReal.coe_le_coe.mp
      (norm_fderiv_le_of_lipschitz ℝ hl)) hc
  let L := ContinuousLinearMap.id ℝ E + D
  have hi : Function.Injective L :=
    (isometry_id.antilipschitzWith.add_lipschitzWith D.lipschitzWith (by simpa using hd)).injective
  let A := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hd' : HasFDerivAt f (A : E →L[ℝ] E) (f.symm x) :=
    (hasFDerivAt_id _).add ((hg.differentiable (by simp) _).hasFDerivAt)
  exact f.toOpenPartialHomeomorph.contDiffAt_symm (mem_univ x) hd' hf.contDiffAt

private theorem small {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} {x : E} (hu : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∃ f : E ≃ₜ E, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧ f x = y ∧
      ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧ ∀ z ∉ K, f z = z := by
  obtain ⟨b,hs,hk,hb,_,hx⟩ := exists_contDiff_tsupport_subset (n := ⊤) hu
  obtain ⟨C,hC⟩ := hb.lipschitzWith_of_hasCompactSupport hk (by simp)
  have ht : Continuous (fun y => C * ‖y - x‖₊) := by fun_prop
  filter_upwards [ht.continuousAt.eventually (gt_mem_nhds
    (show C * ‖x - x‖₊ < 1 by simp))] with y hy
  have hl : LipschitzWith (C * ‖y - x‖₊) (fun z => b z • (y - x)) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm, NNReal.coe_mul,
      coe_nnnorm, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hC.dist_le_mul p q) (norm_nonneg _)
  obtain ⟨f,hf,hg,he⟩ := perturb (hb.smul contDiff_const) hl hy
  refine ⟨f,hf,hg,by simp [he,hx],_,hk,hs,fun z hz => ?_⟩
  simp [he, image_eq_zero_of_notMem_tsupport hz]

abbrev Space (n : ℕ) := ModelData.Euclidean n
abbrev Coord (n : ℕ) := ModelData.ModelSpace n .euclidean
abbrev chartE (c : ModelChart n .euclidean M) : OpenPartialHomeomorph M (Space n) :=
  c.trans (Homeomorph.Set.univ (Space n)).toOpenPartialHomeomorph

private theorem src (c : ModelChart n .euclidean M) : (chartE c).source = c.source := by
  ext x
  exact ⟨fun h => h.1, fun h => ⟨h,trivial⟩⟩

private theorem liftMotion (S : Manifold n .euclidean M) (c : ModelChart n .euclidean M)
    (hc : c ∈ S.smoothStructure.val) (U : Set M) (x y : M)
    (hx : x ∈ (chartE c).source) (hy : y ∈ (chartE c).source)
    (f : Space n ≃ₜ Space n) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ f.symm)
    (he : f (chartE c x) = chartE c y)
    (K : Set (Space n)) (hk : IsCompact K) (hs : K ⊆ (chartE c).target)
    (hu : MapsTo (chartE c).symm K U) (hfix : ∀ z ∉ K, f z = z) :
    Motion S U x y := by
  classical
  let := S.topologicalManifold.hausdorff
  let d := chartE c
  let L := d.symm '' K
  have hl : IsCompact L := hk.image_of_continuousOn (d.continuousOn_symm.mono hs)
  let lift := fun (g : Space n ≃ₜ Space n) (p : M) =>
    if p ∈ d.source then d.symm (g (d p)) else p
  have aux (g : Space n ≃ₜ Space n) (h : ContDiff ℝ ∞ g) (fix : ∀ z ∉ K, g z = z) :
      IsSmooth S S (lift g) ∧ (∀ p ∉ L, lift g p = p) ∧
        Function.LeftInverse (lift g.symm) (lift g) := by
    have ht (p) (hp : p ∈ d.source) : g (d p) ∈ d.target := by
      by_contra hn
      have eq := g.injective (fix _ (mt (@hs _) hn))
      exact hn (eq.symm ▸ d.map_source hp)
    have ha (p) (hp : p ∈ d.source) : lift g p ∈ d.source ∧ d (lift g p) = g (d p) := by
      simp only [lift, ite_eq_left hp]
      exact ⟨d.map_target (ht p hp), d.right_inv (ht p hp)⟩
    have hfix' (p) (hp : p ∉ L) : lift g p = p := by
      by_cases hps : p ∈ d.source
      · have hn : d p ∉ K := fun h => hp ⟨_,h,d.left_inv hps⟩
        simp only [lift, ite_eq_left hps, fix _ hn, d.left_inv hps]
      · exact ite_eq_right hps
    refine ⟨?_,hfix',?_⟩
    · intro p
      by_cases hp : p ∈ d.source
      · apply (manifoldContDiffAt_iff_oneChart _ _ _ S.smoothStructure.property.1
          S.smoothStructure.property.1 _ _).mpr
        refine ⟨?_,c,hc,c,hc,hp.1,(ha p hp).1.1,univ,isOpen_univ,trivial,g,h.contDiffOn,?_⟩
        · apply ((d.symm.continuousAt (ht p hp)).comp (f := g ∘ d)
            (g.continuous.continuousAt.comp (f := d) (d.continuousAt hp))).congr
          filter_upwards [d.open_source.mem_nhds hp] with q hq
          exact (ite_eq_left hq).symm
        · filter_upwards [d.open_source.mem_nhds hp] with q hq
          exact (ha q hq).2.symm
      · have hn : p ∉ L := by
          rintro ⟨z,hz,rfl⟩
          exact hp (d.map_target (hs hz))
        apply manifoldContDiffAt_congr (manifoldContDiff_id _ _ S.smoothStructure.property.1 p)
        filter_upwards [hl.isClosed.isOpen_compl.mem_nhds hn] with q hq
        exact (hfix' q hq).symm
    · intro p
      by_cases hp : p ∈ d.source
      · obtain ⟨hm,heq⟩ := ha p hp
        change (if lift g p ∈ d.source then _ else _) = _
        rw [ite_eq_left hm, heq, g.symm_apply_apply, d.left_inv hp]
      · simp [lift,hp]
  obtain ⟨hsf,hff,hi⟩ := aux f hf hfix
  obtain ⟨hsg,_,hj⟩ := aux f.symm hg (fun z hz => f.injective (by rw [f.apply_symm_apply,hfix z hz]))
  refine ⟨_,⟨hsf,_,hsg,hi,hj⟩,?_,L,hl,hu.image_subset,hff⟩
  exact (ite_eq_left hx).trans ((congrArg d.symm he).trans (d.left_inv hy))

private theorem inChart (S : Manifold n .euclidean M) {U : Set M} (ho : IsOpen U)
    (x : M) (hx : x ∈ U) : ∀ᶠ y in 𝓝 x, Motion S U x y := by
  obtain ⟨c,hc,hp⟩ := S.smoothStructure.property.1.1 x
  let d := chartE c
  have hd : x ∈ d.source := ⟨hp,trivial⟩
  have hn : d.target ∩ d.symm ⁻¹' U ∈ 𝓝 (d x) :=
    inter_mem (d.open_target.mem_nhds (d.map_source hd))
      ((d.symm.continuousAt (d.map_source hd)).preimage_mem_nhds
        (ho.mem_nhds (by rwa [d.left_inv hd])))
  filter_upwards [d.open_source.mem_nhds hd, (d.continuousAt hd).eventually (small hn)] with y hy h
  obtain ⟨f,hf,hg,he,K,hk,hs,hfix⟩ := h
  exact liftMotion S c hc U x y hd hy f hf hg he K hk
    (fun _ h => (hs h).1) (fun _ h => (hs h).2) hfix

private theorem Motion.trans {S : Manifold n k M} {U : Set M} {x y z : M}
    (h : Motion S U x y) (h' : Motion S U y z) : Motion S U x z := by
  obtain ⟨f,⟨hf,g,hg,hgf,hfg⟩,he,K,hK,hs,hfix⟩ := h
  obtain ⟨a,⟨ha,b,hb,hba,hab⟩,he',L,hL,ht,hfix'⟩ := h'
  have comp := manifoldContDiff_comp (⊤ : ℕ∞) S.smoothStructure.val S.smoothStructure.val
    S.smoothStructure.val S.smoothStructure.property.1.1
  refine ⟨a ∘ f,⟨comp f a hf ha,g ∘ b,comp b g hb hg,hba.comp hgf,?_
    ⟩,by simp [he,he'], K ∪ L,hK.union hL,union_subset hs ht,fun p hp => ?_⟩
  · intro p
    simp only [Function.comp_apply,hfg (b p),hab p]
  · rw [Function.comp_apply,hfix p (fun h => hp (.inl h)),hfix' p (fun h => hp (.inr h))]

private theorem Motion.symm {S : Manifold n k M} {U : Set M} {x y : M}
    (h : Motion S U x y) : Motion S U y x := by
  obtain ⟨f,⟨hf,g,hg,hgf,hfg⟩,rfl,K,hK,hs,hfix⟩ := h
  exact ⟨g,⟨hg,f,hf,hfg,hgf⟩,hgf x,K,hK,hs,fun p hp =>
    (congrArg g (hfix p hp)).symm.trans (hgf p)⟩

private theorem nearby (S : Manifold n k M) (hb : IsBoundaryless S)
    {U : Set M} (ho : IsOpen U) (x : M) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, Motion S U x y := by
  obtain ⟨E,hSE,hES⟩ := exists_boundaryless_euclidean_smoothManifold S hb
  have changeModel (f : M → M) (hf : IsSmooth E E f) : IsSmooth S S f :=
    manifoldContDiff_comp _ _ _ _ E.smoothStructure.property.1.1 f id
      (manifoldContDiff_comp _ _ _ _ E.smoothStructure.property.1.1 _ _ hSE hf) hES
  filter_upwards [inChart E ho x hx] with y h
  obtain ⟨f,⟨hf,g,hg,hi,hj⟩,he,hk⟩ := h
  exact ⟨f,⟨changeModel f hf,g,changeModel g hg,hi,hj⟩,he,hk⟩

theorem localMotion : localMotionType.{u} := by
  intro n k M _ S hb U ho hc x hx y hy
  exact hc.induction₂ (Motion S U) (fun p hp => (nearby S hb ho p hp).filter_mono
    nhdsWithin_le_nhds) (fun _ _ _ _ _ _ => Motion.trans) (fun _ _ _ _ => Motion.symm) hx hy

private theorem shift (c : ModelChart n .euclidean M) {x : M} (hx : x ∈ c.source)
    {U : Set M} (hu : U ∈ 𝓝 x) (i : Fin n) (a : ℝ) :
    ∃ y ∈ U, (c y).val i ≠ a := by
  by_cases h : (c x).val i = a
  · let d := chartE c
    have hp : x ∈ d.source := ⟨hx,trivial⟩
    let b : ℝ → Space n := fun t j => d x j + t
    have ht : Tendsto b (𝓝[>] 0) (𝓝 (d x)) := by
      have hb : Continuous b := by unfold b; fun_prop
      have he : b 0 = d x := by ext; simp [b]
      exact he ▸ (show Tendsto b (𝓝[>] 0) (𝓝 (b 0)) from hb.continuousWithinAt)
    have hn := d.map_source hp
    have hw : d.symm ⁻¹' U ∈ 𝓝 (d x) := (d.symm.continuousAt hn).preimage_mem_nhds
      (show U ∈ 𝓝 (d.symm (d x)) by rwa [d.left_inv hp])
    obtain ⟨t,ht',hz,hw⟩ := Filter.nonempty_of_mem (inter_mem self_mem_nhdsWithin
      (ht (inter_mem (d.open_target.mem_nhds hn) hw)))
    refine ⟨d.symm (b t),hw,?_⟩
    change d (d.symm (b t)) i ≠ a
    rw [d.right_inv hz]
    change (c x).val i + t ≠ a
    rw [h]
    exact (lt_add_of_pos_right a ht').ne'
  · exact ⟨x,mem_of_mem_nhds hu,h⟩

theorem offPlane : offPlaneType.{u} := by
  intro n M _ S c _ U ho hs x hx i a
  obtain ⟨y,⟨hy,hm⟩,he⟩ := shift c (hs hx)
    (inter_mem (ho.mem_nhds hx) (inChart S ho x hx)) i a
  exact ⟨y,hy,he,hm⟩

private theorem punctured (S : Manifold n .euclidean M) (hn : 2 ≤ n)
    {V : Set M} (ho : IsOpen V) {x : M} (hx : x ∈ V) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧ IsPreconnected (W \ {x}) := by
  obtain ⟨c,_,hc⟩ := S.smoothStructure.property.1.1 x
  let d := chartE c
  have hp : x ∈ d.source := ⟨hc,trivial⟩
  have ht := d.map_source hp
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (d.open_target.mem_nhds ht)
      ((d.symm.continuousAt ht).preimage_mem_nhds (ho.mem_nhds (by rwa [d.left_inv hp]))))
  let b : OpenPartialHomeomorph (Space n) (Space n) := .univBall (d x) r
  have bs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have bt : b.target = Metric.ball (d x) r := OpenPartialHomeomorph.univBall_target _ hr
  let e := b.trans d.symm
  have es : ∀ z, z ∈ e.source := by
    intro z
    have hz : z ∈ b.source := bs.symm ▸ mem_univ z
    exact ⟨hz,(hs (bt ▸ b.map_source hz)).1⟩
  have ex : x ∈ e.target := ⟨hp,by change d x ∈ b.target; rw [bt]; exact Metric.mem_ball_self hr⟩
  refine ⟨e.target,e.open_target,ex,?_,?_⟩
  · intro y hy
    have hy' : d y ∈ b.target := hy.2
    rw [bt] at hy'
    have h := (hs hy').2
    change d.symm (d y) ∈ V at h
    rwa [d.left_inv hy.1] at h
  · have rank : 1 < Module.rank ℝ (Space n) :=
      Module.one_lt_rank_of_one_lt_finrank (by simpa [Space,ModelData.Euclidean] using
        (show 1 < n from hn))
    have eq : e.target \ {x} = e '' {e.symm x}ᶜ := by
      ext y
      constructor
      · rintro ⟨hy,hne⟩
        refine ⟨e.symm y,fun he => hne ?_,e.right_inv hy⟩
        exact e.symm.injOn hy ex he
      · rintro ⟨z,hz,rfl⟩
        exact ⟨e.map_source (es z),fun h => hz ((e.left_inv (es z)).symm.trans
          (congrArg e.symm h))⟩
    rw [eq]
    exact (isPathConnected_compl_singleton_of_one_lt_rank rank _).isConnected.isPreconnected.image
      e (e.continuousOn.mono (fun z _ => es z))

private theorem removePoint [T1Space M] (S : Manifold n .euclidean M) (hn : 2 ≤ n)
    {V : Set M} (ho : IsOpen V) (hv : IsPreconnected V) (x : M) :
    IsPreconnected (V \ {x}) := by
  by_cases hx : x ∈ V
  · obtain ⟨W,hw,hxw,hsub,hc⟩ := punctured S hn ho hx
    intro u v hu hv' hcov h1 h2
    let a := u \ {x}
    let b := v \ {x}
    have ha : IsOpen a := hu.sdiff isClosed_singleton
    have hb : IsOpen b := hv'.sdiff isClosed_singleton
    by_contra he
    have hs : W \ {x} ⊆ a ∪ b := by
      rintro z ⟨hz,hne⟩
      exact (hcov ⟨hsub hz,hne⟩).imp (fun h => ⟨h,hne⟩) (fun h => ⟨h,hne⟩)
    have hd : (W \ {x}) ∩ (a ∩ b) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro z ⟨⟨hz,hne⟩,⟨hu',_⟩,⟨hv'',_⟩⟩
      exact he ⟨z,⟨hsub hz,hne⟩,hu',hv''⟩
    have hA : (V ∩ a).Nonempty := by
      obtain ⟨z,⟨hz,hnz⟩,hzu⟩ := h1
      exact ⟨z,hz,hzu,hnz⟩
    have hB : (V ∩ b).Nonempty := by
      obtain ⟨z,⟨hz,hnz⟩,hzv⟩ := h2
      exact ⟨z,hz,hzv,hnz⟩
    rcases isPreconnected_iff_subset_of_disjoint.mp hc a b ha hb hs hd with hh|hh
    · obtain ⟨z,hz,hza,hzb⟩ := hv (a ∪ W) b (ha.union hw) hb
        (by
          intro p hp
          by_cases h : p = x
          · exact .inl (.inr (h.symm ▸ hxw))
          exact (hcov ⟨hp,h⟩).imp (fun h' => .inl ⟨h',h⟩) (fun h' => ⟨h',h⟩)) (hA.mono (inter_subset_inter_right _ subset_union_left)) hB
      have h : z ∈ a := hza.elim id (fun h => hh ⟨h,hzb.2⟩)
      exact he ⟨z,⟨hz,h.2⟩,h.1,hzb.1⟩
    · obtain ⟨z,hz,hza,hzb⟩ := hv a (b ∪ W) ha (hb.union hw)
        (by
          intro p hp
          by_cases h : p = x
          · exact .inr (.inr (h.symm ▸ hxw))
          exact (hcov ⟨hp,h⟩).imp (fun h' => ⟨h',h⟩) (fun h' => .inl ⟨h',h⟩)) hA (hB.mono (inter_subset_inter_right _ subset_union_left))
      have h : z ∈ b := hzb.elim id (fun h => hh ⟨h,hza.2⟩)
      exact he ⟨z,⟨hz,h.2⟩,hza.1,h.1⟩
  · rwa [show V \ {x} = V by ext; grind]

theorem finiteMotion : finiteMotionType.{u} := by
  intro n k M _ _ S hb hn A ha x hx y hy
  let := S.topologicalManifold.hausdorff
  obtain ⟨E,_,_⟩ := exists_boundaryless_euclidean_smoothManifold S hb
  have aux (B : Set M) (hB : B.Finite) : IsPreconnected Bᶜ := by
    induction B, hB using Set.Finite.induction_on with
    | empty => simpa using (isPreconnected_univ : IsPreconnected (univ : Set M))
    | @insert p B _ hB ih =>
      rw [show (insert p B)ᶜ = Bᶜ \ {p} by ext; grind]
      exact removePoint E hn hB.isClosed.isOpen_compl ih p
  exact localMotion S hb _ ha.isClosed.isOpen_compl (aux A ha) x hx y hy

theorem enclosingBall : enclosingBallType.{u} := by
  intro n k M _ _ S hb hn A ha x hx y hy hxy
  let := S.topologicalManifold.hausdorff
  obtain ⟨E,hSE,hES⟩ := exists_boundaryless_euclidean_smoothManifold S hb
  obtain ⟨c,hc,hp⟩ := E.smoothStructure.property.1.1 x
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let d := (chartE c).trans e.toHomeomorph.toOpenPartialHomeomorph
  have hd : x ∈ d.source := ⟨⟨hp,trivial⟩,trivial⟩
  have ht := d.map_source hd
  have hn' : d.target ∩ d.symm ⁻¹' Aᶜ ∈ 𝓝 (d x) :=
    inter_mem (d.open_target.mem_nhds ht)
      ((d.symm.continuousAt ht).preimage_mem_nhds
        (ha.isClosed.isOpen_compl.mem_nhds (by rw [d.left_inv hd]; exact hx)))
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn'
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨z,⟨hz,hball⟩,hne⟩ := shift c hp
    (inter_mem (d.open_source.mem_nhds hd)
      ((d.continuousAt hd).preimage_mem_nhds (Metric.ball_mem_nhds (d x) hr))) i ((c x).val i)
  have hza : z ∉ A := by
    have h : d.symm (d z) ∈ Aᶜ := (hs (Metric.ball_subset_closedBall hball)).2
    rwa [d.left_inv hz] at h
  obtain ⟨f,hf,hfz,K,_,hK,hfix⟩ := finiteMotion S hb hn (insert x A) (ha.insert x)
    y (by simp [hy,hxy.symm]) z (by simp [hza,show z ≠ x from fun h => hne (by rw [h])])
  have hfixed (p) (h : p ∈ insert x A) : f p = p :=
    hfix p (fun h' => hK h' h)
  refine ⟨E,hSE,hES,c,hc,f,hf,r,hr,hfixed x (mem_insert _ _),hp,by rw [hfz]; exact hz.1.1,?_⟩
  rw [hfz]
  refine ⟨hball,fun w hw => ?_⟩
  obtain ⟨hwt,hwa⟩ := hs (show e w.val ∈ Metric.closedBall (d x) r from hw)
  have eq : e.symm (e w.val) = w.val := e.symm_apply_apply _
  have heq : (⟨e.symm (e w.val),trivial⟩ : Coord n) = w := Subtype.ext eq
  have hc' : (⟨e.symm (e w.val),trivial⟩ : Coord n) ∈ c.target := hwt.2.2
  change c.symm (⟨e.symm (e w.val),trivial⟩ : Coord n) ∉ A at hwa
  rw [heq] at hc' hwa
  refine ⟨hc',fun p ha' h => hwa ?_⟩
  rwa [← h,hfixed p (mem_insert_of_mem _ ha')]

end
end JointTopology.MovePoints
