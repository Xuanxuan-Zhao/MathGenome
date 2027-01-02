import Mathlib.Analysis.Calculus.Deriv.Star
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.UnivalentHolomorphicInverse
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.AbsMax
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch12.RiemannMapping
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.HarmonicReflection
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.LocalConjugateRegularity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandlePlaneDisk
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Applications.InvarianceDomain
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Connected.Clopen

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original
open JointTopology HandleData Topology Set Filter

namespace Disk

variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  {f F : X → Plane} {K : Set X}

private def good (f F : X → Plane) (y : Plane) : Prop :=
  (y ∈ range f ↔ y ∈ range F) ∧ ∀ x z, F x = y → F z = y → x = z

omit [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] in
private lemma outside (hf : Function.Injective f) (h : ∀ x ∉ K, F x = f x)
    {y} (a : y ∉ f '' K) (b : y ∉ F '' K) : good f F y := by
  have e : ∀ x, F x = y → f x = y := fun x hx =>
    (h x (fun m => b ⟨x,m,hx⟩)).symm.trans hx
  refine ⟨⟨?_,?_⟩,fun x z hx hz => hf ((e x hx).trans (e z hz).symm)⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,(h x (fun m => a ⟨x,m,hx⟩)).trans hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,e x hx⟩

private lemma stable (hf : IsOpenEmbedding f) (hF : IsLocalHomeomorph F)
    (ck : IsCompact K) (h : ∀ x ∉ K, F x = f x) (y : Plane) :
    ∀ᶠ z in 𝓝 y, good f F z ↔ good f F y := by
  classical
  by_cases a : y ∈ range f
  · obtain ⟨p,rfl⟩ := a
    obtain ⟨L,cL,iL,_⟩ := exists_compact_between (ck.insert p) isOpen_univ (subset_univ _)
    have near : ∀ᶠ z in 𝓝 (f p), z ∈ f '' L :=
      hf.isOpenMap.image_mem_nhds (mem_interior_iff_mem_nhds.mp (iL (mem_insert _ _)))
    have bound : ∀ z ∈ f '' L, ∀ x, F x = z → x ∈ L := by
      rintro _ ⟨w,m,rfl⟩ x e
      by_cases k : x ∈ K
      · exact interior_subset (iL (mem_insert_of_mem _ k))
      · exact hf.injective ((h x k).symm.trans e) |>.symm ▸ m
    by_cases b : good f F (f p)
    · obtain ⟨x,hx⟩ := b.1.mp ⟨p,rfl⟩
      obtain ⟨V,o,m,j⟩ := hF.isLocallyInjective x
      have n : f p ∉ F '' (L \ V) := by
        rintro ⟨w,mw,ew⟩
        exact mw.2 (b.2 x w hx ew ▸ m)
      have t : F '' V ∈ 𝓝 (f p) := hx ▸ hF.isOpenMap.image_mem_nhds (o.mem_nhds m)
      filter_upwards [near,t,((cL.diff o).image hF.continuous).isClosed.isOpen_compl.mem_nhds n]
        with z mz vz nz
      have v : ∀ w, F w = z → w ∈ V := by
        intro w e
        by_contra bad
        exact nz ⟨w,⟨bound z mz w e,bad⟩,e⟩
      exact iff_of_true ⟨iff_of_true (image_subset_range _ _ mz) (image_subset_range _ _ vz),
        fun w u ew eu => j (v w ew) (v u eu) (ew.trans eu.symm)⟩ b
    · by_cases d : f p ∈ range F
      · obtain ⟨x,hx⟩ := d
        have ex : ∃ w, F w = f p ∧ x ≠ w := by
          by_contra! e
          exact b ⟨iff_of_true ⟨p,rfl⟩ ⟨x,hx⟩,fun u v hu hv => (e u hu).symm.trans (e v hv)⟩
        obtain ⟨w,hw,ne⟩ := ex
        obtain ⟨V,W,ov,ow,mv,mw,dis⟩ := t2_separation ne
        have t : F '' V ∈ 𝓝 (f p) := hx ▸ hF.isOpenMap.image_mem_nhds (ov.mem_nhds mv)
        have s : F '' W ∈ 𝓝 (f p) := hw ▸ hF.isOpenMap.image_mem_nhds (ow.mem_nhds mw)
        filter_upwards [t,s] with z vz wz
        obtain ⟨u,mu,eu⟩ := vz
        obtain ⟨v,mv',ev⟩ := wz
        exact iff_of_false (fun q => Set.disjoint_left.mp dis mu ((q.2 u v eu ev).symm ▸ mv')) b
      · have n : f p ∉ F '' L := fun m => d (image_subset_range _ _ m)
        filter_upwards [near,(cL.image hF.continuous).isClosed.isOpen_compl.mem_nhds n] with z mz nz
        refine iff_of_false (fun q => ?_) b
        obtain ⟨w,e⟩ := q.1.mp (image_subset_range _ _ mz)
        exact nz ⟨w,bound z mz w e,e⟩
  · obtain ⟨L,cL,iL,_⟩ := exists_compact_between ck isOpen_univ (subset_univ _)
    have n : y ∉ f '' L := fun m => a (image_subset_range _ _ m)
    have near := (cL.image hf.continuous).isClosed.isOpen_compl.mem_nhds n
    by_cases d : y ∈ range F
    · obtain ⟨x,rfl⟩ := d
      have m : x ∈ K := by
        by_contra k
        exact a ⟨x,(h x k).symm⟩
      filter_upwards [near,hF.isOpenMap.image_mem_nhds (isOpen_interior.mem_nhds (iL m))]
        with z nz vz
      obtain ⟨w,mw,ew⟩ := vz
      refine iff_of_false (fun q => ?_) (fun q => a (q.1.mpr ⟨x,rfl⟩))
      obtain ⟨u,eu⟩ := q.1.mpr ⟨w,ew⟩
      have k : u ∉ K := fun ku => nz ⟨u,interior_subset (iL ku),eu⟩
      exact nz ⟨u,(q.2 w u ew ((h u k).trans eu)) ▸ interior_subset mw,eu⟩
    · have t : y ∉ F '' K := fun m => d (image_subset_range _ _ m)
      filter_upwards [near,(ck.image hF.continuous).isClosed.isOpen_compl.mem_nhds t] with z nz tz
      have sub : K ⊆ L := iL.trans interior_subset
      exact iff_of_true (outside hf.injective h (fun m => nz (image_mono sub m)) tz)
        (outside hf.injective h (fun m => n (image_mono sub m)) t)

/-- A compactly supported change through local homeomorphisms preserves the image
and gives a change of parameter even if the original embedding is not proper. -/
lemma reparametrize (hf : IsOpenEmbedding f) (hF : IsLocalHomeomorph F)
    (ck : IsCompact K) (h : ∀ x ∉ K, F x = f x) :
    ∃ g : X ≃ₜ X, (∀ x ∉ K, g x = x) ∧ ∀ x, f (g x) = F x := by
  let G := {y | good f F y}
  have cl : IsClopen G := by
    constructor
    swap
    · apply isOpen_iff_mem_nhds.mpr
      intro y hy
      filter_upwards [stable hf hF ck h y] with z hz using hz.mpr hy
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro y hy
      filter_upwards [stable hf hF ck h y] with z hz using fun m => hy (hz.mp m)
  have ne : G.Nonempty := by
    obtain ⟨y,m⟩ := (Set.ne_univ_iff_exists_notMem _).mp
      ((ck.image hf.continuous).union (ck.image hF.continuous)).ne_univ
    exact ⟨y,outside hf.injective h (fun t => m (.inl t)) (fun t => m (.inr t))⟩
  have allG (y) : good f F y := show y ∈ G from cl.eq_univ ne ▸ mem_univ y
  have inj : Function.Injective F := fun x z e => (allG (F z)).2 x z e rfl
  have eq : range F = range f := Set.ext fun y => (allG y).1.symm
  let E := (IsOpenEmbedding.of_continuous_injective_isOpenMap hF.continuous inj
    hF.isOpenMap).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr eq)
  let g := E.trans hf.isEmbedding.toHomeomorph.symm
  have ge (x) : f (g x) = F x :=
    congrArg Subtype.val (hf.isEmbedding.toHomeomorph.apply_symm_apply (E x))
  exact ⟨g,fun x m => hf.injective ((ge x).trans (h x m)),ge⟩

lemma open_plane {U : Set Plane} (o : IsOpen U) {e : U → Plane}
    (he : IsEmbedding e) : IsOpenEmbedding e := by
  let c : Plane ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := Plane)
      (F := EuclideanSpace ℝ (Fin 2)) (by simp [Plane,Module.finrank_prod])).toHomeomorph
  let V := c.symm ⁻¹' U
  let j : V → U := fun z => ⟨c.symm z.val,z.property⟩
  have cj : Continuous j := (c.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have ij : Function.Injective j := fun _ _ h =>
    Subtype.ext (c.symm.injective (congrArg Subtype.val h))
  have sj : Function.Surjective j := by
    intro x
    exact ⟨⟨c x.val,show c.symm (c x.val) ∈ U by simp⟩,
      Subtype.ext (c.symm_apply_apply _)⟩
  have op := (P202.InvarianceDomain.invarianceDomain 2 (by decide) V
    (o.preimage c.symm.continuous) (c ∘ e ∘ j)
    (c.continuous.comp (he.continuous.comp cj)) (c.injective.comp (he.injective.comp ij))).1
  have oe : IsOpenMap (e ∘ j) := by
    simpa only [← Function.comp_assoc,Homeomorph.symm_comp_self,Function.id_comp] using
      c.symm.isOpenMap.comp op
  exact .of_continuous_injective_isOpenMap he.continuous he.injective (.of_comp cj sj oe)

open scoped ContDiff
open SmoothManifolds

variable {U B : Set Plane} {H : Plane → Plane}

/-- Analytic conditions on a filling, with no global injectivity requirement. -/
def Regular (U : Set Plane) (H : Plane → Plane) : Prop :=
  ContDiffOn ℝ ∞ H U ∧ ∀ x ∈ U, ∃ D : Plane ≃L[ℝ] Plane, HasFDerivAt H (D : Plane →L[ℝ] Plane) x

lemma Regular.localHomeo (r : Regular U H) (o : IsOpen U) :
    IsLocalHomeomorph (H ∘ (Subtype.val : U → Plane)) := by
  have h : IsLocalHomeomorphOn H U := by
    intro x m
    obtain ⟨D,d⟩ := r.2 x m
    have s := r.1.contDiffAt (o.mem_nhds m)
    exact ⟨s.toOpenPartialHomeomorph H d (by simp),
      s.mem_toOpenPartialHomeomorph_source d (by simp),rfl⟩
  exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    (h.comp o.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      (fun x _ => x.property))

lemma Regular.inverse (r : Regular U H) (o : IsOpen U) (j : InjOn H U)
    (x : U) : ∃ (V : Set Plane) (J : Plane → Plane), IsOpen V ∧ H x.val ∈ V ∧
      ContDiffOn ℝ ∞ J V ∧ ∀ y : U, H y.val ∈ V → J (H y.val) = y.val := by
  obtain ⟨D,d⟩ := r.2 x x.property
  have s := r.1.contDiffAt (o.mem_nhds x.property)
  let e := s.toOpenPartialHomeomorph H d (by simp)
  have m : x.val ∈ e.source := s.mem_toOpenPartialHomeomorph_source d (by simp)
  refine ⟨e.target ∩ e.symm ⁻¹' U,e.symm,
    e.continuousOn_invFun.isOpen_inter_preimage e.open_target o,
    ⟨e.map_source m,show e.symm (e x.val) ∈ U by rw [e.left_inv m]; exact x.property⟩,?_,?_⟩
  · intro y hy
    obtain ⟨A,a⟩ := r.2 _ hy.2
    exact (e.contDiffAt_symm hy.1 a (r.1.contDiffAt (o.mem_nhds hy.2))).contDiffWithinAt
  · intro y hy
    exact j hy.2 y.property (e.right_inv hy.1)

lemma Regular.plots (r : Regular U H) (o : IsOpen U) (j : InjOn H U)
    {u : U → B} (e : ∀ y, (u y).val = H y.val) (x : U) :
    matchesAt (ambient Subtype.val) (ambient Subtype.val) u x := by
  intro n A p z ez
  constructor
  · intro hp
    obtain ⟨W,w,m,g,s,t⟩ := Surgery.Radial.ambient_comp hp o (p z).property r.1
    exact ⟨W,w,m,g,s,t.mono fun y hy => hy.trans (e (p y)).symm⟩
  · intro hp
    obtain ⟨V,J,v,m,s,t⟩ := r.inverse o j x
    have h : (u (p z)).val ∈ V := by rw [ez,e]; exact m
    obtain ⟨W,w,m',g,s',t'⟩ := Surgery.Radial.ambient_comp hp v h s
    obtain ⟨A',oa,ma,k,sk,tk⟩ := hp
    have c : ContinuousAt (Subtype.val ∘ u ∘ p) z :=
      ((sk.contDiffAt (oa.mem_nhds ma)).continuousAt.comp continuous_subtype_val.continuousAt).congr tk
    refine ⟨W,w,m',g,s',?_⟩
    filter_upwards [t',c (v.mem_nhds h)] with y hy my
    change (u (p y)).val ∈ V at my
    change g y.val = J (u (p y)).val at hy
    rw [e] at my hy
    exact hy.trans (t (p y) my)

/-- A smooth map into the plane with invertible differential extending the collar
is enough. Its range and its action on arbitrary subset plots follow automatically. -/
lemma of_regular (o : IsOpen U) {u : U → B} (hu : IsEmbedding u)
    (r : Regular U H) (K : Set Plane) (ck : IsCompact K) (sub : K ⊆ U)
    (h : ∀ x : U, x.val ∉ K → H x.val = (u x).val) :
    ∃ (g : U ≃ₜ U) (L : Set Plane), IsCompact L ∧ L ⊆ U ∧
      (∀ x : U, x.val ∉ L → g x = x) ∧
      ∀ x : U, matchesAt (ambient Subtype.val) (ambient Subtype.val) (u ∘ g) x := by
  let := o.locallyCompactSpace
  have compact : IsCompact ((Subtype.val : U → Plane) ⁻¹' K) := by
    rw [Subtype.isCompact_iff,image_preimage_eq_inter_range,Subtype.range_val,
      inter_eq_self_of_subset_left sub]
    exact ck
  have emb := open_plane o (IsEmbedding.subtypeVal.comp hu)
  obtain ⟨g,fixed,e⟩ := reparametrize emb (r.localHomeo o) compact h
  have inj : InjOn H U := by
    intro x mx y my eq
    have t := (e ⟨x,mx⟩).trans (eq.trans (e ⟨y,my⟩).symm)
    exact congrArg Subtype.val (g.injective (emb.injective t))
  exact ⟨g,K,ck,sub,fixed,r.plots o inj e⟩

omit [T2Space X] [LocallyCompactSpace X] in
lemma smooth_of_tests {i j : X → Plane} (hi : IsOpenEmbedding i) (x : X)
    (t : ∀ n (A : Set (ModelData.Euclidean n)) (p : A → X) z, p z = x →
      ambient i A p z → ambient j A p z)
    (G : Plane → Plane) (e : ∀ y, G (i y) = j y) :
    ContDiffAt ℝ ∞ G (i x) := by
  let c : Plane ≃L[ℝ] ModelData.Euclidean 2 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Plane,ModelData.Euclidean,Module.finrank_prod])
  let a := Equiv.ofInjective (c ∘ i) (c.injective.comp hi.injective)
  obtain ⟨W,o,m,g,s,h⟩ := t 2 _ a.symm (a x) (a.symm_apply_apply x) (by
    refine ⟨univ,isOpen_univ,mem_univ _,c.symm,c.symm.contDiff.contDiffOn,?_⟩
    filter_upwards with y
    exact c.injective (by rw [c.apply_symm_apply]; exact
      (congrArg Subtype.val (a.apply_symm_apply y)).symm))
  have u : ContDiffAt ℝ ∞ (g ∘ c) (i x) :=
    (s.contDiffAt (o.mem_nhds m)).comp (i x) c.contDiff.contDiffAt
  apply u.congr_of_eventuallyEq
  have ca : Continuous a := (c.continuous.comp hi.continuous).subtype_mk _
  have ev := ca.continuousAt (x := x) h
  filter_upwards [hi.isOpenMap.image_mem_nhds ev] with y hy
  obtain ⟨z,hz,rfl⟩ := hy
  change g (c (i z)) = j (a.symm (a z)) at hz
  rw [a.symm_apply_apply] at hz
  exact (e z).trans hz.symm


lemma regular_off (o : IsOpen U) {u : U → B} (hu : IsEmbedding u)
    {S : Set Plane} (m : ∀ x : U, x.val ∉ S →
      matchesAt (ambient Subtype.val) (ambient Subtype.val) u x)
    (e : ∀ x : U, H x.val = (u x).val) : Regular (U \ S) H := by
  let i : U → Plane := Subtype.val
  let j : U → Plane := Subtype.val ∘ u
  have hi : IsOpenEmbedding i := o.isOpenEmbedding_subtypeVal
  have hj : IsOpenEmbedding j := open_plane o (IsEmbedding.subtypeVal.comp hu)
  let J := Function.extend j i (fun _ => 0)
  have l (x : U) : J (j x) = i x := hj.injective.extend_apply _ _ _
  have a (x : U) (n : x.val ∉ S) : ContDiffAt ℝ ∞ H (i x) :=
    smooth_of_tests (j := j) hi x (fun d A p z h => (m x n d A p z h).mp) H e
  refine ⟨fun x hx => (a ⟨x,hx.1⟩ hx.2).contDiffWithinAt,?_⟩
  intro y hy
  let x : U := ⟨y,hy.1⟩
  have b : ContDiffAt ℝ ∞ J (j x) :=
    smooth_of_tests (j := i) hj x (fun d A p z h => (m x hy.2 d A p z h).mpr) J l
  have da := ((a x hy.2).differentiableAt (by simp)).hasFDerivAt
  have db := (b.differentiableAt (by simp)).hasFDerivAt
  have E (z : U) : H (i z) = j z := e z
  have db' : HasFDerivAt J (fderiv ℝ J (j x)) (H (i x)) := by rw [E]; exact db
  have da' : HasFDerivAt H (fderiv ℝ H (i x)) (J (j x)) := by rw [l]; exact da
  have d₁ := db'.comp (i x) da
  have d₂ := da'.comp (j x) db
  have e₁ : J ∘ H =ᶠ[𝓝 (i x)] id := by
    filter_upwards [hi.isOpen_range.mem_nhds (mem_range_self x)] with z hz
    obtain ⟨w,rfl⟩ := hz
    exact (congrArg J (E w)).trans (l w)
  have e₂ : H ∘ J =ᶠ[𝓝 (j x)] id := by
    filter_upwards [hj.isOpen_range.mem_nhds (mem_range_self x)] with z hz
    obtain ⟨w,rfl⟩ := hz
    exact (congrArg H (l w)).trans (E w)
  have r₁ := d₁.unique ((hasFDerivAt_id (𝕜 := ℝ) _).congr_of_eventuallyEq e₁)
  have r₂ := d₂.unique ((hasFDerivAt_id (𝕜 := ℝ) _).congr_of_eventuallyEq e₂)
  exact ⟨ContinuousLinearEquiv.equivOfInverse (fderiv ℝ H (i x)) (fderiv ℝ J (j x))
    (fun z => DFunLike.congr_fun r₁ z) (fun z => DFunLike.congr_fun r₂ z),da⟩

/-- Remaining extension problem in ordinary differential calculus. -/
def Filling : Prop :=
  ∀ (l r a b : ℝ), l < r → a < b →
    let R : Set Plane := Ioo l r ×ˢ Ioo a b
    ∀ (S : Set Plane), IsCompact S → S ⊆ R →
      ∀ H : Plane → Plane, IsOpenEmbedding (R.domRestrict H) → Regular (R \ S) H →
        ∃ (K : Set Plane) (G : Plane → Plane), IsCompact K ∧ K ⊆ R ∧
          EqOn G H (R \ K) ∧ Regular R G

theorem reduce_to_filling (fill : Filling) : plane_disk_smoothingSpec := by
  intro l r a b lr ab R B u hu S ck sub m
  have o : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  let H : Plane → Plane := Function.extend (Subtype.val : R → Plane)
    (Subtype.val ∘ u) (fun _ => 0)
  have e (x : R) : H x.val = (u x).val := Subtype.val_injective.extend_apply _ _ _
  have op : IsOpenEmbedding (R.domRestrict H) := by
    rw [show R.domRestrict H = Subtype.val ∘ u from funext e]
    exact open_plane o (IsEmbedding.subtypeVal.comp hu)
  obtain ⟨K,G,c,k,t,s⟩ := fill l r a b lr ab S ck sub H op (regular_off o hu m e)
  exact of_regular o hu s K c k fun x n => (t ⟨x.property,n⟩).trans (e x)


def expand (l r x : ℝ) := Real.log ((x-l)/(r-x))
def compress (l r t : ℝ) := (l + r * Real.exp t)/(1 + Real.exp t)

lemma expand_compress {l r : ℝ} (lr : l < r) (t : ℝ) :
    expand l r (compress l r t) = t := by
  have e := Real.exp_pos t
  have h : (compress l r t - l) / (r - compress l r t) = Real.exp t := by
    have p : compress l r t < r := by
      unfold compress
      rw [div_lt_iff₀ (by positivity : 0 < 1 + Real.exp t)]
      linarith
    rw [div_eq_iff (sub_pos.mpr p).ne']
    unfold compress
    field_simp
    ring
  rw [expand,h,Real.log_exp]

lemma compress_expand {l r x : ℝ} (m : x ∈ Ioo l r) :
    compress l r (expand l r x) = x := by
  have p := sub_pos.mpr m.1
  have q := sub_pos.mpr m.2
  rw [compress,expand,Real.exp_log (by positivity),div_eq_iff (by positivity)]
  field_simp
  ring

lemma compress_mem {l r : ℝ} (lr : l < r) (t : ℝ) : compress l r t ∈ Ioo l r := by
  have p : 0 < 1 + Real.exp t := by positivity
  unfold compress
  rw [mem_Ioo,lt_div_iff₀ p,div_lt_iff₀ p]
  constructor
  · linarith [mul_lt_mul_of_pos_right lr (Real.exp_pos t)]
  · linarith

lemma smooth_expand (l r : ℝ) : ContDiffOn ℝ ∞ (expand l r) (Ioo l r) := by
  unfold expand
  refine ContDiffOn.log (ContDiffOn.div (by fun_prop) (by fun_prop) ?_) ?_
  · intro x m
    exact (sub_pos.mpr m.2).ne'
  · intro x m
    exact (div_pos (sub_pos.mpr m.1) (sub_pos.mpr m.2)).ne'

lemma smooth_compress (l r : ℝ) : ContDiff ℝ ∞ (compress l r) := by
  unfold compress
  exact ContDiff.div (by fun_prop) (by fun_prop) (fun x => by positivity)

structure Coordinates (U : Set Plane) where
  P : Plane → Plane
  Q : Plane → Plane
  sp : ContDiffOn ℝ ∞ P U
  sq : ContDiff ℝ ∞ Q
  pq : ∀ x, P (Q x) = x
  qp : ∀ x ∈ U, Q (P x) = x
  mem : ∀ x, Q x ∈ U

def rectangle (l r a b : ℝ) (lr : l < r) (ab : a < b) :
    Coordinates (Ioo l r ×ˢ Ioo a b) where
  P x := (expand l r x.1, expand a b x.2)
  Q x := (compress l r x.1, compress a b x.2)
  sp := ((smooth_expand l r).comp contDiffOn_fst (fun _ m => m.1)).prodMk
    ((smooth_expand a b).comp contDiffOn_snd (fun _ m => m.2))
  sq := ((smooth_compress l r).comp contDiff_fst).prodMk
    ((smooth_compress a b).comp contDiff_snd)
  pq _x := Prod.ext (expand_compress lr _) (expand_compress ab _)
  qp _x m := Prod.ext (compress_expand m.1) (compress_expand m.2)
  mem _x := ⟨compress_mem lr _,compress_mem ab _⟩


lemma Regular.comp {V : Set Plane} {G : Plane → Plane}
    (g : Regular V G) (h : Regular U H) (m : MapsTo H U V) :
    Regular U (G ∘ H) := by
  refine ⟨g.1.comp h.1 m,?_⟩
  intro x hx
  obtain ⟨A,a⟩ := h.2 x hx
  obtain ⟨B,b⟩ := g.2 _ (m hx)
  exact ⟨A.trans B,b.comp x a⟩

lemma regular_left {J : Plane → Plane} (o : IsOpen U) (s : ContDiffOn ℝ ∞ H U)
    (d : ∀ x ∈ U, DifferentiableAt ℝ J (H x)) (l : ∀ x ∈ U, J (H x) = x) :
    Regular U H := by
  refine ⟨s,?_⟩
  intro x m
  have a := ((s.contDiffAt (o.mem_nhds m)).differentiableAt (by simp)).hasFDerivAt
  have b := (d x m).hasFDerivAt.comp x a
  have e : J ∘ H =ᶠ[𝓝 x] id := by
    filter_upwards [o.mem_nhds m] with z hz using l z hz
  have t := b.unique ((hasFDerivAt_id (𝕜 := ℝ) _).congr_of_eventuallyEq e)
  have inj : Function.Injective (fderiv ℝ H x).toLinearMap :=
    Function.LeftInverse.injective (g := fderiv ℝ J (H x)) (fun z => DFunLike.congr_fun t z)
  exact ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ H x) (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj)),a⟩

def Coordinates.homeo (C : Coordinates U) : Plane ≃ₜ U where
  toFun x := ⟨C.Q x,C.mem x⟩
  invFun x := C.P x.val
  left_inv := C.pq
  right_inv x := Subtype.ext (C.qp _ x.property)
  continuous_toFun := C.sq.continuous.subtype_mk _
  continuous_invFun := continuousOn_iff_continuous_domRestrict.mp C.sp.continuousOn

def GlobalFill : Prop :=
  ∀ (S : Set Plane), IsCompact S → ∀ H : Plane → Plane, IsOpenEmbedding H →
    Regular Sᶜ H → ∃ (K : Set Plane) (G : Plane → Plane),
      IsCompact K ∧ EqOn G H Kᶜ ∧ Regular univ G

lemma filling_of_global (fill : GlobalFill) : Filling := by
  intro l r a b lr ab R S c sub H emb h
  let C := rectangle l r a b lr ab
  have o : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  have p : Regular R C.P := regular_left (J := C.Q) o C.sp
    (fun _ _ => C.sq.contDiffAt.differentiableAt (by simp)) C.qp
  have q : Regular (C.P '' S)ᶜ C.Q :=
    regular_left (J := C.P) (c.image_of_continuousOn (C.sp.continuousOn.mono sub)).isClosed.isOpen_compl
      C.sq.contDiffOn (fun x _ =>
        (C.sp.contDiffAt (o.mem_nhds (C.mem x))).differentiableAt (by simp)) (fun x _ => C.pq x)
  have m : MapsTo C.Q (C.P '' S)ᶜ (R \ S) :=
    fun x n => ⟨C.mem x,fun t => n ⟨_,t,C.pq x⟩⟩
  obtain ⟨K,G,k,e,s⟩ := fill _ (c.image_of_continuousOn (C.sp.continuousOn.mono sub))
    (H ∘ C.Q) (emb.comp C.homeo.isOpenEmbedding) (h.comp q m)
  refine ⟨C.Q '' K,G ∘ C.P,k.image C.sq.continuous,
    image_subset_iff.mpr (fun x _ => C.mem x),?_,s.comp p (mapsTo_univ _ _)⟩
  intro x hx
  have n : C.P x ∉ K := fun m => hx.2 ⟨_,m,C.qp x hx.1⟩
  exact (e n).trans (congrArg H (C.qp x hx.1))

def radiusSq (x : Plane) := x.1^2 + x.2^2

lemma radius_cont : Continuous radiusSq := by unfold radiusSq; fun_prop

lemma compact_round (t : ℝ) : IsCompact {x | radiusSq x ≤ t} := by
  let I := Icc (-(t+1)) (t+1)
  have bound : ∀ y : ℝ, y^2 ≤ t → y ∈ I := by
    intro y h
    exact ⟨by nlinarith [sq_nonneg (y+1/2)],by nlinarith [sq_nonneg (y-1/2)]⟩
  refine (isCompact_Icc.prod isCompact_Icc : IsCompact (I ×ˢ I)).of_isClosed_subset
    (isClosed_le radius_cont continuous_const) ?_
  intro x m
  change x.1^2 + x.2^2 ≤ t at m
  exact ⟨bound _ (by nlinarith [sq_nonneg x.2]),bound _ (by nlinarith [sq_nonneg x.1])⟩

lemma Regular.mono {V : Set Plane} (h : Regular U H) (sub : V ⊆ U) :
    Regular V H := ⟨h.1.mono sub,fun x m => h.2 x (sub m)⟩

lemma Regular.congr {G : Plane → Plane} (h : Regular U H) (o : IsOpen U)
    (e : EqOn G H U) : Regular U G := by
  refine ⟨h.1.congr (fun _ m => e m),?_⟩
  intro x hx
  obtain ⟨D,d⟩ := h.2 x hx
  exact ⟨D,d.congr_of_eventuallyEq (e.eventuallyEq_of_mem (o.mem_nhds hx))⟩

/-- The round collar problem. Only an immersion of the inner disk
is needed, with equality on some open annulus in the regular region. -/
def RoundFill : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ H : Plane → Plane, IsOpenEmbedding H →
    Regular {x | r < radiusSq x} H →
    ∃ (t u : ℝ) (G : Plane → Plane), r < t ∧ t < u ∧
      Regular {x | radiusSq x < u} G ∧
      EqOn G H {x | t < radiusSq x ∧ radiusSq x < u}

lemma global_of_round (fill : RoundFill) : GlobalFill := by
  classical
  intro S c H emb h
  obtain ⟨a,ha⟩ := (c.image radius_cont).bddAbove
  let r := max a 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have out : Regular {x | r < radiusSq x} H := by
    apply h.mono
    intro x hx m
    exact (not_lt_of_ge (le_trans (ha (mem_image_of_mem _ m)) (le_max_left _ 1))) hx
  obtain ⟨t,u,G,rt,tu,g,e⟩ := fill r hr H emb out
  let A := {x | radiusSq x < u}
  let B := {x | t < radiusSq x}
  have oa : IsOpen A := isOpen_lt radius_cont continuous_const
  have ob : IsOpen B := isOpen_lt continuous_const radius_cont
  let F := A.piecewise G H
  have left : Regular A F := g.congr oa fun _ m => piecewise_eq_of_mem _ _ _ m
  have eq : EqOn F H B := by
    intro x m
    by_cases n : x ∈ A
    · exact (piecewise_eq_of_mem _ _ _ n).trans (e ⟨m,n⟩)
    · exact piecewise_eq_of_notMem _ _ _ n
  have right : Regular B F :=
    (out.mono (show B ⊆ {x | r < radiusSq x} from fun _ m => rt.trans m)).congr ob eq
  refine ⟨_,F,compact_round t,fun x m => eq (show t < radiusSq x from lt_of_not_ge (show ¬ radiusSq x ≤ t from m)),?_⟩
  have union : A ∪ B = univ := eq_univ_of_forall fun x => by
    by_cases m : radiusSq x < u
    · exact Or.inl m
    · exact Or.inr (tu.trans_le (le_of_not_gt m))
  rw [← union]
  refine ⟨left.1.union_of_isOpen right.1 oa ob,?_⟩
  rintro x (m|m)
  · exact left.2 x m
  · exact right.2 x m

theorem reduce_to_round (fill : RoundFill) : plane_disk_smoothingSpec :=
  reduce_to_filling (filling_of_global (global_of_round fill))


namespace Deform

variable {C : Set Plane} {A : Plane → Plane}

/-- Extend a local inverse on a neighborhood of a compact set by a smooth
map. Only injectivity on the compact set is required. -/
lemma inverse_near (c : IsCompact C) (s : ContDiff ℝ ∞ A) (j : InjOn A C)
    (d : ∀ x ∈ C, (fderiv ℝ A x).IsInvertible) :
    ∃ J : Plane → Plane, ContDiff ℝ ∞ J ∧ ∀ᶠ x in 𝓝ˢ C, J (A x) = x := by
  let O := {x | (fderiv ℝ A x).IsInvertible}
  have o : IsOpen O := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (s.continuous_fderiv (by simp))
  have r : Regular O A := by
    refine ⟨s.contDiffOn,?_⟩
    intro x hx
    obtain ⟨D,hD⟩ := show (fderiv ℝ A x).IsInvertible from hx
    refine ⟨D,?_⟩
    rw [hD]
    exact (s.differentiable (by simp) x).hasFDerivAt
  obtain ⟨W,w,cw,iw⟩ := j.exists_isOpen_superset c (fun _ _ => s.continuous.continuousAt)
    (fun x m => by
      obtain ⟨D,hD⟩ := r.2 x (d x m)
      let e := s.contDiffAt.toOpenPartialHomeomorph A hD (by simp)
      exact ⟨e.source,e.open_source.mem_nhds
        (s.contDiffAt.mem_toOpenPartialHomeomorph_source hD (by simp)),e.injOn⟩)
  let V := W ∩ O
  have v : IsOpen V := w.inter o
  have jv : InjOn A V := iw.mono inter_subset_left
  obtain ⟨K,ck,iK,kv⟩ := exists_compact_between c v (fun x m => ⟨cw m,d x m⟩)
  let f := Function.invFunOn A K
  have l : ∀ x ∈ K, f (A x) = x := (jv.mono kv).leftInvOn_invFunOn
  obtain ⟨J,hJ,e⟩ := Surgery.Radial.patch (ck.image s.continuous).isClosed
    (fun y => f y.val) (by
      rintro ⟨_,x,m,rfl⟩
      obtain ⟨U,g,u,a,hg,b⟩ :=
        (r.mono (show V ⊆ O from inter_subset_right)).inverse v jv ⟨x,kv m⟩
      refine ⟨U,u,a,g,hg,?_⟩
      filter_upwards [continuous_subtype_val.continuousAt (u.mem_nhds a)] with y hy
      obtain ⟨_,z,mz,rfl⟩ := y
      exact (b ⟨z,kv mz⟩ hy).trans (l z mz).symm)
  refine ⟨J,hJ,?_⟩
  filter_upwards [subset_interior_iff_mem_nhdsSet.mp iK] with x hx
  exact (e ⟨A x,mem_image_of_mem _ hx⟩).trans (l x hx)


lemma global_inverse (r : Regular univ A) (c : IsCompact C)
    (h : ∀ x ∉ C, A x = x) :
    ∃ J : Plane → Plane, Regular univ J ∧ Function.LeftInverse J A ∧ Function.RightInverse J A := by
  have loc : IsLocalHomeomorph A := by
    intro x
    obtain ⟨D,d⟩ := r.2 x (mem_univ _)
    have s := r.1.contDiffAt (isOpen_univ.mem_nhds (mem_univ x))
    exact ⟨s.toOpenPartialHomeomorph A d (by simp),
      s.mem_toOpenPartialHomeomorph_source d (by simp),rfl⟩
  obtain ⟨g,_,e⟩ := reparametrize (f := id) IsOpenEmbedding.id loc c h
  have eq : (g : Plane → Plane) = A := funext e
  subst A
  refine ⟨g.symm,regular_left (J := g) isOpen_univ ?_ (fun x _ =>
    (contDiffOn_univ.mp r.1).differentiable (by simp) _) (fun x _ =>
      g.apply_symm_apply x),g.symm_apply_apply,g.apply_symm_apply⟩
  intro y _
  obtain ⟨V,J,o,m,s,l⟩ := r.inverse isOpen_univ g.injective.injOn ⟨g.symm y,mem_univ _⟩
  change g (g.symm y) ∈ V at m
  rw [g.apply_symm_apply] at m
  apply ContDiffAt.contDiffWithinAt
  apply (s.contDiffAt (o.mem_nhds m)).congr_of_eventuallyEq
  filter_upwards [o.mem_nhds m] with z hz
  have a : J (g (g.symm z)) = g.symm z :=
    l ⟨g.symm z,mem_univ _⟩ (by change g (g.symm z) ∈ V; rwa [g.apply_symm_apply])
  rwa [g.apply_symm_apply,eq_comm] at a

def Equivalence (A B : Plane → Plane) : Prop :=
  Regular univ A ∧ Regular univ B ∧ Function.LeftInverse B A ∧ Function.RightInverse B A

lemma Equivalence.comp {B G J : Plane → Plane} (a : Equivalence A B)
    (b : Equivalence G J) : Equivalence (A ∘ G) (J ∘ B) :=
  ⟨a.1.comp b.1 (mapsTo_univ _ _),b.2.1.comp a.2.1 (mapsTo_univ _ _),
   fun x => by simp only [Function.comp_apply,a.2.2.1 _,b.2.2.1 _],
   fun x => by simp only [Function.comp_apply,b.2.2.2 _,a.2.2.2 _]⟩

def Extends (L : Filter Plane) (A : Plane → Plane) : Prop :=
  ∃ G J : Plane → Plane, Equivalence G J ∧ G =ᶠ[L] A

lemma Extends.post {l : Filter Plane} {B L M : Plane → Plane} (e : Extends l A)
    (r : Equivalence L M) (h : ∀ᶠ x in l, L (A x) = B x) : Extends l B := by
  obtain ⟨G,J,g,b⟩ := e
  refine ⟨L ∘ G,J ∘ M,r.comp g,?_⟩
  filter_upwards [b,h] with x m n using (congrArg L m).trans n

lemma cutoff (c : IsCompact C) :
    ∃ (χ : Plane → ℝ) (K : Set Plane), IsCompact K ∧ ContDiff ℝ ∞ χ ∧
      (∀ x ∉ K, χ x = 0) ∧ ∀ᶠ x in 𝓝ˢ C, χ x = 1 := by
  obtain ⟨U,u,m,_⟩ := exists_compact_between c isOpen_univ (subset_univ _)
  obtain ⟨K,k,n,_⟩ := exists_compact_between u isOpen_univ (subset_univ _)
  obtain ⟨χ,s,_,e,h⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior u.isClosed n
  refine ⟨χ,K,k,s,fun x hx => ?_,?_⟩
  · by_contra ne
    exact hx (interior_subset (e ▸ (show x ∈ Function.support χ from ne) : x ∈ interior K))
  · filter_upwards [subset_interior_iff_mem_nhdsSet.mp m] with x hx using (h x).mp hx

section Approximation

variable {ι : Type} {l : Filter ι} {F : ι → Plane → Plane}

/-- Joint convergence of values and first derivatives. The index need not
carry a smooth structure, so this also works for sequences of approximants. -/
def Approaches (l : Filter ι) (F : ι → Plane → Plane) (A : Plane → Plane) : Prop :=
  ∀ x : Plane, Tendsto (fun z : ι × Plane =>
    (F z.1 z.2,fderiv ℝ (F z.1) z.2)) (l ×ˢ 𝓝 x) (𝓝 (A x,fderiv ℝ A x))

lemma Approaches.regular_near_id (h : Approaches l F id)
    (s : ∀ i, ContDiff ℝ ∞ (F i)) (c : IsCompact C)
    (off : ∀ i, ∀ y ∉ C, F i y = y) :
    ∀ᶠ i in l, Regular univ (F i) := by
  have inv (x : Plane) : (fderiv ℝ id x).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ Plane,fderiv_id.symm⟩
  have p : {z : ι × Plane | (fderiv ℝ (F z.1) z.2).IsInvertible} ∈ l ×ˢ 𝓝ˢ C :=
    c.mem_prod_nhdsSet_of_forall fun x _ => (continuous_snd.continuousAt.tendsto.comp (h x)).eventually (inv x).eventually_nhds
  obtain ⟨W,m,U,u,b⟩ := Filter.mem_prod_iff.mp p
  filter_upwards [m] with i mi
  refine ⟨(s i).contDiffOn,?_⟩
  intro x _
  have a : (fderiv ℝ (F i) x).IsInvertible := by
    by_cases k : x ∈ C
    · exact b (show (i,x) ∈ W ×ˢ U from ⟨mi,mem_of_mem_nhds (nhds_le_nhdsSet k u)⟩)
    have e : F i =ᶠ[𝓝 x] id := by
      filter_upwards [c.isClosed.isOpen_compl.mem_nhds k] with y my using off i y my
    rw [e.fderiv_eq]
    exact inv x
  obtain ⟨D,d⟩ := a
  refine ⟨D,?_⟩
  rw [d]
  exact ((s i).differentiable (by simp) x).hasFDerivAt

def correction (χ : Plane → ℝ) (J A B : Plane → Plane) (x : Plane) :=
  x + χ x • (B (J x) - A (J x))

abbrev Jet := Plane × (Plane →L[ℝ] Plane)

def correctedJet (χ : Plane → ℝ) (J A : Plane → Plane) (p : Plane × Jet) : Jet :=
  (p.1 + χ p.1 • (p.2.1 - A (J p.1)),
    ContinuousLinearMap.id ℝ Plane +
      (χ p.1 • ((p.2.2 - fderiv ℝ A (J p.1)).comp (fderiv ℝ J p.1)) +
       (fderiv ℝ χ p.1).smulRight (p.2.1 - A (J p.1))))

variable {J : Plane → Plane} {χ : Plane → ℝ}

lemma correctedJet_continuous (w : ContDiff ℝ ∞ χ) (b : ContDiff ℝ ∞ J)
    (s : ContDiff ℝ ∞ A) : Continuous (correctedJet χ J A) := by
  have dw := w.continuous_fderiv (by simp)
  have db := b.continuous_fderiv (by simp)
  have ds := s.continuous_fderiv (by simp)
  have cw := w.continuous
  have cb := b.continuous
  have cs := s.continuous
  unfold correctedJet
  change Continuous fun p : Plane × Jet =>
    (p.1 + χ p.1 • (p.2.1 - A (J p.1)),
     ContinuousLinearMap.id ℝ Plane +
       (χ p.1 • (ContinuousLinearMap.compL ℝ Plane Plane Plane
         (p.2.2 - fderiv ℝ A (J p.1)) (fderiv ℝ J p.1)) +
        ContinuousLinearMap.smulRightL ℝ Plane Plane (fderiv ℝ χ p.1) (p.2.1 - A (J p.1))))
  fun_prop

lemma correctedJet_eq (w : ContDiff ℝ ∞ χ) (b : ContDiff ℝ ∞ J)
    (s : ContDiff ℝ ∞ A) {B : Plane → Plane} (t : ContDiff ℝ ∞ B) (x : Plane) :
    correctedJet χ J A (x,B (J x),fderiv ℝ B (J x)) =
    (correction χ J A B x,fderiv ℝ (correction χ J A B) x) := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).add
    ((w.differentiable (by simp) x).hasFDerivAt.smul
      ((((t.differentiable (by simp) (J x)).hasFDerivAt.sub
        (s.differentiable (by simp) (J x)).hasFDerivAt).comp x
        (b.differentiable (by simp) x).hasFDerivAt)))
  exact Prod.ext rfl h.fderiv.symm

lemma Approaches.correct (w : ContDiff ℝ ∞ χ) (b : ContDiff ℝ ∞ J)
    (s : ContDiff ℝ ∞ A) (t : ∀ i, ContDiff ℝ ∞ (F i)) (h : Approaches l F A) :
    Approaches l (fun i => correction χ J A (F i)) id := by
  intro x
  have j : Tendsto (fun z : ι × Plane => (z.1,J z.2)) (l ×ˢ 𝓝 x) (l ×ˢ 𝓝 (J x)) :=
    tendsto_fst.prodMk (b.continuous.continuousAt.tendsto.comp tendsto_snd)
  have u := (correctedJet_continuous w b s).continuousAt.tendsto.comp
    (tendsto_snd.prodMk_nhds ((h (J x)).comp j))
  rw [correctedJet_eq w b s s x,show correction χ J A A = id by funext y; simp [correction]] at u
  exact u.congr' (Eventually.of_forall fun z : ι × Plane => correctedJet_eq w b s (t z.1) z.2)

/-- Stability of the entire germ under approximation in value and first
derivative, with ambient control in both directions. -/
lemma Approaches.move (h : Approaches l F A) (c : IsCompact C)
    (s : ContDiff ℝ ∞ A) (t : ∀ i, ContDiff ℝ ∞ (F i))
    (j : InjOn A C) (d : ∀ x ∈ C, (fderiv ℝ A x).IsInvertible) :
    ∀ᶠ i in l, ∃ L M : Plane → Plane, Equivalence L M ∧
      L ∘ A =ᶠ[𝓝ˢ C] F i := by
  obtain ⟨J,b,a⟩ := inverse_near c s j d
  obtain ⟨χ,K,k,w,z,p⟩ := cutoff (c.image s.continuous)
  have near : ∀ᶠ x in 𝓝ˢ C, χ (A x) = 1 := by
    rw [eventually_nhdsSet_iff_forall] at p ⊢
    exact fun x m => s.continuous.continuousAt.eventually (p _ (mem_image_of_mem _ m))
  let L := fun i => correction χ J A (F i)
  have sl (i) : ContDiff ℝ ∞ (L i) :=
    contDiff_id.add (w.smul (((t i).comp b).sub (s.comp b)))
  have off (i) (x) (n : x ∉ K) : L i x = x := by simp [L,correction,z x n]
  filter_upwards [(h.correct w b s t).regular_near_id sl k off] with i r
  obtain ⟨M,rm,v⟩ := global_inverse r k (off i)
  refine ⟨L i,M,⟨r,rm,v⟩,?_⟩
  filter_upwards [near,a] with x hx ax
  simp [L,correction,hx,ax]


lemma Equivalence.openEmbedding {B : Plane → Plane} (b : Equivalence A B) :
    IsOpenEmbedding A := by
  let e : Plane ≃ₜ Plane :=
    ⟨⟨A,B,b.2.2.1,b.2.2.2⟩,(contDiffOn_univ.mp b.1.1).continuous,
      (contDiffOn_univ.mp b.2.1.1).continuous⟩
  exact e.isOpenEmbedding

/-- One can approximate an embedding on a collar while retaining the
topological disk on the inside, without requiring global control of the
approximations themselves. -/
lemma Approaches.collar (h : Approaches l F A) (c : IsCompact C)
    (s : ContDiff ℝ ∞ A) (t : ∀ i, ContDiff ℝ ∞ (F i))
    (op : IsOpenEmbedding H) (e : H =ᶠ[𝓝ˢ C] A)
    (d : ∀ x ∈ C, (fderiv ℝ A x).IsInvertible) :
    ∀ᶠ i in l, ∃ B : Plane → Plane, IsOpenEmbedding B ∧ B =ᶠ[𝓝ˢ C] F i ∧
      (Extends (𝓟 C) B → Extends (𝓟 C) H) := by
  have q : EqOn H A C := eventuallyEq_principal.mp (e.filter_mono principal_le_nhdsSet)
  filter_upwards [h.move c s t (q.injOn_iff.mp op.injective.injOn) d] with i hi
  obtain ⟨L,M,b,w⟩ := hi
  refine ⟨L ∘ H,b.openEmbedding.comp op,(e.fun_comp L).trans w,?_⟩
  intro v
  exact v.post (M := L) (L := M) ⟨b.2.1,b.1,b.2.2.2,b.2.2.1⟩
    (Eventually.of_forall fun _ => b.2.2.1 _)

end Approximation

lemma approaches_time {F : ℝ → Plane → Plane} (s : ContDiff ℝ ∞ (Function.uncurry F))
    (a : ℝ) : Approaches (𝓝 a) F (F a) := by
  have ds : Continuous (fun p : ℝ × Plane => fderiv ℝ (F p.1) p.2) := by
    have b : ContDiff ℝ ∞ (Function.uncurry (fun p : ℝ × Plane => F p.1)) :=
      s.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    exact (ContDiff.fderiv (n := 0) b contDiff_snd (by simp)).continuous
  intro x
  rw [← nhds_prod_eq]
  exact (s.continuous.prodMk ds).tendsto (a,x)

/-- A short part of a deformation of embeddings on a compact set can be
realized on a whole neighborhood by a global change of target coordinates. -/
lemma local_transfer {F : ℝ → Plane → Plane} (c : IsCompact C) {l₀ : Filter Plane} (le : l₀ ≤ 𝓝ˢ C)
    (s : ContDiff ℝ ∞ (Function.uncurry F)) {a : ℝ} (j : InjOn (F a) C)
    (d : ∀ x ∈ C, (fderiv ℝ (F a) x).IsInvertible) :
    ∀ᶠ t in 𝓝 a, Extends l₀ (F a) ↔ Extends l₀ (F t) := by
  have smooth (t : ℝ) : ContDiff ℝ ∞ (F t) := s.comp (contDiff_const.prodMk contDiff_id)
  filter_upwards [(approaches_time s a).move c (smooth a) smooth j d] with t ht
  obtain ⟨L,M,r,e⟩ := ht
  refine ⟨fun u => u.post r (e.filter_mono le),fun u =>
    u.post (L := M) (M := L) ⟨r.2.1,r.1,r.2.2.2,r.2.2.1⟩ ?_⟩
  filter_upwards [e.filter_mono le] with x hx using
    (congrArg M hx.symm).trans (r.2.2.1 _)

lemma transfer {F : ℝ → Plane → Plane} (c : IsCompact C) {l₀ : Filter Plane} (le : l₀ ≤ 𝓝ˢ C)
    (s : ContDiff ℝ ∞ (Function.uncurry F))
    (j : ∀ t ∈ Icc (0:ℝ) 1, InjOn (F t) C)
    (d : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ C, (fderiv ℝ (F t) x).IsInvertible) :
    Extends l₀ (F 0) ↔ Extends l₀ (F 1) := by
  exact isPreconnected_Icc.induction₂ (fun a b => Extends l₀ (F a) ↔ Extends l₀ (F b))
    (fun a m => (local_transfer c le s (j a m) (d a m)).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)

def circle (R : ℝ) := {x : Plane | radiusSq x = R}

lemma compact_circle (R : ℝ) : IsCompact (circle R) :=
  (compact_round R).of_isClosed_subset (isClosed_eq radius_cont continuous_const)
    (fun _ m => le_of_eq m)

variable {R : ℝ}

lemma radius_growth {x : Plane} (p : 0 < radiusSq x) :
    ∀ᶠ t : ℝ in 𝓝[>] 1, radiusSq x < radiusSq (t • x) := by
  filter_upwards [self_mem_nhdsWithin] with t ht
  have e : radiusSq (t • x) = t^2 * radiusSq x := by
    simp [radiusSq]; ring
  rw [e]
  exact lt_mul_of_one_lt_left p (by nlinarith [show 1 < t from ht])

lemma disk_preserved (p : 0 < R) (op : IsOpenEmbedding A)
    (e : EqOn A id (circle R)) :
    MapsTo A {x | radiusSq x ≤ R} {x | radiusSq x ≤ R} := by
  intro x hx
  obtain ⟨y,hy,m⟩ := (compact_round R).exists_isMaxOn ⟨x,hx⟩
    (radius_cont.comp op.continuous).continuousOn
  change radiusSq (A x) ≤ R
  apply le_trans (m hx)
  change radiusSq (A y) ≤ R
  rcases lt_or_eq_of_le (show radiusSq y ≤ R from hy) with h | h
  · by_contra! gt
    have n := op.isOpenMap.image_mem_nhds
      ((isOpen_lt radius_cont (continuous_const (y := R))).mem_nhds h)
    have q : ContinuousAt (fun t : ℝ => t • A y) 1 := by fun_prop
    have k : ∀ᶠ t : ℝ in 𝓝[>] 1, t • A y ∈ A '' {z | radiusSq z < R} :=
      q.continuousWithinAt (by simpa using n)
    obtain ⟨t,⟨z,hz,ez⟩,lt⟩ := (k.and (radius_growth (p.trans gt))).exists
    rw [← ez] at lt
    exact lt.not_ge (m (show z ∈ {z | radiusSq z ≤ R} from (show radiusSq z < R from hz).le))
  · rw [e (show y ∈ circle R from h),id_eq,h]

def rot (x : Plane) : Plane := (-x.2,x.1)
def dot (x : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun y := x.1 * y.1 + x.2 * y.2
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

lemma dot_self (x : Plane) : dot x x = radiusSq x := by simp [dot,radiusSq,pow_two]
lemma dot_rot (x : Plane) : dot x (rot x) = 0 := by simp [dot,rot]; ring
lemma decompose (x v : Plane) :
    radiusSq x • v = dot x v • x + dot (rot x) v • rot x := by
  ext <;> simp [radiusSq,dot,rot] <;> ring

lemma tangent {D : Plane →L[ℝ] Plane} {x : Plane}
    (e : EqOn A id (circle R)) (m : x ∈ circle R) (d : HasFDerivAt A D x) :
    D (rot x) = rot x := by
  let γ := fun t : ℝ => Real.cos t • x + Real.sin t • rot x
  have a : HasDerivAt γ (rot x) 0 := by
    simpa [γ] using! ((Real.hasDerivAt_cos 0).smul_const x).add
      ((Real.hasDerivAt_sin 0).smul_const (rot x))
  have b : A ∘ γ = γ := by
    funext t
    apply e
    change radiusSq (γ t) = R
    rw [← show radiusSq x = R from m]
    simp [γ,radiusSq,rot]
    linear_combination (x.1^2 + x.2^2) * Real.sin_sq_add_cos_sq t
  have u : HasFDerivAt A D (γ 0) := by simpa [γ] using d
  have z := u.comp_hasDerivAt 0 a
  rw [b] at z
  exact z.unique a

lemma radial {D : Plane →L[ℝ] Plane} {x : Plane}
    (p : 0 < R) (op : IsOpenEmbedding A) (e : EqOn A id (circle R))
    (m : x ∈ circle R) (d : HasFDerivAt A D x) : 0 ≤ dot x (D x) := by
  let γ := fun t : ℝ => t • x
  have b : HasDerivAt γ x 1 := by simpa [γ] using (hasDerivAt_id' (1:ℝ)).smul_const x
  have u : HasFDerivAt A D (γ 1) := by simpa [γ] using d
  have a := u.comp_hasDerivAt 1 b
  have f := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 1 a
  have g := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 1 a
  have q : HasDerivAt (fun t => radiusSq (A (γ t))) (2 * dot x (D x)) 1 := by
    have h := (f.pow 2).add (g.pow 2)
    convert h using 1
    · rfl
    · simp [dot,γ,show A x = x from e m]; ring
  have mx : radiusSq x = R := m
  have nonneg : 0 ≤ 2 * dot x (D x) := by
    apply ge_of_tendsto q.tendsto_slope_zero_left
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with t ht lo
    have neg : t < 0 := ht
    have low : -1 < t := lo
    have h : radiusSq (γ (1+t)) ≤ R := by
      have z : radiusSq (γ (1+t)) = (1+t)^2 * radiusSq x := by
        simp [radiusSq,γ]; ring
      rw [z,mx]
      exact mul_le_of_le_one_left p.le (by nlinarith)
    have n : radiusSq (A (γ (1+t))) ≤ R := disk_preserved p op e h
    rw [smul_eq_mul]
    apply mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr neg.le)
    apply sub_nonpos.mpr
    simpa only [show γ 1 = x by simp [γ],show A x = x from e m,mx] using n
  linarith


lemma invertible_of_injective {D : Plane →L[ℝ] Plane} (j : Function.Injective D) :
    D.IsInvertible := by
  have i : Function.Injective D.toLinearMap := j
  exact ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr i)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp i)),rfl⟩

lemma triangular {D : Plane →L[ℝ] Plane} {x : Plane} (p : 0 < radiusSq x)
    (a : D (rot x) = rot x) (b : 0 < dot x (D x)) : D.IsInvertible := by
  apply invertible_of_injective
  rw [injective_iff_map_eq_zero]
  intro v h
  have q := congrArg D (decompose x v)
  simp only [map_smul,map_add,a,h,smul_zero] at q
  have z := congrArg (dot x) q
  simp only [map_zero,map_add,map_smul,dot_rot,smul_eq_mul,mul_zero,add_zero] at z
  have m := (mul_eq_zero.mp z.symm).resolve_right b.ne'
  rw [m,zero_smul,zero_add] at q
  apply smul_right_injective Plane p.ne'
  change radiusSq x • v = radiusSq x • (0 : Plane)
  rw [decompose,m,zero_smul,zero_add,smul_zero,q]

lemma blend_invertible {x : Plane} {D : Plane ≃L[ℝ] Plane} (p : 0 < radiusSq x)
    (a : D (rot x) = rot x) (b : 0 ≤ dot x (D x)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ((1-t) • ContinuousLinearMap.id ℝ Plane + t • (D : Plane →L[ℝ] Plane)).IsInvertible := by
  rcases lt_or_eq_of_le ht.2 with h | h
  · apply triangular p
    · simp only [add_apply,smul_apply,
        ContinuousLinearMap.id_apply,ContinuousLinearEquiv.coe_coe,a]
      rw [← add_smul,sub_add_cancel,one_smul]
    · simp only [add_apply,smul_apply,
        ContinuousLinearMap.id_apply,ContinuousLinearEquiv.coe_coe,map_add,map_smul,
        smul_eq_mul,dot_self]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) p) (mul_nonneg ht.1 b)
  · subst t
    rw [sub_self,zero_smul,zero_add,one_smul]
    exact ⟨D,rfl⟩

lemma id_equiv : Equivalence id id := by
  have s : Regular univ id := ⟨contDiffOn_id,fun x _ =>
    ⟨ContinuousLinearEquiv.refl ℝ Plane,hasFDerivAt_id x⟩⟩
  exact ⟨s,s,fun _ => rfl,fun _ => rfl⟩

lemma patch_near (c : IsCompact C) (o : IsOpen U) (sub : C ⊆ U)
    (s : ContDiffOn ℝ ∞ A U) :
    ∃ G : Plane → Plane, ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝ˢ C] A := by
  obtain ⟨K,k,m,n⟩ := exists_compact_between c o sub
  obtain ⟨G,g,e⟩ := Surgery.Radial.patch k.isClosed (fun y => A y.val)
    (fun x => ⟨U,o,n x.property,A,s,EventuallyEq.rfl⟩)
  refine ⟨G,g,?_⟩
  filter_upwards [subset_interior_iff_mem_nhdsSet.mp m] with x hx using e ⟨x,hx⟩

lemma fixed_circle (p : 0 < R) (op : IsOpenEmbedding A)
    (e : EqOn A id (circle R)) (o : IsOpen U) (sub : circle R ⊆ U) (r : Regular U A) :
    Extends (𝓝ˢ (circle R)) A := by
  obtain ⟨G,g,q⟩ := patch_near (compact_circle R) o sub r.1
  let F := fun (t : ℝ) (x : Plane) => (1-t) • x + t • G x
  have s : ContDiff ℝ ∞ (Function.uncurry F) :=
    ((contDiff_const.sub contDiff_fst).smul contDiff_snd).add
      (contDiff_fst.smul (g.comp contDiff_snd))
  have j (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : InjOn (F t) (circle R) := by
    have a (x) (hx : x ∈ circle R) : F t x = x := by
      have z : G x = A x := (q.filter_mono (nhds_le_nhdsSet hx)).eq_of_nhds
      unfold F
      rw [z,e hx,id_eq,← add_smul,sub_add_cancel,one_smul]
    exact fun x hx y hy h => (a x hx).symm.trans (h.trans (a y hy))
  have d (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x) (m : x ∈ circle R) :
      (fderiv ℝ (F t) x).IsInvertible := by
    obtain ⟨D,hD⟩ := r.2 x (sub m)
    have dg := hD.congr_of_eventuallyEq (q.filter_mono (nhds_le_nhdsSet m))
    have h : HasFDerivAt (F t) _ x :=
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (1-t)).add (dg.const_smul t)
    rw [h.fderiv]
    exact blend_invertible (D := D) (show 0 < radiusSq x by rwa [show radiusSq x = R from m])
      (tangent e m hD) (radial p op e m hD) ht
  have h := transfer (compact_circle R) le_rfl s j d
  rw [show F 0 = id by funext x; simp [F],show F 1 = G by funext x; simp [F]] at h
  obtain ⟨B,J,v,w⟩ := h.mp ⟨id,id,id_equiv,EventuallyEq.rfl⟩
  exact ⟨B,J,v,w.trans q⟩
lemma radius_pos {x : Plane} (h : x ≠ 0) : 0 < radiusSq x := by
  by_contra! n
  unfold radiusSq at n
  exact h (Prod.ext (show x.1 = 0 by nlinarith [sq_nonneg x.2])
    (show x.2 = 0 by nlinarith [sq_nonneg x.1]))

lemma frame_invertible {D : Plane →L[ℝ] Plane} {x y : Plane} (p : 0 < radiusSq x)
    (m : y ≠ 0) (a : D x = rot y) (b : D (rot x) = y) : D.IsInvertible := by
  apply invertible_of_injective
  rw [injective_iff_map_eq_zero]
  intro v h
  have q := congrArg D (decompose x v)
  simp only [map_smul,map_add,a,b,h,smul_zero] at q
  have z := congrArg (dot y) q
  simp only [map_zero,map_add,map_smul,dot_rot,dot_self,smul_eq_mul,mul_zero,zero_add] at z
  have u := (mul_eq_zero.mp z.symm).resolve_right (radius_pos m).ne'
  rw [u,zero_smul,add_zero] at q
  have v' := congrArg (dot (rot y)) q
  rw [map_zero,map_smul,dot_self,smul_eq_mul,
    show radiusSq (rot y) = radiusSq y by simp [rot,radiusSq,add_comm]] at v'
  have w := (mul_eq_zero.mp v'.symm).resolve_right (radius_pos m).ne'
  apply smul_right_injective Plane p.ne'
  change radiusSq x • v = radiusSq x • (0 : Plane)
  rw [decompose,w,u,zero_smul,zero_smul,add_zero,smul_zero]

lemma radius_deriv (x : Plane) : ∃ D : Plane →L[ℝ] ℝ, HasFDerivAt radiusSq D x ∧
    D x = 2 * radiusSq x ∧ D (rot x) = 0 := by
  have a := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := x)
  have b := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := x)
  have h := (a.mul a).add (b.mul b)
  have e : radiusSq = ((ContinuousLinearMap.fst ℝ ℝ ℝ : Plane → ℝ) *
      (ContinuousLinearMap.fst ℝ ℝ ℝ : Plane → ℝ) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ : Plane → ℝ) * (ContinuousLinearMap.snd ℝ ℝ ℝ : Plane → ℝ)) := by
    funext y
    simp [radiusSq,pow_two]
  rw [← e] at h
  refine ⟨_,h,?_,?_⟩
  · simp [radiusSq]; ring
  · simp [rot]; ring

def adjust (R : ℝ) (A : Plane → Plane) (x : Plane) : Plane :=
  (2*R)⁻¹ • (rot (fderiv ℝ A x (rot x)) - fderiv ℝ A x x)

def thicken (R : ℝ) (A : Plane → Plane) (x : Plane) : Plane :=
  A x + (radiusSq x - R) • adjust R A x

lemma thicken_eq (A : Plane → Plane) : EqOn (thicken R A) A (circle R) := by
  intro x hx
  simp [thicken,show radiusSq x = R from hx]

lemma thick_deriv (p : 0 < R) (s : ContDiff ℝ ∞ A) {x : Plane} (m : x ∈ circle R)
    (h : fderiv ℝ A x (rot x) ≠ 0) : (fderiv ℝ (thicken R A) x).IsInvertible := by
  have sa : ContDiff ℝ ∞ (adjust R A) := by
    have sd : ContDiff ℝ ∞ (fderiv ℝ A) := s.fderiv_right (by simp)
    unfold adjust rot
    fun_prop
  obtain ⟨D,d,a,b⟩ := radius_deriv x
  have w := (s.differentiable (by simp) x).hasFDerivAt.add
    ((d.sub_const R).smul (sa.differentiable (by simp) x).hasFDerivAt)
  have mx : radiusSq x = R := m
  have g : HasFDerivAt (thicken R A) _ x := w
  rw [g.fderiv]
  apply frame_invertible (x := x) (mx.symm ▸ p) h
  · have nz : 2*R ≠ 0 := by positivity
    simp only [add_apply,ContinuousLinearMap.smulRight_apply,mx,
      sub_self,zero_smul,zero_add,a,adjust]
    rw [smul_inv_smul₀ nz,add_sub_cancel]
  · simp [mx,b]

lemma thick_smooth {F : ℝ → Plane → Plane} (s : ContDiff ℝ ∞ (Function.uncurry F))
    (R : ℝ) : ContDiff ℝ ∞ (Function.uncurry (fun t => thicken R (F t))) := by
  have b : ContDiff ℝ ∞ (Function.uncurry (fun p : ℝ × Plane => F p.1)) :=
    s.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have d : ContDiff ℝ ∞ (fun p : ℝ × Plane => fderiv ℝ (F p.1) p.2) :=
    ContDiff.fderiv b contDiff_snd (by simp)
  have a : ContDiff ℝ ∞ (fun p : ℝ × Plane => adjust R (F p.1) p.2) := by
    unfold adjust rot
    fun_prop
  exact s.add (((show ContDiff ℝ ∞ radiusSq by unfold radiusSq; fun_prop).comp
    contDiff_snd |>.sub contDiff_const).smul a)

lemma curve_transfer {F : ℝ → Plane → Plane} (p : 0 < R)
    (s : ContDiff ℝ ∞ (Function.uncurry F))
    (j : ∀ t ∈ Icc (0:ℝ) 1, InjOn (F t) (circle R))
    (d : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ circle R, fderiv ℝ (F t) x (rot x) ≠ 0) :
    Extends (𝓟 (circle R)) (F 0) ↔ Extends (𝓟 (circle R)) (F 1) := by
  have h := transfer (compact_circle R) principal_le_nhdsSet (thick_smooth s R)
    (fun t ht => (thicken_eq (F t)).injOn_iff.mpr (j t ht))
    (fun t ht x m => thick_deriv p (s.comp (contDiff_const.prodMk contDiff_id)) m (d t ht x m))
  have aux (t : ℝ) : Extends (𝓟 (circle R)) (thicken R (F t)) ↔
      Extends (𝓟 (circle R)) (F t) := by
    have q : thicken R (F t) =ᶠ[𝓟 (circle R)] F t :=
      eventuallyEq_principal.mpr (thicken_eq _)
    exact ⟨fun ⟨G,J,b,e⟩ => ⟨G,J,b,e.trans q⟩,fun ⟨G,J,b,e⟩ => ⟨G,J,b,e.trans q.symm⟩⟩
  exact (aux 0).symm.trans (h.trans (aux 1))


lemma values_to_germ (p : 0 < R) (op : IsOpenEmbedding A)
    (o : IsOpen U) (sub : circle R ⊆ U) (r : Regular U A)
    (v : Extends (𝓟 (circle R)) A) : Extends (𝓝ˢ (circle R)) A := by
  obtain ⟨G,J,b,q⟩ := v
  have inv : Equivalence J G := ⟨b.2.1,b.1,b.2.2.2,b.2.2.1⟩
  have fix : EqOn (J ∘ A) id (circle R) := by
    intro x m
    exact (congrArg J (eventuallyEq_principal.mp q m).symm).trans (b.2.2.1 x)
  have k := fixed_circle p (show IsOpenEmbedding (J ∘ A) from inv.openEmbedding.comp op)
    fix o sub (b.2.1.comp r (mapsTo_univ _ _))
  exact k.post b (Eventually.of_forall fun x => b.2.2.2 _)

lemma germ_band {r : ℝ} (lt : r < R) (e : Extends (𝓝ˢ (circle R)) A) :
    ∃ (t : ℝ) (G : Plane → Plane), r < t ∧ t < R ∧
      Regular {x | radiusSq x < R} G ∧
      EqOn G A {x | t < radiusSq x ∧ radiusSq x < R} := by
  obtain ⟨G,J,b,q⟩ := e
  obtain ⟨V,o,m,n⟩ := mem_nhdsSet_iff_exists.mp q
  let K := {x | radiusSq x ≤ R} \ V
  have c : IsCompact K := (compact_round R).diff o
  have a : R ∉ radiusSq '' K := by
    rintro ⟨x,hx,eq⟩
    exact hx.2 (m (show x ∈ circle R from eq))
  obtain ⟨t,u,h,z⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (((c.image radius_cont).isClosed.isOpen_compl.inter isOpen_Ioi).mem_nhds
      (show R ∈ (radiusSq '' K)ᶜ ∩ Ioi r from ⟨a,lt⟩))
  obtain ⟨w,hw,wr⟩ := exists_between (max_lt lt h.1)
  refine ⟨w,G,(le_max_left _ _).trans_lt hw,wr,b.1.mono (subset_univ _),?_⟩
  intro x hx
  apply n
  by_contra bad
  have i : radiusSq x ∈ Ioo t u :=
    ⟨(le_max_right r t).trans_lt (hw.trans hx.1),hx.2.trans h.2⟩
  exact (z i).1 ⟨x,⟨hx.2.le,bad⟩,rfl⟩

/-- Smooth simple closed curves can be deformed to linear images of the
parametrizing circle. No transverse frame is specified in this problem. -/
def CurveIsotopy : Prop :=
  ∀ (R : ℝ), 0 < R → ∀ A : Plane → Plane, ContDiff ℝ ∞ A →
    InjOn A (circle R) → (∀ x ∈ circle R, fderiv ℝ A x (rot x) ≠ 0) →
    ∃ (F : ℝ → Plane → Plane) (L : Plane ≃L[ℝ] Plane),
      ContDiff ℝ ∞ (Function.uncurry F) ∧
      EqOn (F 0) L (circle R) ∧ EqOn (F 1) A (circle R) ∧
      (∀ t ∈ Icc (0:ℝ) 1, InjOn (F t) (circle R)) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ circle R, fderiv ℝ (F t) x (rot x) ≠ 0

lemma linear_equiv (L : Plane ≃L[ℝ] Plane) : Equivalence L L.symm :=
  ⟨⟨L.contDiff.contDiffOn,fun _ _ => ⟨L,L.hasFDerivAt⟩⟩,
    ⟨L.symm.contDiff.contDiffOn,fun _ _ => ⟨L.symm,L.symm.hasFDerivAt⟩⟩,
    L.symm_apply_apply,L.apply_symm_apply⟩

lemma round_of_curves (path : CurveIsotopy) : RoundFill := by
  intro r hr H emb h
  let R := r + 1
  have lt : r < R := by unfold R; linarith
  have p := hr.trans lt
  have o : IsOpen {x | r < radiusSq x} := isOpen_lt continuous_const radius_cont
  have sub : circle R ⊆ {x | r < radiusSq x} :=
    fun x m => lt.trans_eq (show radiusSq x = R from m).symm
  obtain ⟨A,s,e⟩ := patch_near (compact_circle R) o sub h.1
  have b : EqOn A H (circle R) := eventuallyEq_principal.mp (e.filter_mono principal_le_nhdsSet)
  have d (x) (m : x ∈ circle R) : fderiv ℝ A x (rot x) ≠ 0 := by
    obtain ⟨D,z⟩ := h.2 x (sub m)
    rw [(e.filter_mono (nhds_le_nhdsSet m)).fderiv_eq,z.fderiv]
    intro a
    have k := D.injective (show D (rot x) = D 0 from a.trans (map_zero D).symm)
    have w : radiusSq (rot x) = R := by
      rw [← show radiusSq x = R from m]
      simp [radiusSq,rot,add_comm]
    rw [k,show radiusSq 0 = 0 by simp [radiusSq]] at w
    exact p.ne w
  obtain ⟨F,L,sf,f,g,j,n⟩ := path R p A s (b.injOn_iff.mpr emb.injective.injOn) d
  have start : Extends (𝓟 (circle R)) (F 0) :=
    ⟨L,L.symm,linear_equiv L,eventuallyEq_principal.mpr f.symm⟩
  obtain ⟨G,J,u,w⟩ := (curve_transfer p sf j n).mp start
  have v : Extends (𝓟 (circle R)) H :=
    ⟨G,J,u,w.trans (eventuallyEq_principal.mpr (g.trans b))⟩
  obtain ⟨t,B,a,i,k,q⟩ := germ_band lt (values_to_germ p emb o sub h v)
  exact ⟨t,R,B,a,i,k,q⟩

theorem reduce_to_curves (path : CurveIsotopy) : plane_disk_smoothingSpec :=
  reduce_to_round (round_of_curves path)



namespace Approx

inductive Poly : (Plane → ℝ) → Prop
  | mon (c : ℝ) (i j : ℕ) : Poly (fun z => c * z.1 ^ i * z.2 ^ j)
  | plus {f g} : Poly f → Poly g → Poly (fun z => f z + g z)

variable {f g : Plane → ℝ}

lemma Poly.const (c : ℝ) : Poly (fun _ => c) := by simpa using mon c 0 0

lemma Poly.mul (a : Poly f) (b : Poly g) : Poly (fun x => f x * g x) := by
  induction a with
  | plus _ _ u v => simpa only [add_mul] using u.plus v
  | mon c i j =>
    induction b with
    | plus _ _ u v => simpa only [mul_add] using u.plus v
    | mon d k l =>
      convert mon (c*d) (i+k) (j+l) using 1
      funext x
      rw [pow_add,pow_add]
      ring

lemma Poly.analytic (a : Poly f) (x : Plane) : AnalyticAt ℝ f x := by
  induction a with
  | plus _ _ u v => exact u.add v
  | mon c i j =>
    exact (analyticAt_const.mul ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.pow i)).mul
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.pow j)

lemma Poly.smooth (a : Poly f) : ContDiff ℝ ∞ f :=
  contDiff_iff_contDiffAt.mpr fun x => (a.analytic x).contDiffAt

def polys : Subalgebra ℝ C(Plane,ℝ) where
  carrier := {p | Poly p}
  mul_mem' := fun a b => Poly.mul a b
  add_mem' := fun a b => Poly.plus a b
  algebraMap_mem' := fun r => Poly.const r

lemma separates : polys.SeparatesPoints := by
  intro x y h
  by_cases e : x.1 = y.1
  · refine ⟨_,⟨⟨Prod.snd,continuous_snd⟩,?_,rfl⟩,fun t => h (Prod.ext e t)⟩
    change Poly (Prod.snd : Plane → ℝ)
    simpa using Poly.mon 1 0 1
  · refine ⟨_,⟨⟨Prod.fst,continuous_fst⟩,?_,rfl⟩,e⟩
    change Poly (Prod.fst : Plane → ℝ)
    simpa using Poly.mon 1 1 0

lemma near (h : Continuous f) {K : Set Plane} (c : IsCompact K)
    {ε : ℝ} (p : 0 < ε) : ∃ g, Poly g ∧ ∀ x ∈ K, ‖g x - f x‖ < ε := by
  obtain ⟨g,m,b⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      separates ⟨f,h⟩ c p
  exact ⟨g,m,b⟩

def ex : Plane := (1,0)
def ey : Plane := (0,1)
def part (v : Plane) (f : Plane → ℝ) (x : Plane) := fderiv ℝ f x v

lemma part_add (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) (v : Plane) :
    part v (fun x => f x + g x) = fun x => part v f x + part v g x := by
  funext x
  exact DFunLike.congr_fun (((a.differentiable (by simp) x).hasFDerivAt.add
    (b.differentiable (by simp) x).hasFDerivAt).fderiv) v

lemma part_mon (c : ℝ) (i j : ℕ) (v x : Plane) :
    part v (fun z => c * z.1 ^ i * z.2 ^ j) x =
    c * (i * x.1^(i-1) * v.1) * x.2^j + c*x.1^i*(j*x.2^(j-1)*v.2) := by
  have a := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := x)
  have b := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := x)
  have d := ((a.pow i).const_mul c).mul (b.pow j)
  change fderiv ℝ _ x v = _
  rw [show fderiv ℝ (fun z : Plane => c * z.1 ^ i * z.2 ^ j) x = _ from d.fderiv]
  simp [nsmul_eq_mul]
  ring

lemma part_smooth (a : ContDiff ℝ ∞ f) (v : Plane) : ContDiff ℝ ∞ (part v f) :=
  (a.fderiv_right (by simp)).clm_apply contDiff_const

lemma part_part (a : ContDiff ℝ ∞ f) (v w x : Plane) :
    part w (part v f) x = fderiv ℝ (fderiv ℝ f) x w v := by
  have d : ContDiff ℝ ∞ (fderiv ℝ f) := a.fderiv_right (by simp)
  have h := (d.differentiable (by simp) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) v x)
  unfold part
  rw [h.fderiv]
  simp

lemma swap (a : ContDiff ℝ ∞ f) (v w : Plane) :
    part w (part v f) = part v (part w f) := by
  funext x
  rw [part_part a,part_part a]
  exact a.contDiffAt.isSymmSndFDerivAt (by simp) w v

lemma part_sub (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) (v : Plane) :
    part v (f - g) = part v f - part v g := by
  funext x
  exact DFunLike.congr_fun (((a.differentiable (by simp) x).hasFDerivAt.sub
    (b.differentiable (by simp) x).hasFDerivAt).fderiv) v

lemma Poly.primX (a : Poly f) : ∃ g, Poly g ∧ part ex g = f := by
  induction a with
  | plus _ _ u v =>
    obtain ⟨p,h,rfl⟩ := u
    obtain ⟨q,k,rfl⟩ := v
    exact ⟨_,h.plus k,part_add h.smooth k.smooth _⟩
  | mon c i j =>
    refine ⟨_,mon (c/(i+1:ℝ)) (i+1) j,?_⟩
    funext x
    rw [part_mon]
    simp [ex]
    field_simp
    simp

lemma Poly.primY (a : Poly f) : ∃ g, Poly g ∧ part ey g = f := by
  induction a with
  | plus _ _ u v =>
    obtain ⟨p,h,rfl⟩ := u
    obtain ⟨q,k,rfl⟩ := v
    exact ⟨_,h.plus k,part_add h.smooth k.smooth _⟩
  | mon c i j =>
    refine ⟨_,mon (c/(j+1:ℝ)) i (j+1),?_⟩
    funext x
    rw [part_mon]
    simp [ey]
    field_simp

def px : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0
def py : Plane →L[ℝ] Plane :=
  (0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma Poly.horizontal (a : Poly f) : Poly (f ∘ px) := by
  induction a with
  | plus _ _ u v => exact u.plus v
  | mon c i j =>
    convert mon (c*0^j) i 0 using 1
    funext x
    simp [px]; ring

lemma Poly.vertical (a : Poly f) : Poly (f ∘ py) := by
  induction a with
  | plus _ _ u v => exact u.plus v
  | mon c i j =>
    convert mon (c*0^i) 0 j using 1
    funext x
    simp [py]

lemma part_proj (a : ContDiff ℝ ∞ f) (P : Plane →L[ℝ] Plane) (v : Plane) :
    part v (f ∘ P) = part (P v) f ∘ P := by
  funext x
  exact DFunLike.congr_fun (((a.differentiable (by simp) (P x)).hasFDerivAt.comp x
    P.hasFDerivAt).fderiv) v

lemma part_zero (f : Plane → ℝ) : part 0 f = fun _ => 0 := funext fun _ => map_zero _

lemma line_bound (a : ContDiff ℝ ∞ f) (v z : Plane) {R ε : ℝ} (p : 0 ≤ ε)
    (h : ∀ t ∈ Icc (-R) R, ‖part v f (z + t • v)‖ ≤ ε) {b : ℝ} (m : b ∈ Icc (-R) R) :
    ‖f (z + b • v) - f z‖ ≤ ε * R := by
  have d (t : ℝ) : HasDerivAt (fun r : ℝ => z + r • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add z
  have q (t : ℝ) : HasDerivAt (fun r : ℝ => f (z + r • v)) (part v f (z + t • v)) t :=
    (a.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (d t)
  have z0 : (0:ℝ) ∈ Icc (-R) R := by obtain ⟨u,w⟩ := m; constructor <;> linarith
  have l := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (q t).hasDerivWithinAt) h (convex_Icc _ _) z0 m
  simp only [zero_smul,add_zero,sub_zero,Real.norm_eq_abs] at l ⊢
  exact l.trans (mul_le_mul_of_nonneg_left (abs_le.mpr m) p)


def box (r : ℝ) : Set Plane := Icc (-r) r ×ˢ Icc (-r) r
lemma box_compact (r : ℝ) : IsCompact (box r) := isCompact_Icc.prod isCompact_Icc

lemma linear_bound {D : Plane →L[ℝ] ℝ} {M : ℝ} (p : 0 ≤ M)
    (a : ‖D ex‖ ≤ M) (b : ‖D ey‖ ≤ M) : ‖D‖ ≤ 2*M := by
  apply D.opNorm_le_bound (by positivity)
  intro x
  have h : D x = x.1 • D ex + x.2 • D ey := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp [ex,ey]
  rw [h]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul]
  calc
    _ ≤ ‖x‖ * M + ‖x‖ * M := add_le_add
      (mul_le_mul (norm_fst_le x) a (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (norm_snd_le x) b (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

lemma partial_bounds (a : ContDiff ℝ ∞ f) {r δ : ℝ} (p : 0 ≤ δ)
    (h : ∀ z ∈ box r, ‖part ey (part ex f) z‖ ≤ δ) {x : Plane} (m : x ∈ box r) :
    ‖part ex f x - part ex f (px x)‖ ≤ δ*r ∧
    ‖part ey f x - part ey f (py x)‖ ≤ δ*r := by
  constructor
  · have q := line_bound (part_smooth a ex) ey (px x) p
      (fun t ht => h _ (by simpa [box,px,ey] using
        (show (x.1,t) ∈ box r from ⟨m.1,ht⟩))) m.2
    rwa [show px x + x.2 • ey = x by ext <;> simp [px,ey]] at q
  · rw [swap a ex ey] at h
    have q := line_bound (part_smooth a ey) ex (py x) p
      (fun t ht => h _ (by simpa [box,py,ex] using
        (show (t,x.2) ∈ box r from ⟨ht,m.2⟩))) m.1
    rwa [show py x + x.1 • ex = x by ext <;> simp [py,ex]] at q

lemma approx_gradient (s : ContDiff ℝ ∞ f) {r δ : ℝ} (hr : 0 ≤ r) (p : 0 < δ) :
    ∃ g, Poly g ∧ ∀ x ∈ box r, ‖fderiv ℝ (f - g) x‖ ≤ 2*(δ*r + δ) := by
  obtain ⟨w,wpol,b⟩ := near (part_smooth (part_smooth s ex) ey).continuous (box_compact r) p
  obtain ⟨v,vpol,hv⟩ := wpol.primY
  obtain ⟨u,upol,hu⟩ := vpol.primX
  let F := f - u
  have sf : ContDiff ℝ ∞ F := s.sub upol.smooth
  have h (x) (m : x ∈ box r) : ‖part ey (part ex F) x‖ ≤ δ := by
    unfold F
    rw [part_sub s upol.smooth,hu,part_sub (part_smooth s _) vpol.smooth,hv,
      Pi.sub_apply,norm_sub_rev]
    exact (b x m).le
  obtain ⟨a,pa,ba⟩ := near (part_smooth sf ex).continuous (box_compact r) p
  obtain ⟨b,pb,bb⟩ := near (part_smooth sf ey).continuous (box_compact r) p
  obtain ⟨P,hP,dP⟩ := pa.primX
  obtain ⟨Q,hQ,dQ⟩ := pb.primY
  let V := fun x => (P ∘ px) x + (Q ∘ py) x
  have pv : Poly V := hP.horizontal.plus hQ.vertical
  refine ⟨_,upol.plus pv,?_⟩
  intro x m
  have z : (0:ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr,hr⟩
  obtain ⟨i,j⟩ := partial_bounds sf p.le h m
  have dx : part ex V = a ∘ px := by
    unfold V
    rw [part_add hP.horizontal.smooth hQ.vertical.smooth,part_proj hP.smooth,part_proj hQ.smooth,
      show px ex = ex by ext <;> simp [px,ex],show py ex = 0 by ext <;> simp [py,ex],
      dP,part_zero]
    simp [Function.comp_def]
  have dy : part ey V = b ∘ py := by
    unfold V
    rw [part_add hP.horizontal.smooth hQ.vertical.smooth,part_proj hP.smooth,part_proj hQ.smooth,
      show px ey = 0 by ext <;> simp [px,ey],show py ey = ey by ext <;> simp [py,ey],
      dQ,part_zero]
    simp [Function.comp_def]
  change ‖fderiv ℝ (f - (u + V)) x‖ ≤ _
  rw [← sub_sub]
  refine linear_bound (by positivity) ?_ ?_
  · change ‖part ex (F - V) x‖ ≤ _
    rw [part_sub sf pv.smooth,dx,Pi.sub_apply,Function.comp_apply]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (part ex F (px x)) _).trans
    rw [norm_sub_rev _ (a _)]
    exact add_le_add i (ba (px x) ⟨m.1,z⟩).le
  · change ‖part ey (F - V) x‖ ≤ _
    rw [part_sub sf pv.smooth,dy,Pi.sub_apply,Function.comp_apply]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (part ey F (py x)) _).trans
    rw [norm_sub_rev _ (b _)]
    exact add_le_add j (bb (py x) ⟨z,m.2⟩).le

lemma box_iff {x : Plane} {r : ℝ} : x ∈ box r ↔ ‖x‖ ≤ r := by
  change (x.1 ∈ Icc (-r) r ∧ x.2 ∈ Icc (-r) r) ↔ max ‖x.1‖ ‖x.2‖ ≤ r
  rw [max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_le,abs_le]; rfl

lemma scalar (s : ContDiff ℝ ∞ f) {r ε : ℝ} (hr : 1 ≤ r) (p : 0 < ε) :
    ∃ g, Poly g ∧ ∀ x ∈ box r, ‖f x - g x‖ ≤ ε ∧
      ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ ε := by
  have h : 0 < r := by linarith
  let δ := ε / (2*(r+1)*r)
  have pos : 0 < δ := by unfold δ; positivity
  have eq : 2 * (δ*r + δ) * r = ε := by
    unfold δ
    field_simp
  have le : 2 * (δ*r + δ) ≤ ε := by
    exact (le_mul_of_one_le_right (by positivity) hr).trans_eq eq
  obtain ⟨g,a,b⟩ := approx_gradient s h.le pos
  refine ⟨_,a.plus (Poly.const (f 0 - g 0)),?_⟩
  intro x m
  constructor
  · have cv : Convex ℝ (box r) := (convex_Icc _ _).prod (convex_Icc _ _)
    have w := cv.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => ((s.sub a.smooth).differentiable (by simp) z)) b
      (box_iff.mpr (show ‖(0:Plane)‖ ≤ r by simpa using h.le)) m
    rw [sub_zero] at w
    rw [← sub_sub]
    exact w.trans ((mul_le_mul_of_nonneg_left (box_iff.mp m) (by positivity)).trans_eq eq)
  · have v := (b x m).trans le
    rw [fderiv_sub (s.differentiable (by simp) x) (a.smooth.differentiable (by simp) x)] at v
    rwa [fderiv_add_const]

def Pair (A : Plane → Plane) : Prop :=
  Poly (Prod.fst ∘ A) ∧ Poly (Prod.snd ∘ A)

lemma Pair.smooth (a : Pair A) : ContDiff ℝ ∞ A := a.1.smooth.prodMk a.2.smooth

lemma Pair.analytic (a : Pair A) (x : Plane) : AnalyticAt ℝ A x :=
  (a.1.analytic x).prod (a.2.analytic x)

def jet (A : Plane → Plane) (x : Plane) : Jet := (A x,fderiv ℝ A x)

lemma vector (s : ContDiff ℝ ∞ A) {r ε : ℝ} (hr : 1 ≤ r) (p : 0 < ε) :
    ∃ B, Pair B ∧ ∀ x ∈ box r, dist (jet A x) (jet B x) ≤ ε := by
  have u := contDiff_fst.comp s
  have v := contDiff_snd.comp s
  obtain ⟨f,a,m⟩ := scalar u hr p
  obtain ⟨g,b,n⟩ := scalar v hr p
  refine ⟨fun x => (f x,g x),⟨a,b⟩,?_⟩
  intro x hx
  have j := m x hx
  have k := n x hx
  rw [dist_eq_norm,Prod.norm_def,max_le_iff]
  constructor
  · exact (Prod.norm_def _).trans_le (max_le j.1 k.1)
  · have d : HasFDerivAt A _ x :=
      (u.differentiable (by simp) x).hasFDerivAt.prodMk (v.differentiable (by simp) x).hasFDerivAt
    have e := (a.smooth.differentiable (by simp) x).hasFDerivAt.prodMk
      (b.smooth.differentiable (by simp) x).hasFDerivAt
    change ‖fderiv ℝ A x - fderiv ℝ (fun y => (f y,g y)) x‖ ≤ ε
    rw [d.fderiv,e.fderiv]
    have w : ∀ D E U V : Plane →L[ℝ] ℝ,
        D.prod E - U.prod V = (D-U).prod (E-V) := fun _ _ _ _ => rfl
    rw [w,ContinuousLinearMap.opNorm_prod,Prod.norm_def]
    exact max_le j.2 k.2


theorem approximate (s : ContDiff ℝ ∞ A) :
    ∃ F : ℕ → Plane → Plane, (∀ n, Pair (F n)) ∧ Approaches atTop F A := by
  choose F a b using fun n : ℕ => vector s (show 1 ≤ (n:ℝ)+1 by simp)
    (show 0 < 1 / ((n:ℝ)+1) by positivity)
  refine ⟨F,a,?_⟩
  intro x
  have c : Continuous (jet A) := s.continuous.prodMk (s.continuous_fderiv (by simp))
  have u : Tendsto (fun z : ℕ × Plane => jet A z.2) (atTop ×ˢ 𝓝 x) (𝓝 (jet A x)) :=
    c.continuousAt.tendsto.comp tendsto_snd
  apply Metric.tendsto_nhds.mpr
  intro ε p
  have small : ∀ᶠ n : ℕ in atTop, 1 / ((n:ℝ)+1) < ε/2 :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos p))
  have big : ∀ᶠ n : ℕ in atTop, ‖x‖ + 1 ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have close : ∀ᶠ y in 𝓝 x, ‖y‖ < ‖x‖ + 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by linarith))
  filter_upwards [tendsto_fst.eventually (small.and big),tendsto_snd.eventually close,
    Metric.tendsto_nhds.mp u (ε/2) (half_pos p)] with z h k l
  have m : z.2 ∈ box ((z.1:ℝ)+1) := box_iff.mpr
    (k.le.trans (h.2.trans (le_add_of_nonneg_right zero_le_one)))
  change dist (jet (F z.1) z.2) (jet A x) < ε
  apply lt_of_le_of_lt (dist_triangle _ (jet A z.2) _)
  rw [dist_comm (jet (F z.1) z.2)]
  exact (add_lt_add ((b z.1 z.2 m).trans_lt h.1) l).trans_eq (add_halves ε)

end Approx

/-- For a regular compact circle the smooth embedding can be changed by
a global diffeomorphism of the target to have polynomial coordinates nearby. -/
lemma polynomial_collar (o : IsOpen U) (sub : circle R ⊆ U)
    (emb : IsOpenEmbedding H) (h : Regular U H) :
    ∃ L M P : Plane → Plane, Equivalence L M ∧ Approx.Pair P ∧
      L ∘ H =ᶠ[𝓝ˢ (circle R)] P := by
  obtain ⟨A,s,e⟩ := patch_near (compact_circle R) o sub h.1
  have b : EqOn A H (circle R) := eventuallyEq_principal.mp (e.filter_mono principal_le_nhdsSet)
  have d (x) (m : x ∈ circle R) : (fderiv ℝ A x).IsInvertible := by
    obtain ⟨D,z⟩ := h.2 x (sub m)
    rw [(e.filter_mono (nhds_le_nhdsSet m)).fderiv_eq,z.fderiv]
    exact ⟨D,rfl⟩
  obtain ⟨F,a,q⟩ := Approx.approximate s
  obtain ⟨n,L,M,w,t⟩ := (q.move (compact_circle R) s (fun i => (a i).smooth)
    (b.injOn_iff.mpr emb.injective.injOn) d).exists
  exact ⟨L,M,F n,w,a n,(e.symm.fun_comp L).trans t⟩

def AnalyticCircle : Prop :=
  ∀ (R : ℝ), 0 < R → ∀ B : Plane → Plane, IsOpenEmbedding B →
    (∀ x ∈ circle R, AnalyticAt ℝ B x ∧ (fderiv ℝ B x).IsInvertible) →
    Extends (𝓟 (circle R)) B

lemma round_of_analytic (solve : AnalyticCircle) : RoundFill := by
  intro r hr H emb h
  let R := r + 1
  have lt : r < R := by unfold R; linarith
  have p := hr.trans lt
  have o : IsOpen {x | r < radiusSq x} := isOpen_lt continuous_const radius_cont
  have sub : circle R ⊆ {x | r < radiusSq x} :=
    fun x m => lt.trans_eq (show radiusSq x = R from m).symm
  obtain ⟨L,M,P,w,a,q⟩ := polynomial_collar o sub emb h
  have v : Extends (𝓟 (circle R)) (L ∘ H) := by
    refine solve R p _ (w.openEmbedding.comp emb) ?_
    intro x m
    obtain ⟨D,d⟩ := (w.1.comp h (mapsTo_univ _ _)).2 x (sub m)
    exact ⟨(a.analytic x).congr (q.filter_mono (nhds_le_nhdsSet m)).symm,⟨D,d.fderiv.symm⟩⟩
  have e : Extends (𝓟 (circle R)) H :=
    v.post (M := L) (L := M) ⟨w.2.1,w.1,w.2.2.2,w.2.2.1⟩
      (Eventually.of_forall fun _ => w.2.2.1 _)
  obtain ⟨t,B,i,j,k,l⟩ := germ_band lt (values_to_germ p emb o sub h e)
  exact ⟨t,R,B,i,j,k,l⟩

theorem reduce_to_analytic (solve : AnalyticCircle) : plane_disk_smoothingSpec :=
  reduce_to_round (round_of_analytic solve)

namespace Conformal
open D12Complex Metric

abbrev coord := Complex.equivRealProdCLM
def disk (R : ℝ) : Set Plane := {z | radiusSq z < R}
def unit : Set ℂ := ball 0 1

lemma disk_open (R : ℝ) : IsOpen (disk R) := isOpen_lt radius_cont continuous_const

lemma disk_zero (p : 0 < R) : (0 : Plane) ∈ disk R := by simpa [disk,radiusSq] using p

lemma disk_simple (p : 0 < R) : IsSimplyConnected (disk R) := by
  have eq : disk R = coord '' ball 0 (Real.sqrt R) := by
    ext x
    obtain ⟨z,rfl⟩ := coord.surjective x
    rw [coord.injective.mem_set_image,mem_ball_zero_iff,← sq_lt_sq₀ (norm_nonneg _)
      (Real.sqrt_nonneg _),Real.sq_sqrt p.le,Complex.sq_norm,Complex.normSq_apply]
    change z.re ^ 2 + z.im ^ 2 < R ↔ _
    simp only [pow_two]
  rw [eq]
  apply coord.toHomeomorph.isEmbedding.isSimplyConnected_image.mpr
  let := (convex_ball (0:ℂ) (Real.sqrt R)).contractibleSpace
    ⟨0,mem_ball_self (Real.sqrt_pos.mpr p)⟩
  exact inferInstanceAs (SimplyConnectedSpace (ball (0:ℂ) (Real.sqrt R)))

lemma uniformize (p : 0 < R) {B : Plane → ℂ} (h : IsOpenEmbedding B) :
    ∃ f g : ℂ → ℂ, BiholomorphicPair (B '' disk R) unit f g ∧ f (B 0) = 0 := by
  have si := h.isEmbedding.isSimplyConnected_image.mpr (disk_simple p)
  have dom : IsDomain (B '' disk R) :=
    ⟨si.nonempty,h.isOpenMap _ (disk_open R),si.isPathConnected.isConnected.isPreconnected⟩
  have prop : B '' disk R ≠ univ := by
    intro e
    apply ((compact_round R).image h.continuous).ne_univ
    exact univ_subset_iff.mp (by rw [← e]; exact image_mono (fun _ m => (show _ < R from m).le))
  obtain ⟨f,⟨⟨g,pair⟩,zero,_⟩,_⟩ := RiemannMapping.normalized_riemann_mapping
    _ dom si prop (B 0) (mem_image_of_mem _ (disk_zero p))
  exact ⟨f,g,pair,zero⟩

variable {Ω : Set ℂ} {f g : ℂ → ℂ}

open Classical in
def modulus (Ω : Set ℂ) (f : ℂ → ℂ) (z : ℂ) : ℝ := if z ∈ Ω then ‖f z‖ else 1

lemma inside (z : ℂ) (m : z ∈ Ω) : modulus Ω f z = ‖f z‖ := by simp [modulus,m]
lemma outside (z : ℂ) (m : z ∉ Ω) : modulus Ω f z = 1 := by simp [modulus,m]

lemma mod_lt (h : BiholomorphicPair Ω unit f g) {z : ℂ} (m : z ∈ Ω) :
    modulus Ω f z < 1 := by
  rw [inside _ m]
  exact mem_ball_zero_iff.mp (h.2.2.1 m)

lemma mod_cont (h : BiholomorphicPair Ω unit f g) : Continuous (modulus Ω f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases m : x ∈ Ω
  · apply (h.1.2 x m).continuousAt.norm.congr
    filter_upwards [h.1.1.mem_nhds m] with y my using (inside y my).symm
  change Tendsto (modulus Ω f) (𝓝 x) (𝓝 (modulus Ω f x))
  rw [outside _ m,tendsto_order]
  constructor
  · intro a ha
    have sub : closedBall (0:ℂ) a ⊆ unit := closedBall_subset_ball ha
    have c := (isCompact_closedBall (0:ℂ) a).image_of_continuousOn
      (show ContinuousOn g (closedBall 0 a) from fun z mz =>
        (h.2.1.2 z (sub mz)).continuousAt.continuousWithinAt)
    have n : x ∉ g '' closedBall 0 a := by
      rintro ⟨z,hz,rfl⟩
      exact m (h.2.2.2.1 (sub hz))
    filter_upwards [c.isClosed.isOpen_compl.mem_nhds n] with y hy
    by_cases k : y ∈ Ω
    · rw [inside _ k]
      exact lt_of_not_ge fun u => hy ⟨f y,mem_closedBall_zero_iff.mpr u,h.2.2.2.2.1 k⟩
    · rwa [outside _ k]
  · intro a ha
    filter_upwards with y
    by_cases k : y ∈ Ω
    · exact (mod_lt h k).trans ha
    · rwa [outside _ k]


open scoped ComplexConjugate

def upper (r : ℝ) := {z : ℂ | ‖z‖ < r ∧ 0 < z.im}

lemma upper_open (r : ℝ) : IsOpen (upper r) :=
  (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)

lemma upper_connected {r : ℝ} (p : 0 < r) : IsConnected (upper r) := by
  have a : ((r/2 : ℝ) : ℂ) * Complex.I ∈ upper r := by
    simp [upper,abs_of_pos p,half_lt_self p,p]
  have cv : Convex ℝ (upper r) := by
    rw [show upper r = ball 0 r ∩ {z : ℂ | 0 < z.im} by ext; simp [upper,mem_ball]]
    exact (convex_ball _ _).inter (convex_halfSpace_gt Complex.imLm.isLinear 0)
  exact ⟨⟨_,a⟩,cv.isPreconnected⟩

lemma analytic_of_holo {U : Set ℂ} {q : ℂ → ℂ} (h : HolomorphicOn U q) :
    AnalyticOnNhd ℂ q U :=
  (show DifferentiableOn ℂ q U from fun x m => (h.2 x m).differentiableWithinAt).analyticOnNhd h.1

lemma unit_factor {r : ℝ} (p : 0 < r) {q E : ℂ → ℂ}
    (a : HolomorphicOn (upper r) q) (b : HolomorphicOn (ball 0 r) E)
    (n : ∀ z ∈ upper r, ‖q z‖ = ‖E z‖) (nz : ∀ z ∈ upper r, E z ≠ 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ upper r, c * E z = q z := by
  let u := fun z => q z / E z
  have d : DifferentiableOn ℂ u (upper r) := by
    intro z m
    exact ((a.2 z m).div (b.2 z (mem_ball_zero_iff.mpr m.1)) (nz z m)).differentiableWithinAt
  have w (z) (m : z ∈ upper r) : ‖u z‖ = 1 := by
    rw [show u z = q z / E z from rfl,norm_div,n z m,div_self (norm_ne_zero_iff.mpr (nz z m))]
  obtain ⟨x,m⟩ := (upper_connected p).nonempty
  have ma : IsMaxOn (norm ∘ u) (upper r) x := fun z k => (w z k).trans_le (w x m).symm.le
  have e := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (upper_connected p).isPreconnected
    (upper_open _) d m ma
  exact ⟨u x,w x m,fun z k => (eq_div_iff (nz z k)).mp (e k).symm⟩

variable {γ : ℂ → ℂ}

/-- Continue the conformal map from one side of an analytic arc, using
the known modulus at the boundary, without assuming boundary values. -/
lemma reflect_modulus (h : BiholomorphicPair Ω unit f g) {r : ℝ} (p : 0 < r)
    (a : HolomorphicOn (ball 0 r) γ)
    (side : ∀ z ∈ ball (0:ℂ) r, γ z ∈ Ω ↔ 0 < z.im)
    (nz : ∀ z ∈ ball (0:ℂ) r, 0 < modulus Ω f (γ z)) :
    ∃ (s : ℝ) (F : ℂ → ℂ), 0 < s ∧ s ≤ r ∧ HolomorphicOn (ball 0 s) F ∧
      EqOn F (f ∘ γ) (upper s) ∧
      ∀ z ∈ ball (0:ℂ) s, ‖F z‖ = Real.exp
        (HarmonicReflection.oddReflection (fun w => Real.log (modulus Ω f (γ w))) z) := by
  let u := fun w => Real.log (modulus Ω f (γ w))
  have co : ContinuousOn u (ball 0 r) := fun z m =>
    (((mod_cont h).continuousAt.comp (a.2 z m).continuousAt).log
      (nz z m).ne').continuousWithinAt
  have hol : HolomorphicOn (upper r) (f ∘ γ) := by
    refine ⟨upper_open _,?_⟩
    intro z m
    have b : z ∈ ball (0:ℂ) r := mem_ball_zero_iff.mpr m.1
    exact (h.1.2 _ ((side z b).mpr m.2)).comp z (a.2 z b)
  have hu : HarmonicOn (upper r) u := by
    apply (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ (upper_open r)).mpr
    intro z m
    have b : z ∈ ball (0:ℂ) r := mem_ball_zero_iff.mpr m.1
    have ne := nz z b
    rw [inside _ ((side z b).mpr m.2)] at ne
    have t := (analytic_of_holo hol z m).harmonicAt_log_norm (norm_pos_iff.mp ne)
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mp t
    filter_upwards [(upper_open r).mem_nhds m] with y k
    exact congrArg Real.log (inside _ ((side y (mem_ball_zero_iff.mpr k.1)).mpr k.2)).symm
  have ref := HarmonicReflection.harmonic_oddReflection r u p hu
    (co.mono (fun _ m => mem_ball_zero_iff.mpr m.1)) (by
      intro z m q
      unfold u
      rw [outside _ (show γ z ∉ Ω by rw [side z (mem_ball_zero_iff.mpr m),q]; simp),Real.log_one])
  obtain ⟨s,sp,sub,G,k,e⟩ := LocalConjugateRegularity.local_holomorphic_real_part
    _ _ ref 0 (mem_ball_self p)
  have sr : s ≤ r := by
    by_contra! lt
    exact (mem_ball_zero_iff.mp (sub (show (r:ℂ) ∈ ball 0 s by
      simpa [mem_ball_zero_iff,abs_of_pos p] using lt))).not_ge
        (by simp [abs_of_pos p])
  let E := fun z => Complex.exp (G z)
  have he : HolomorphicOn (ball 0 s) E :=
    ⟨isOpen_ball,fun z m => (k.2 z m).cexp⟩
  have w (z) (m : z ∈ ball (0:ℂ) s) : ‖E z‖ =
      Real.exp (HarmonicReflection.oddReflection u z) := by
    unfold E
    exact (Complex.norm_exp _).trans (congrArg Real.exp (e m))
  have i : upper s ⊆ upper r := fun _ m => ⟨m.1.trans_le sr,m.2⟩
  obtain ⟨c,hc,eq⟩ := unit_factor sp
    (show HolomorphicOn (upper s) (f ∘ γ) from ⟨upper_open _,fun z m => hol.2 z (i m)⟩)
    he (by
      intro z m
      have b := mem_ball_zero_iff.mpr (show ‖z‖ < s from m.1)
      rw [w z b,HarmonicReflection.oddReflection_of_pos u m.2]
      unfold u
      rw [Real.exp_log (nz z (sub b)),inside _ ((side z (sub b)).mpr m.2)]
      rfl) (fun z _ => Complex.exp_ne_zero _)
  refine ⟨s,fun z => c * E z,sp,sr,⟨isOpen_ball,fun z m => (he.2 z m).const_mul c⟩,
    fun {z} m => eq z m,?_⟩
  intro z m
  rw [norm_mul,hc,one_mul,w z m]

variable {s : ℝ} {F : ℂ → ℂ}

lemma conj_ball {z : ℂ} (m : z ∈ ball (0:ℂ) s) : conj z ∈ ball (0:ℂ) s := by
  simpa [mem_ball_zero_iff] using m

lemma inversion (p : 0 < s) (h : HolomorphicOn (ball 0 s) F)
    (u : ℂ → ℝ) (e : ∀ z ∈ ball (0:ℂ) s, ‖F z‖ =
      Real.exp (HarmonicReflection.oddReflection u z)) :
    ∀ z ∈ ball (0:ℂ) s, F z * conj (F (conj z)) = 1 := by
  let P := fun z => F z * conj (F (conj z))
  have d : DifferentiableOn ℂ P (ball 0 s) := by
    intro z m
    have a : DifferentiableAt ℂ (fun w => conj (F (conj w))) z := by
      simpa only [Function.comp_def,starRingEnd_apply,star_star] using (h.2 _ (conj_ball m)).conj_conj
    exact ((h.2 z m).mul a).differentiableWithinAt
  have n (z) (m : z ∈ ball (0:ℂ) s) : ‖P z‖ = 1 := by
    unfold P
    rw [norm_mul,Complex.norm_conj,e z m,e _ (conj_ball m),
      HarmonicReflection.oddReflection_conj,← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have m := mem_ball_self (x := (0:ℂ)) p
  have ma : IsMaxOn (norm ∘ P) (ball 0 s) 0 := fun z k => (n z k).trans_le (n 0 m).symm.le
  have same := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball _ _).isPreconnected
    isOpen_ball d m ma
  have b : ‖F 0‖ = 1 := by
    rw [e 0 m,HarmonicReflection.oddReflection_of_zero u Complex.zero_im,Real.exp_zero]
  intro z hz
  calc
    _ = P 0 := same hz
    _ = 1 := by
      unfold P
      rw [map_zero,Complex.mul_conj,← Complex.sq_norm,b]
      simp

lemma inverse_limit (p : 0 < s) (h : HolomorphicOn (ball 0 s) F)
    (k : ∀ z ∈ ball (0:ℂ) s, ‖F z‖ < 1 ↔ 0 < z.im)
    (e : ∀ z ∈ upper s, g (F z) = γ z)
    {z : ℂ} (m : z ∈ ball (0:ℂ) s) (cz : ContinuousAt γ z) :
    Tendsto g (𝓝[unit] (F z)) (𝓝 (γ z)) := by
  have op := (analytic_of_holo h).is_constant_or_isOpen (convex_ball _ _).isPreconnected
  have n : ¬ ∃ w, ∀ y ∈ ball (0:ℂ) s, F y = w := by
    rintro ⟨w,hw⟩
    obtain ⟨a,ma⟩ := (upper_connected p).nonempty
    have a' := mem_ball_zero_iff.mpr (show ‖a‖ < s from ma.1)
    have q := (k a a').mpr ma.2
    have z0 := mem_ball_self (x := (0:ℂ)) p
    rw [hw a a',← hw 0 z0] at q
    exact lt_irrefl _ ((k 0 z0).mp q)
  intro V hv
  obtain ⟨W,b,w,zw⟩ := _root_.mem_nhds_iff.mp (inter_mem (cz hv) (isOpen_ball.mem_nhds m))
  have sub : W ⊆ ball 0 s := b.trans inter_subset_right
  have o := op.resolve_left n W sub w
  change g ⁻¹' V ∈ 𝓝[unit] (F z)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (o.mem_nhds (mem_image_of_mem F zw)),
    self_mem_nhdsWithin] with y hy my
  obtain ⟨x,hx,rfl⟩ := hy
  have mx := sub hx
  have a : x ∈ upper s := ⟨mem_ball_zero_iff.mp mx,(k x mx).mp (mem_ball_zero_iff.mp my)⟩
  change g (F x) ∈ V
  rw [e x a]
  exact (b hx).1


lemma unit_neBot {z : ℂ} (m : ‖z‖ ≤ 1) : (𝓝[unit] z).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot,unit,closure_ball _ one_ne_zero]
  exact mem_closedBall_zero_iff.mpr m

/-- On the closed upper side, the inverse has a unique limit at each
image point. On the lower side use the reciprocal reflection identity. -/
lemma reflected_inj
    (k : ∀ z ∈ ball (0:ℂ) s, ‖F z‖ ≤ 1 ↔ 0 ≤ z.im)
    (inv : ∀ z ∈ ball (0:ℂ) s, F z * conj (F (conj z)) = 1)
    (j : InjOn γ (ball 0 s))
    (t : ∀ z ∈ ball (0:ℂ) s, Tendsto g (𝓝[unit] (F z)) (𝓝 (γ z))) :
    InjOn F (ball 0 s) := by
  have aux (z w : ℂ) (m : z ∈ ball (0:ℂ) s) (n : w ∈ ball (0:ℂ) s)
      (u : 0 ≤ z.im) (e : F z = F w) : z = w := by
    have := unit_neBot ((k z m).mpr u)
    have a := t w n
    rw [← e] at a
    exact j m n (tendsto_nhds_unique (t z m) a)
  intro z m w n e
  rcases le_or_gt 0 z.im with a | a
  · exact aux _ _ m n a e
  have ne : F z ≠ 0 := left_ne_zero_of_mul_eq_one (inv z m)
  have b := inv w n
  rw [← e] at b
  have eq := (starRingEnd ℂ).injective (mul_left_cancel₀ ne ((inv z m).trans b.symm))
  exact (starRingEnd ℂ).injective
    (aux _ _ (conj_ball m) (conj_ball n) (by simpa using (neg_nonneg.mpr a.le)) eq)

structure Reflected (γ f g : ℂ → ℂ) (s : ℝ) (F : ℂ → ℂ) : Prop where
  pos : 0 < s
  hol : HolomorphicOn (ball 0 s) F
  inj : InjOn F (ball 0 s)
  agree : EqOn F (f ∘ γ) (upper s)
  value : ‖F 0‖ = 1
  side : ∀ z ∈ ball (0:ℂ) s, F z ∈ unit ↔ 0 < z.im
  lim : Tendsto g (𝓝[unit] (F 0)) (𝓝 (γ 0))

lemma Reflected.regular (b : Reflected γ f g s F) : deriv F 0 ≠ 0 :=
  UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero _ _
    ⟨⟨0,mem_ball_self b.pos⟩,isOpen_ball,(convex_ball _ _).isPreconnected⟩
    b.hol b.inj 0 (mem_ball_self b.pos)

lemma reflect (h : BiholomorphicPair Ω unit f g) {r : ℝ} (p : 0 < r)
    (a : HolomorphicOn (ball 0 r) γ) (j : InjOn γ (ball 0 r))
    (side : ∀ z ∈ ball (0:ℂ) r, γ z ∈ Ω ↔ 0 < z.im) :
    ∃ (s : ℝ) (F : ℂ → ℂ), s ≤ r ∧ Reflected γ f g s F := by
  have m := mem_ball_self (x := (0:ℂ)) p
  have n : γ 0 ∉ Ω := by simp [side _ m]
  have ev : ∀ᶠ z in 𝓝 (0:ℂ), 0 < modulus Ω f (γ z) :=
    ((mod_cont h).continuousAt.comp (a.2 _ m).continuousAt).eventually
      (Ioi_mem_nhds (by change 0 < modulus Ω f (γ 0); rw [outside _ n]; norm_num))
  obtain ⟨d,hd,b⟩ := Metric.mem_nhds_iff.mp ev
  have dr : ball (0:ℂ) (min d r) ⊆ ball 0 r := ball_subset_ball (min_le_right _ _)
  have nz (z) (u : z ∈ ball (0:ℂ) (min d r)) : 0 < modulus Ω f (γ z) :=
    b (ball_subset_ball (min_le_left _ _) u)
  obtain ⟨s,F,sp,sd,hol,agree,e⟩ := reflect_modulus h (lt_min hd p)
    (show HolomorphicOn (ball 0 (min d r)) γ from ⟨isOpen_ball,fun _ k => a.2 _ (dr k)⟩)
    (fun z k => side z (dr k)) nz
  have sub : ball (0:ℂ) s ⊆ ball 0 (min d r) := ball_subset_ball sd
  let u := fun z => Real.log (modulus Ω f (γ z))
  have neg (z) (k : z ∈ ball (0:ℂ) s) (im : 0 < z.im) : u z < 0 :=
    Real.log_neg (nz z (sub k)) (mod_lt h ((side z (dr (sub k))).mpr im))
  have signs (z) (k : z ∈ ball (0:ℂ) s) :
      (‖F z‖ < 1 ↔ 0 < z.im) ∧ (‖F z‖ ≤ 1 ↔ 0 ≤ z.im) := by
    rw [e z k,Real.exp_lt_one_iff,Real.exp_le_one_iff]
    rcases lt_trichotomy z.im 0 with i|i|i
    · have v := neg _ (conj_ball k) (by simpa using (neg_pos.mpr i))
      rw [HarmonicReflection.oddReflection_of_neg u i]
      simp [not_le.mpr i,not_lt.mpr i.le,not_le.mpr (neg_pos.mpr v),
        not_lt.mpr (neg_pos.mpr v).le]
    · rw [HarmonicReflection.oddReflection_of_zero u i,i]; simp
    · rw [HarmonicReflection.oddReflection_of_pos u i]
      exact ⟨iff_of_true (neg z k i) i,iff_of_true (neg z k i).le i.le⟩
  have lim (z) (k : z ∈ ball (0:ℂ) s) : Tendsto g (𝓝[unit] (F z)) (𝓝 (γ z)) := by
    apply inverse_limit sp hol (fun z m => (signs z m).1) _ k (a.2 _ (dr (sub k))).continuousAt
    intro y my
    rw [agree my]
    exact h.2.2.2.2.1 ((side y (dr (sub (mem_ball_zero_iff.mpr my.1)))).mpr my.2)
  have inj := reflected_inj (fun z m => (signs z m).2) (inversion sp hol u e)
    (j.mono (sub.trans dr)) lim
  refine ⟨s,F,sd.trans (min_le_right _ _),sp,hol,inj,agree,?_,?_,lim _ (mem_ball_self sp)⟩
  · rw [e _ (mem_ball_self sp),HarmonicReflection.oddReflection_of_zero u Complex.zero_im,
      Real.exp_zero]
  · exact fun z m => mem_ball_zero_iff.trans (signs z m).1


/-- The sign of a defining function in a holomorphic arc chart is determined
by one transverse derivative. Strict differentiability gives a uniform
comparison with the projection onto the real diameter. -/
lemma sides {v : ℂ → ℝ} {D : ℂ →L[ℝ] ℝ} (d : HasStrictFDerivAt v D 0)
    (ne : D ≠ 0) (e : ∀ᶠ t : ℝ in 𝓝 0, v t = R) :
    (∀ᶠ z in 𝓝 (0:ℂ), v z < R ↔ 0 < z.im) ∨
    (∀ᶠ z in 𝓝 (0:ℂ), v z < R ↔ z.im < 0) := by
  have r : D 1 = 0 := by
    have h : HasFDerivAt v D ((0:ℝ) : ℂ) := by simpa using d.hasFDerivAt
    have t := h.comp_hasDerivAt 0 (Complex.ofRealCLM.hasDerivAt (x := 0))
    exact t.unique ((hasDerivAt_const (0:ℝ) R).congr_of_eventuallyEq e)
  have n : D Complex.I ≠ 0 := by
    intro i
    apply ne
    ext z
    calc
      D z = D (z.re • (1:ℂ) + z.im • Complex.I) := by simp [Complex.real_smul]
      _ = 0 := by rw [map_add,map_smul,map_smul,r,i,smul_zero,smul_zero,zero_add]
  have c : Tendsto (fun z : ℂ => (z,(z.re:ℂ))) (𝓝 0) (𝓝 (0,0)) := by
    simpa using (continuous_id.prodMk
      (Complex.continuous_ofReal.comp Complex.continuous_re)).tendsto 0
  have a : ∀ᶠ z in 𝓝 (0:ℂ),
      |v z - R - z.im * D Complex.I| ≤ |D Complex.I| / 2 * |z.im| := by
    have m : Tendsto Complex.re (𝓝 0) (𝓝 0) := Complex.continuous_re.tendsto _
    filter_upwards [m.eventually e,c.eventually (d.isLittleO.bound
      (half_pos (abs_pos.mpr n)))] with z hz q
    change ‖v z - v (z.re:ℂ) - D (z - z.re)‖ ≤ _ * ‖z - z.re‖ at q
    have eq : z - (z.re:ℂ) = z.im • Complex.I := by
      rw [Complex.real_smul,sub_eq_iff_eq_add,add_comm,Complex.re_add_im]
    rw [hz,eq,map_smul,norm_smul,Complex.norm_I,mul_one,smul_eq_mul,
      Real.norm_eq_abs,Real.norm_eq_abs] at q
    exact q
  rcases lt_or_gt_of_ne n with b | b
  · left
    filter_upwards [a] with z hz
    rw [abs_of_neg b,abs_le] at hz
    rcases le_or_gt z.im 0 with l|l
    · rw [abs_of_nonpos l] at hz
      exact iff_of_false (by nlinarith) (not_lt.mpr l)
    · rw [abs_of_pos l] at hz
      exact iff_of_true (by nlinarith) l
  · right
    filter_upwards [a] with z hz
    rw [abs_of_pos b,abs_le] at hz
    rcases lt_or_ge z.im 0 with l|l
    · rw [abs_of_neg l] at hz
      exact iff_of_true (by nlinarith) l
    · rw [abs_of_nonneg l] at hz
      exact iff_of_false (by nlinarith) (not_lt.mpr l)

def orbit (x : Plane) (t : ℝ) := Real.cos t • x + Real.sin t • rot x

lemma orbit_deriv (x : Plane) : HasDerivAt (orbit x) (rot x) 0 := by
  simpa [orbit] using! ((Real.hasDerivAt_cos 0).smul_const x).add
    ((Real.hasDerivAt_sin 0).smul_const (rot x))

lemma orbit_circle {x : Plane} (m : x ∈ circle R) (t : ℝ) : orbit x t ∈ circle R := by
  change radiusSq (orbit x t) = R
  rw [← show radiusSq x = R from m]
  simp [orbit,radiusSq,rot]
  linear_combination (x.1^2 + x.2^2) * Real.sin_sq_add_cos_sq t

lemma complexify {P : Plane → ℝ} (pol : Approx.Poly P) (x : Plane) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ t : ℝ, q t = P (orbit x t) := by
  induction pol with
  | plus _ _ u v =>
    obtain ⟨q,s,a⟩ := u
    obtain ⟨r,t,b⟩ := v
    exact ⟨q+r,s.add t,fun y => by simp [a,b]⟩
  | mon c i j =>
    refine ⟨fun z => (c:ℂ) * (Complex.cos z * x.1 - Complex.sin z * x.2)^i *
      (Complex.cos z * x.2 + Complex.sin z * x.1)^j,by fun_prop,?_⟩
    intro t
    simp [orbit,rot,sub_eq_add_neg]

lemma parametrization {P : Plane → Plane} (pol : Approx.Pair P) (x : Plane) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ t : ℝ, q t = coord.symm (P (orbit x t)) := by
  obtain ⟨a,u,r⟩ := complexify pol.1 x
  obtain ⟨b,v,s⟩ := complexify pol.2 x
  refine ⟨fun z => a z + b z * Complex.I,by fun_prop,?_⟩
  intro t
  dsimp only; rw [r,s]
  exact (Complex.equivRealProdCLM_symm_apply _).symm


lemma orbit_zero (x : Plane) : orbit x 0 = x := by simp [orbit]

lemma rot_ne {x : Plane} (p : 0 < R) (m : x ∈ circle R) : rot x ≠ 0 := by
  have w : radiusSq (rot x) = R := by
    rw [← show radiusSq x = R from m]
    simp [radiusSq,rot,add_comm]
  intro k
  rw [k,show radiusSq 0 = 0 by simp [radiusSq]] at w
  exact p.ne w

lemma param_deriv {P : Plane → Plane} (pol : Approx.Pair P)
    {x : Plane} (p : 0 < R) (m : x ∈ circle R) (d : (fderiv ℝ P x).IsInvertible)
    (a : Differentiable ℂ γ) (e : ∀ t : ℝ, γ t = coord.symm (P (orbit x t))) :
    deriv γ 0 ≠ 0 := by
  have b : HasDerivAt γ (deriv γ 0) ((0:ℝ):ℂ) := by simpa using (a 0).hasDerivAt
  have c := b.comp_ofReal
  have j : HasFDerivAt P (fderiv ℝ P x) (orbit x 0) := by
    rw [orbit_zero]
    exact (pol.smooth.differentiable (by simp) x).hasFDerivAt
  have t := coord.symm.hasFDerivAt.comp_hasDerivAt 0 (j.comp_hasDerivAt 0 (orbit_deriv x))
  have w := c.unique (t.congr_of_eventuallyEq (Eventually.of_forall e))
  rw [w]
  obtain ⟨D,z⟩ := d
  change coord.symm (fderiv ℝ P x (rot x)) ≠ 0
  rw [← z]
  exact fun h => rot_ne p m (D.injective (coord.symm.injective
    (h.trans (by simp))))

lemma strict_chart {V : ℂ → ℝ} (a : Differentiable ℂ γ) (d : deriv γ 0 ≠ 0)
    (b : ContDiff ℝ ∞ V) (u : fderiv ℝ V (γ 0) ≠ 0)
    (e : ∀ᶠ t : ℝ in 𝓝 0, V (γ t) = R) :
    (∀ᶠ z in 𝓝 (0:ℂ), V (γ z) < R ↔ 0 < z.im) ∨
    (∀ᶠ z in 𝓝 (0:ℂ), V (γ z) < R ↔ z.im < 0) := by
  let D := (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv γ 0) d)).restrictScalars ℝ
  have j : HasFDerivAt γ (D : ℂ →L[ℝ] ℂ) 0 :=
    ((a 0).hasDerivAt.hasFDerivAt_equiv d).restrictScalars ℝ
  have h := (b.differentiable (by simp) (γ 0)).hasFDerivAt.comp 0 j
  have s : ContDiffAt ℝ ∞ (V ∘ γ) 0 :=
    b.contDiffAt.comp 0 (((a.analyticAt 0).restrictScalars : AnalyticAt ℝ γ 0).contDiffAt)
  refine sides (s.hasStrictFDerivAt' h (by simp)) ?_ e
  intro z
  apply u
  ext y
  obtain ⟨w,rfl⟩ := D.surjective y
  exact DFunLike.congr_fun z w

def HasArc (Ω : Set ℂ) (y : ℂ) : Prop :=
  ∃ (q : ℂ → ℂ) (r : ℝ), 0 < r ∧ q 0 = y ∧ HolomorphicOn (ball 0 r) q ∧
    InjOn q (ball 0 r) ∧ ∀ z ∈ ball (0:ℂ) r, q z ∈ Ω ↔ 0 < z.im

lemma choose_side (a : Differentiable ℂ γ) (d : deriv γ 0 ≠ 0)
    (side : (∀ᶠ z in 𝓝 (0:ℂ), γ z ∈ Ω ↔ 0 < z.im) ∨
      (∀ᶠ z in 𝓝 (0:ℂ), γ z ∈ Ω ↔ z.im < 0)) : HasArc Ω (γ 0) := by
  have h := (a.analyticAt 0).hasStrictDerivAt.hasStrictFDerivAt_equiv d
  let E := h.toOpenPartialHomeomorph γ
  have n := E.open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source
  rcases side with v|v
  · obtain ⟨r,p,k⟩ := Metric.mem_nhds_iff.mp (inter_mem n v)
    exact ⟨γ,r,p,rfl,⟨isOpen_ball,fun z _ => a z⟩,E.injOn.mono (k.trans inter_subset_left),
      fun _ m => (k m).2⟩
  · obtain ⟨r,p,k⟩ := Metric.mem_nhds_iff.mp (inter_mem n v)
    have nb {z : ℂ} (hz : z ∈ ball (0:ℂ) r) : -z ∈ ball (0:ℂ) r := by
      simpa [mem_ball_zero_iff] using hz
    refine ⟨fun z => γ (-z),r,p,by simp,⟨isOpen_ball,fun z _ =>
      (a (-z)).comp z differentiableAt_id.neg⟩,?_,?_⟩
    · exact fun x mx y my eq => neg_injective (E.injOn (k (nb mx)).1 (k (nb my)).1 eq)
    · intro z m
      simpa using (show γ (-z) ∈ Ω ↔ (-z).im < 0 from (k (nb m)).2)

lemma polynomial_arc {P : Plane → Plane} (p : 0 < R)
    (pol : Approx.Pair P) (op : IsOpenEmbedding H)
    (eq : H =ᶠ[𝓝ˢ (circle R)] P)
    (reg : ∀ x ∈ circle R, (fderiv ℝ P x).IsInvertible) {x : Plane} (m : x ∈ circle R) :
    HasArc ((coord.symm ∘ H) '' disk R) (coord.symm (H x)) := by
  have inj := (eventuallyEq_principal.mp (eq.filter_mono principal_le_nhdsSet)).injOn_iff.mp
    op.injective.injOn
  obtain ⟨J,sj,l⟩ := inverse_near (compact_circle R) pol.smooth inj reg
  let V := radiusSq ∘ J ∘ coord
  let B := coord.symm ∘ H
  let T := coord.symm ∘ P
  have sv : ContDiff ℝ ∞ V :=
    (show ContDiff ℝ ∞ radiusSq by unfold radiusSq; fun_prop).comp (sj.comp coord.contDiff)
  have st : ContDiff ℝ ∞ T := coord.symm.contDiff.comp pol.smooth
  have ve : V ∘ T =ᶠ[𝓝 x] radiusSq := by
    filter_upwards [l.filter_mono (nhds_le_nhdsSet m)] with y hy
    simp [V,T,hy]
  have nonzero : fderiv ℝ V (T x) ≠ 0 := by
    intro h
    obtain ⟨D,d,w,_⟩ := radius_deriv x
    have z := ((sv.differentiable (by simp) (T x)).hasFDerivAt.comp x
      (st.differentiable (by simp) x).hasFDerivAt).unique (d.congr_of_eventuallyEq ve)
    rw [← z,h,ContinuousLinearMap.zero_comp,zero_apply,
      show radiusSq x = R from m] at w
    linarith
  obtain ⟨q,a,e⟩ := parametrization pol x
  have q0 : q 0 = T x := by simpa [T,orbit_zero] using e 0
  have n : fderiv ℝ V (q 0) ≠ 0 := q0.symm ▸ nonzero
  have u : ∀ᶠ t : ℝ in 𝓝 0, V (q t) = R := by
    have h : Tendsto (orbit x) (𝓝 0) (𝓝 x) := by
      simpa only [orbit_zero] using (orbit_deriv x).continuousAt.tendsto
    filter_upwards [h.eventually ve] with t ht
    rw [e]
    exact ht.trans (orbit_circle m t)
  have near : B =ᶠ[𝓝 x] T := (eq.filter_mono (nhds_le_nhdsSet m)).fun_comp coord.symm
  have z : q 0 = B x := q0.trans near.eq_of_nhds.symm
  have inside : ∀ᶠ y in 𝓝 (B x), y ∈ B '' disk R ↔ V y < R := by
    have j : IsOpenEmbedding B := coord.symm.toHomeomorph.isOpenEmbedding.comp op
    filter_upwards [j.isOpenMap.image_mem_nhds (near.and ve)] with y hy
    obtain ⟨w,⟨h,k⟩,rfl⟩ := hy
    rw [j.injective.mem_set_image]
    rw [h,show V (T w) = radiusSq w from k]
    rfl
  rw [← z] at inside
  change HasArc (B '' disk R) (B x)
  rw [← z]
  have d := param_deriv pol p m (reg x m) a e
  apply choose_side a d
  have t := (a 0).continuousAt.eventually inside
  rcases strict_chart a d sv n u with b|b
  · exact Or.inl ((t.and b).mono fun _ m => m.1.trans m.2)
  · exact Or.inr ((t.and b).mono fun _ m => m.1.trans m.2)

def boundaryMap (Ω : Set ℂ) (f : ℂ → ℂ) (z : ℂ) := limUnder (𝓝[Ω] z) f

lemma interior_value (h : BiholomorphicPair Ω unit f g) :
    EqOn (boundaryMap Ω f) f Ω := by
  intro z m
  let := nhdsWithin_neBot_of_mem m
  exact (h.1.2 _ m).continuousAt.continuousWithinAt.tendsto.limUnder_eq

lemma germ_value {U : Set ℂ} {q : ℂ → ℂ} (a : HolomorphicOn U q)
    (e : EqOn q f (U ∩ Ω)) :
    EqOn (boundaryMap Ω f) q (U ∩ closure Ω) := by
  intro z m
  have := mem_closure_iff_nhdsWithin_neBot.mp m.2
  have w : q =ᶠ[𝓝[Ω] z] f := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (a.1.mem_nhds m.1),
      self_mem_nhdsWithin] with y i j using e ⟨i,j⟩
  exact ((a.2 z m.1).continuousAt.continuousWithinAt.tendsto.congr' w).limUnder_eq

lemma arc_germ (h : BiholomorphicPair Ω unit f g) {y : ℂ}
    (m : y ∈ closure Ω) (arc : HasArc Ω y) :
    ‖boundaryMap Ω f y‖ = 1 ∧
    Tendsto g (𝓝[unit] (boundaryMap Ω f y)) (𝓝 y) ∧
    ∃ U q, y ∈ U ∧ HolomorphicOn U q ∧ deriv q y ≠ 0 ∧
      EqOn (boundaryMap Ω f) q (U ∩ closure Ω) := by
  obtain ⟨γ,r,p,rfl,a,j,k⟩ := arc
  obtain ⟨s,F,sr,b⟩ := reflect h p a j k
  have sub : ball (0:ℂ) s ⊆ ball 0 r := ball_subset_ball sr
  have z := mem_ball_self (x := (0:ℂ)) b.pos
  have dom : IsDomain (ball 0 s) := ⟨⟨_,z⟩,isOpen_ball,(convex_ball _ _).isPreconnected⟩
  obtain ⟨J,T,_⟩ := UnivalentHolomorphicInverse.injective_holomorphic_inverse _ _ dom
    (show HolomorphicOn (ball 0 s) γ from ⟨isOpen_ball,fun x mx => a.2 x (sub mx)⟩) (j.mono sub)
  let U := γ '' ball 0 s
  have n : γ 0 ∈ U := mem_image_of_mem _ z
  have q : HolomorphicOn U (F ∘ J) :=
    ⟨T.2.1.1,fun x mx => (b.hol.2 _ (T.2.2.2.1 mx)).comp x (T.2.1.2 x mx)⟩
  have eq : EqOn (F ∘ J) f (U ∩ Ω) := by
    rintro _ ⟨⟨x,hx,rfl⟩,hy⟩
    rw [Function.comp_apply,T.2.2.2.2.1 hx]
    exact b.agree (show x ∈ upper s from ⟨mem_ball_zero_iff.mp hx,(k x (sub hx)).mp hy⟩)
  have v := germ_value q eq
  have w := v (show γ 0 ∈ U ∩ closure Ω from ⟨n,m⟩)
  rw [Function.comp_apply,T.2.2.2.2.1 z] at w
  rw [w]
  refine ⟨b.value,b.lim,U,F ∘ J,n,q,?_,v⟩
  have der := (q.2 _ n).hasDerivAt.comp 0 (a.2 _ (sub z)).hasDerivAt
  have e : F =ᶠ[𝓝 0] (F ∘ J) ∘ γ := by
    filter_upwards [isOpen_ball.mem_nhds z] with x mx
    simp only [Function.comp_apply,T.2.2.2.2.1 mx]
  intro zero
  apply b.regular
  rw [(der.congr_of_eventuallyEq e).deriv,zero,zero_mul]

def BoundaryArcs (Ω : Set ℂ) : Prop := ∀ y ∈ closure Ω, y ∉ Ω → HasArc Ω y

lemma all_germs (h : BiholomorphicPair Ω unit f g) (arcs : BoundaryArcs Ω)
    {y : ℂ} (m : y ∈ closure Ω) :
    ‖boundaryMap Ω f y‖ ≤ 1 ∧
    Tendsto g (𝓝[unit] (boundaryMap Ω f y)) (𝓝 y) ∧
    ∃ U q, y ∈ U ∧ HolomorphicOn U q ∧ deriv q y ≠ 0 ∧
      EqOn (boundaryMap Ω f) q (U ∩ closure Ω) := by
  by_cases n : y ∈ Ω
  · rw [interior_value h n]
    have b := h.2.2.1 n
    have t : Tendsto g (𝓝[unit] (f y)) (𝓝 (g (f y))) :=
      (h.2.1.2 _ b).continuousAt.continuousWithinAt.tendsto
    rw [h.2.2.2.2.1 n] at t
    refine ⟨(mem_ball_zero_iff.mp b).le,t,Ω,f,n,h.1,?_,(interior_value h).mono inter_subset_left⟩
    have c := (h.2.1.2 _ b).hasDerivAt.comp y (h.1.2 y n).hasDerivAt
    have e : id =ᶠ[𝓝 y] g ∘ f := by
      filter_upwards [h.1.1.mem_nhds n] with x hx using (h.2.2.2.2.1 hx).symm
    intro a
    have z := (c.congr_of_eventuallyEq e).unique (hasDerivAt_id y)
    simp [a] at z
  · have b := arc_germ h m (arcs _ m n)
    exact ⟨b.1.le,b.2⟩

lemma boundary_inj (h : BiholomorphicPair Ω unit f g) (arcs : BoundaryArcs Ω) :
    InjOn (boundaryMap Ω f) (closure Ω) := by
  intro x hx y hy eq
  have a := all_germs h arcs hx
  have := unit_neBot a.1
  have b := (all_germs h arcs hy).2.1
  rw [← eq] at b
  exact tendsto_nhds_unique a.2.1 b

lemma smooth_boundary (h : BiholomorphicPair Ω unit f g) (arcs : BoundaryArcs Ω) :
    ∃ B : ℂ → ℂ, ContDiff ℝ ∞ B ∧ EqOn B (boundaryMap Ω f) (closure Ω) ∧
      ∀ y ∈ closure Ω, (fderiv ℝ B y).IsInvertible := by
  obtain ⟨B,s,e⟩ := Surgery.Radial.patch (s := closure Ω) isClosed_closure
    (fun y => boundaryMap Ω f y.val) (by
      intro y
      obtain ⟨U,q,m,a,_,v⟩ := (all_germs h arcs y.property).2.2
      refine ⟨U,a.1,m,q,fun z n =>
        ((analytic_of_holo a z n).restrictScalars : AnalyticAt ℝ q z).contDiffAt.contDiffWithinAt,?_⟩
      filter_upwards [continuous_subtype_val.continuousAt (x := y) (a.1.mem_nhds m)]
        with z hz using (v ⟨hz,z.property⟩).symm)
  refine ⟨B,s,fun y m => e ⟨y,m⟩,?_⟩
  intro y m
  obtain ⟨U,q,n,a,d,v⟩ := (all_germs h arcs m).2.2
  have w : fderiv ℝ B =ᶠ[𝓝[Ω] y] fderiv ℝ q := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (a.1.mem_nhds n),self_mem_nhdsWithin] with z i j
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [a.1.mem_nhds i,h.1.1.mem_nhds j] with b u l
    exact (e ⟨b,subset_closure l⟩).trans (v ⟨u,subset_closure l⟩)
  have := mem_closure_iff_nhdsWithin_neBot.mp m
  have t : ContDiffAt ℝ ∞ q y :=
    ((analytic_of_holo a y n).restrictScalars : AnalyticAt ℝ q y).contDiffAt
  have eq := tendsto_nhds_unique ((s.continuous_fderiv (by simp)).continuousAt
    (x := y)).continuousWithinAt.tendsto
    ((t.continuousAt_fderiv (by simp)).continuousWithinAt.tendsto.congr' w.symm)
  rw [eq]
  let D := (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv q y) d)).restrictScalars ℝ
  have j : HasFDerivAt q (D : ℂ →L[ℝ] ℂ) y :=
    ((a.2 y n).hasDerivAt.hasFDerivAt_equiv d).restrictScalars ℝ
  exact ⟨D,j.fderiv.symm⟩

def closedDisk (R : ℝ) : Set Plane := {x | radiusSq x ≤ R}

lemma disk_closure (p : 0 < R) : closure (disk R) = closedDisk R := by
  have eq : disk R = coord '' ball 0 (Real.sqrt R) := by
    ext x
    obtain ⟨z,rfl⟩ := coord.surjective x
    rw [coord.injective.mem_set_image,mem_ball_zero_iff,← sq_lt_sq₀ (norm_nonneg _)
      (Real.sqrt_nonneg _),Real.sq_sqrt p.le,Complex.sq_norm,Complex.normSq_apply]
    change z.re ^ 2 + z.im ^ 2 < R ↔ _
    simp only [pow_two]
  rw [eq]
  change closure (coord.toHomeomorph '' ball 0 (Real.sqrt R)) = _
  rw [← coord.toHomeomorph.image_closure,closure_ball _ (Real.sqrt_pos.mpr p).ne']
  ext x
  obtain ⟨z,rfl⟩ := coord.surjective x
  change coord z ∈ coord '' closedBall 0 (Real.sqrt R) ↔ _
  rw [coord.injective.mem_set_image,mem_closedBall_zero_iff,← sq_le_sq₀ (norm_nonneg _)
    (Real.sqrt_nonneg _),Real.sq_sqrt p.le,Complex.sq_norm,Complex.normSq_apply]
  change _ ↔ z.re ^ 2 + z.im ^ 2 ≤ R
  simp only [pow_two]

lemma regular_disk {P : Plane → Plane} (p : 0 < R)
    (pol : Approx.Pair P) (op : IsOpenEmbedding H)
    (eq : H =ᶠ[𝓝ˢ (circle R)] P)
    (reg : ∀ x ∈ circle R, (fderiv ℝ P x).IsInvertible) :
    ∃ D : Plane → Plane, ContDiff ℝ ∞ D ∧ InjOn D (H '' closedDisk R) ∧
      (∀ y ∈ H '' closedDisk R, (fderiv ℝ D y).IsInvertible) ∧
      closedDisk 1 ⊆ D '' (H '' closedDisk R) ∧ MapsTo (D ∘ H) (circle R) (circle 1) := by
  let B := coord.symm ∘ H
  let W := B '' disk R
  have b : IsOpenEmbedding B := coord.symm.toHomeomorph.isOpenEmbedding.comp op
  have c : IsCompact (B '' closedDisk R) := (compact_round R).image b.continuous
  have e : closure W = B '' closedDisk R := by
    refine Subset.antisymm (closure_minimal (image_mono fun _ m =>
      (show _ < R from m).le) c.isClosed) ?_
    rw [← disk_closure p]
    exact image_closure_subset_closure_image b.continuous
  have arcs : BoundaryArcs W := by
    intro y m n
    rw [e] at m
    obtain ⟨x,k,rfl⟩ := m
    exact polynomial_arc p pol op eq reg
      (show x ∈ circle R from le_antisymm k (le_of_not_gt fun t => n ⟨x,t,rfl⟩))
  obtain ⟨u,v,h,_⟩ := uniformize p b
  obtain ⟨A,s,j,d⟩ := smooth_boundary h arcs
  have sub : MapsTo coord.symm (H '' closedDisk R) (closure W) := by
    rintro _ ⟨x,m,rfl⟩
    rw [e]
    exact ⟨x,m,rfl⟩
  refine ⟨coord ∘ A ∘ coord.symm,coord.contDiff.comp (s.comp coord.symm.contDiff),
    coord.injective.injOn.comp (((boundary_inj h arcs).congr j.symm).comp
      coord.symm.injective.injOn sub) (mapsTo_univ _ _),?_,?_,?_⟩
  · intro y m
    obtain ⟨L,l⟩ := d _ (sub m)
    have a := (s.differentiable (by simp) (coord.symm y)).hasFDerivAt
    rw [← l] at a
    exact ⟨(coord.symm.trans L).trans coord,
      (coord.hasFDerivAt.comp y (a.comp y coord.symm.hasFDerivAt)).fderiv.symm⟩
  · have z : closedBall (0:ℂ) 1 ⊆ A '' closure W := by
      rw [← closure_ball _ one_ne_zero]
      rw [← e] at c
      apply closure_minimal _ (c.image s.continuous).isClosed
      intro x m
      have t := h.2.2.2.1 m
      exact ⟨v x,subset_closure t,(j (subset_closure t)).trans
        ((interior_value h t).trans (h.2.2.2.2.2 m))⟩
    intro y m
    obtain ⟨x,rfl⟩ := coord.surjective y
    have k : x ∈ closedBall (0:ℂ) 1 := by
      rw [mem_closedBall_zero_iff,← sq_le_sq₀ (norm_nonneg _) zero_le_one,one_pow,
        Complex.sq_norm,Complex.normSq_apply]
      change x.re ^ 2 + x.im ^ 2 ≤ 1 at m
      simpa only [pow_two] using m
    obtain ⟨a,t,rfl⟩ := z k
    rw [e] at t
    obtain ⟨y,l,rfl⟩ := t
    exact ⟨_,mem_image_of_mem H l,rfl⟩
  · intro x m
    have t : B x ∈ closure W := sub (mem_image_of_mem H (show x ∈ closedDisk R from
      (show radiusSq x = R from m).le))
    have n : B x ∉ W := by
      rw [show W = B '' disk R from rfl,b.injective.mem_set_image]
      exact (show radiusSq x = R from m).not_lt
    have w : ‖A (B x)‖ = 1 := (congrArg norm (j t)).trans (arc_germ h t (arcs _ t n)).1
    have q := congrArg (fun r : ℝ => r ^ 2) w
    change ‖A (B x)‖ ^ 2 = 1 ^ 2 at q
    rw [Complex.sq_norm,Complex.normSq_apply,one_pow] at q
    change (A (B x)).re ^ 2 + (A (B x)).im ^ 2 = 1
    simpa only [pow_two] using q

lemma extend_point (s : ContDiff ℝ ∞ A) (d : (fderiv ℝ A 0).IsInvertible) :
    Extends (𝓝 0) A := by
  obtain ⟨L,l⟩ := d
  let F := fun (t : ℝ) (x : Plane) => (1-t) • L x + t • A x
  have a : ContDiff ℝ ∞ (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
  have der (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) (x : Plane) (m : x ∈ ({0} : Set Plane)) :
      (fderiv ℝ (F t) x).IsInvertible := by
    obtain rfl : x = 0 := m
    have h : HasFDerivAt (F t) _ 0 := (L.hasFDerivAt.const_smul (1-t)).add
      (((s.differentiable (by simp) 0).hasFDerivAt).const_smul t)
    rw [h.fderiv,← l,← add_smul,sub_add_cancel,one_smul]
    exact ⟨L,rfl⟩
  have h := transfer isCompact_singleton (l₀ := 𝓝 (0:Plane)) (by simp) a
    (fun _ _ => injOn_singleton _ _) der
  rw [show F 0 = L by funext; simp [F],show F 1 = A by funext; simp [F]] at h
  exact h.mp ⟨L,L.symm,linear_equiv L,EventuallyEq.rfl⟩

def dilate {r : ℝ} (p : 0 < r) : Plane ≃L[ℝ] Plane :=
  (LinearEquiv.smulOfUnit (M := Plane) (Units.mk0 r p.ne')).toContinuousLinearEquiv

lemma extend_unit (s : ContDiff ℝ ∞ A) (j : InjOn A (closedDisk 1))
    (d : ∀ y ∈ closedDisk 1, (fderiv ℝ A y).IsInvertible) :
    Extends (𝓟 (closedDisk 1)) A := by
  obtain ⟨G,J,b,q⟩ := extend_point s (d 0 (by simp [closedDisk,radiusSq]))
  have c : IsCompact (closedDisk 1) := compact_round _
  have near : {z : ℝ × Plane | G (z.1 • z.2) = A (z.1 • z.2)} ∈ 𝓝 (0:ℝ) ×ˢ 𝓝ˢ (closedDisk 1) := by
    apply c.mem_prod_nhdsSet_of_forall
    intro x _
    rw [← nhds_prod_eq]
    have a : Continuous (fun z : ℝ × Plane => z.1 • z.2) := by fun_prop
    exact (a.tendsto (0,x)).eventually (by simpa [Filter.EventuallyEq] using q)
  obtain ⟨W,m,U,u,h⟩ := Filter.mem_prod_iff.mp near
  have ex : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ W ∧ r < 1 ∧ 0 < r :=
    inter_mem (mem_nhdsWithin_of_mem_nhds m)
      (inter_mem (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)) self_mem_nhdsWithin)
  obtain ⟨r,mr,lr,zr⟩ := ex.exists
  have p : 0 < r := zr
  have v : r < 1 := lr
  let k := fun t : ℝ => (1-t)*r+t
  have pos (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < k t := by
    unfold k; nlinarith [ht.1,ht.2]
  have maps (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : MapsTo (dilate (pos t ht)) (closedDisk 1) (closedDisk 1) := by
    intro x hx
    have le : k t ≤ 1 := by unfold k; nlinarith [ht.2]
    change radiusSq (k t • x) ≤ 1
    rw [show radiusSq (k t • x) = k t ^ 2 * radiusSq x by simp [radiusSq]; ring]
    exact (mul_le_mul_of_nonneg_right (show k t ^ 2 ≤ 1 by nlinarith [pos t ht])
      (show 0 ≤ radiusSq x by unfold radiusSq; positivity)).trans (by rw [one_mul]; exact hx)
  let F := fun (t : ℝ) (x : Plane) => A (k t • x)
  have a : ContDiff ℝ ∞ (Function.uncurry F) := by unfold Function.uncurry F k; fun_prop
  have w := transfer c principal_le_nhdsSet a
    (fun t ht => j.comp (dilate (pos t ht)).injective.injOn (maps t ht)) (by
      intro t ht x hx
      let L := dilate (pos t ht)
      obtain ⟨D,e⟩ := d _ (maps t ht hx)
      have f := (s.differentiable (by simp) (L x)).hasFDerivAt
      change (D : Plane →L[ℝ] Plane) = fderiv ℝ A (L x) at e
      rw [← e] at f
      exact ⟨L.trans D,(f.comp x L.hasFDerivAt).fderiv.symm⟩)
  rw [show F 1 = A by funext; simp [F,k]] at w
  refine w.mp ⟨_,_,b.comp (linear_equiv (dilate p)),eventuallyEq_principal.mpr ?_⟩
  intro x hx
  have y : G (r • x) = A (r • x) :=
    h (show (r,x) ∈ W ×ˢ U from ⟨mr,mem_of_mem_nhds (nhds_le_nhdsSet hx u)⟩)
  change G (r • x) = _
  simpa [F,k] using y

lemma inverse_extension (c : IsCompact C) (s : ContDiff ℝ ∞ A) (j : InjOn A C)
    (d : ∀ x ∈ C, (fderiv ℝ A x).IsInvertible) (sub : closedDisk 1 ⊆ A '' C) :
    ∃ G J, Equivalence G J ∧ ∀ x ∈ C, A x ∈ closedDisk 1 → G (A x) = x := by
  obtain ⟨B,t,e⟩ := inverse_near c s j d
  have l : LeftInvOn B A C := fun _ m => (e.filter_mono (nhds_le_nhdsSet m)).self_of_nhds
  have inv : ∀ y ∈ A '' C, (fderiv ℝ B y).IsInvertible := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨D,z⟩ := d x hx
    have a := (s.differentiable (by simp) x).hasFDerivAt
    rw [← z] at a
    have h := ((t.differentiable (by simp) (A x)).hasFDerivAt.comp x a)
    have w : B ∘ A =ᶠ[𝓝 x] id := e.filter_mono (nhds_le_nhdsSet hx)
    have q := h.unique ((hasFDerivAt_id (𝕜 := ℝ) _).congr_of_eventuallyEq w)
    refine ⟨D.symm,?_⟩
    apply ContinuousLinearMap.ext
    intro y
    simpa using (DFunLike.congr_fun q (D.symm y)).symm
  have i : InjOn B (A '' C) := by
    rintro _ ⟨x,m,rfl⟩ _ ⟨y,n,rfl⟩ e
    rw [l m,l n] at e
    rw [e]
  obtain ⟨G,J,r,b⟩ := extend_unit t (i.mono sub) (fun y hy => inv y (sub hy))
  exact ⟨G,J,r,fun x m n => (eventuallyEq_principal.mp b n).trans (l m)⟩


def CircleExtension : Prop :=
  ∀ R : ℝ, 0 < R → ∀ A : Plane → Plane, ContDiff ℝ ∞ A →
    InjOn A (circle R) → MapsTo A (circle R) (circle 1) →
    (∀ x ∈ circle R, (fderiv ℝ A x).IsInvertible) → Extends (𝓟 (circle R)) A

theorem reduce_circle (solve : CircleExtension) : plane_disk_smoothingSpec := by
  apply reduce_to_round
  intro r hr H emb h
  let R := r + 1
  have lt : r < R := by unfold R; linarith
  have p := hr.trans lt
  have o : IsOpen {x | r < radiusSq x} := isOpen_lt continuous_const radius_cont
  have sub : circle R ⊆ {x | r < radiusSq x} :=
    fun x m => lt.trans_eq (show radiusSq x = R from m).symm
  obtain ⟨L,M,P,w,a,q⟩ := polynomial_collar o sub emb h
  let B := L ∘ H
  have op : IsOpenEmbedding B := w.openEmbedding.comp emb
  have reg (x) (m : x ∈ circle R) : (fderiv ℝ P x).IsInvertible := by
    obtain ⟨D,d⟩ := (w.1.comp h (mapsTo_univ _ _)).2 x (sub m)
    rw [← (q.filter_mono (nhds_le_nhdsSet m)).fderiv_eq,d.fderiv]
    exact ⟨D,rfl⟩
  obtain ⟨D,s,j,d,t,k⟩ := regular_disk p a op q reg
  obtain ⟨G,J,u,l⟩ := inverse_extension ((compact_round R).image op.continuous) s j d t
  have e : EqOn B P (circle R) := eventuallyEq_principal.mp (q.filter_mono principal_le_nhdsSet)
  have n : MapsTo B (circle R) (B '' closedDisk R) := fun x m =>
    mem_image_of_mem _ (show x ∈ closedDisk R from (show radiusSq x = R from m).le)
  have i : EqOn (D ∘ B) (D ∘ P) (circle R) := fun _ m => congrArg D (e m)
  have v : Extends (𝓟 (circle R)) (D ∘ P) := by
    refine solve R p _ (s.comp a.smooth) (i.injOn_iff.mp (j.comp op.injective.injOn n))
      (fun x m => (i m) ▸ k m) ?_
    intro x m
    obtain ⟨T,z⟩ := reg x m
    have b : P x ∈ B '' closedDisk R := e m ▸ n m
    obtain ⟨S,y⟩ := d _ b
    have f := (s.differentiable (by simp) (P x)).hasFDerivAt
    have g := (a.smooth.differentiable (by simp) x).hasFDerivAt
    rw [← y] at f
    rw [← z] at g
    exact ⟨T.trans S,(f.comp x g).fderiv.symm⟩
  have val : Extends (𝓟 (circle R)) B := by
    apply v.post u
    apply eventually_principal.mpr
    intro x m
    rw [← i m]
    exact l _ (n m) (show radiusSq (D (B x)) = 1 from k m).le
  have endval : Extends (𝓟 (circle R)) H :=
    val.post (M := L) (L := M) ⟨w.2.1,w.1,w.2.2.2,w.2.2.1⟩
      (Eventually.of_forall fun _ => w.2.2.1 _)
  obtain ⟨t,B,i,j,k,l⟩ := germ_band lt (values_to_germ p emb o sub h endval)
  exact ⟨t,R,B,i,j,k,l⟩

abbrev pole : Plane := (1,0)
lemma pole_mem : pole ∈ circle 1 := by norm_num [circle,pole,radiusSq]
lemma neg_mem {x : Plane} (m : x ∈ circle R) : -x ∈ circle R := by
  simpa [circle,radiusSq] using m

lemma connected_circle (p : 0 < R) : IsPreconnected (circle R) := by
  have eq : circle R = coord '' sphere 0 (Real.sqrt R) := by
    ext x
    obtain ⟨z,rfl⟩ := coord.surjective x
    rw [coord.injective.mem_set_image,mem_sphere,dist_zero_right,← sq_eq_sq₀ (norm_nonneg _)
      (Real.sqrt_nonneg _),Real.sq_sqrt p.le,Complex.sq_norm,Complex.normSq_apply]
    change z.re ^ 2 + z.im ^ 2 = R ↔ _
    simp only [pow_two]
  rw [eq]
  exact (isPathConnected_sphere (by rw [Complex.rank_real_complex]; norm_num)
    (0:ℂ) (Real.sqrt_nonneg R)).isConnected.isPreconnected.image _ coord.continuous.continuousOn

lemma opposite (p : 0 < R) (s : ContDiff ℝ ∞ A) (j : InjOn A (circle R))
    (k : MapsTo A (circle R) (circle 1)) :
    ∃ x ∈ circle R, A (-x) = -A x := by
  let f := fun x => dot (rot (A x)) (A (-x))
  have cf : Continuous f := by
    have := s.continuous
    unfold f rot dot
    simp only [LinearMap.coe_mk,AddHom.coe_mk]
    fun_prop
  have odd (x) : f (-x) = -f x := by simp [f,dot,rot]; ring
  let z : Plane := (Real.sqrt R,0)
  have m : z ∈ circle R := by simp [circle,z,radiusSq,Real.sq_sqrt p.le]
  obtain ⟨x,hx,e⟩ : (0:ℝ) ∈ f '' circle R := by
    rcases le_total (f z) 0 with h|h
    · exact (connected_circle p).intermediate_value m (neg_mem m) cf.continuousOn
        ⟨h,by rw [odd]; linarith⟩
    · exact (connected_circle p).intermediate_value (neg_mem m) m cf.continuousOn
        ⟨by rw [odd]; linarith,h⟩
  refine ⟨x,hx,?_⟩
  have b := decompose (A x) (A (-x))
  change dot (rot (A x)) (A (-x)) = 0 at e
  rw [show radiusSq (A x) = 1 from k hx,one_smul,e,zero_smul,add_zero] at b
  let t := dot (A x) (A (-x))
  change A (-x) = t • A x at b
  have q : radiusSq (A (-x)) = 1 := k (neg_mem hx)
  rw [b,show radiusSq (t • A x) = t^2 * radiusSq (A x) by simp [radiusSq]; ring,
    show radiusSq (A x) = 1 from k hx,mul_one] at q
  rcases (sq_eq_one_iff.mp q) with h|h
  · rw [h,one_smul] at b
    have a := j (neg_mem hx) hx b
    have c := congrArg Prod.fst a
    have d := congrArg Prod.snd a
    simp at c d
    have v : radiusSq x = R := hx
    simp [radiusSq,show x.1 = 0 by linarith,show x.2 = 0 by linarith] at v
    exact (p.ne v).elim
  · rw [b,h,neg_one_smul]

def spin (A : Plane → Plane) (x : Plane) :=
  dot (rot (A x)) (fderiv ℝ A x (rot x))

lemma spin_eq (s : ContDiff ℝ ∞ A) (k : MapsTo A (circle 1) (circle 1))
    {x : Plane} (m : x ∈ circle 1) :
    fderiv ℝ A x (rot x) = spin A x • rot (A x) := by
  let D := fderiv ℝ A x
  have u : HasFDerivAt A D (orbit x 0) := by
    simpa [orbit] using (s.differentiable (by simp) x).hasFDerivAt
  have a := u.comp_hasDerivAt 0 (orbit_deriv x)
  have f := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 a
  have g := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 a
  have q : HasDerivAt (fun t => radiusSq (A (orbit x t))) (2 * dot (A x) (D (rot x))) 0 := by
    convert (f.pow 2).add (g.pow 2) using 1
    · rfl
    · simp [dot,orbit]; ring
  rw [show (fun t => radiusSq (A (orbit x t))) = fun _ => 1 from
    funext fun t => k (orbit_circle m t)] at q
  have z : dot (A x) (D (rot x)) = 0 := by linarith [q.unique (hasDerivAt_const _ _)]
  have b := decompose (A x) (D (rot x))
  rw [show radiusSq (A x) = 1 from k m,one_smul,z,zero_smul,zero_add] at b
  exact b


structure Normal (A : Plane → Plane) : Prop where
  s : ContDiff ℝ ∞ A
  j : InjOn A (circle 1)
  k : MapsTo A (circle 1) (circle 1)
  a : A pole = pole
  b : A (-pole) = -pole
  pos : ∀ x ∈ circle 1, 0 < spin A x

lemma axis {x : Plane} (m : x ∈ circle 1) (z : x.2 = 0) : x = pole ∨ x = -pole := by
  change x.1^2 + x.2^2 = 1 at m
  rw [z] at m
  rcases sq_eq_one_iff.mp (show x.1^2 = 1 by linarith) with h|h
  · exact Or.inl (Prod.ext h z)
  · exact Or.inr (Prod.ext h (by simpa [pole]))

lemma Normal.axis_fixed (h : Normal A) {x : Plane} (m : x ∈ circle 1) (z : x.2 = 0) :
    A x = x := by
  rcases axis m z with rfl|rfl
  · exact h.a
  · exact h.b

lemma pos_near {g : ℝ → ℝ} {d : ℝ} (a : HasDerivAt g d 0) (p : 0 < d) (z : g 0 = 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < g t := by
  filter_upwards [a.tendsto_slope_zero_right.eventually (lt_mem_nhds p),self_mem_nhdsWithin]
    with t ht m
  change 0 < t⁻¹ • (g (0+t) - g 0) at ht
  rw [zero_add,z,sub_zero,smul_eq_mul] at ht
  exact pos_of_mul_pos_right ht (inv_nonneg.mpr (show 0 < t from m).le)

lemma Normal.sample (h : Normal A) {σ : ℝ} (u : σ^2 = 1) :
    ∃ x ∈ circle 1, 0 < σ*x.2 ∧ 0 < σ*(A x).2 := by
  let γ := fun t : ℝ => orbit pole (σ*t)
  have z : γ 0 = pole := by simp [γ,orbit]
  have d : HasDerivAt γ (σ • rot pole) 0 := by
    have a : HasDerivAt (orbit pole) (rot pole) (σ*0) := by simpa using orbit_deriv pole
    simpa [γ,Function.comp_def] using a.scomp 0 ((hasDerivAt_id' (0:ℝ)).const_mul σ)
  have b : HasFDerivAt A (fderiv ℝ A pole) (γ 0) := by
    rw [z]; exact (h.s.differentiable (by simp) _).hasFDerivAt
  let c := ContinuousLinearMap.snd ℝ ℝ ℝ
  have v := (c.hasFDerivAt.comp_hasDerivAt 0 d).const_mul σ
  have w := (c.hasFDerivAt.comp_hasDerivAt 0 (b.comp_hasDerivAt 0 d)).const_mul σ
  have l : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < σ*(γ t).2 :=
    pos_near v (by simp [c,rot]; nlinarith) (by simp [z,pole])
  have r : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < σ*(A (γ t)).2 := by
    apply pos_near w
    · rw [map_smul,spin_eq h.s h.k pole_mem,h.a]
      simp [c,rot,← mul_assoc,← pow_two,u]
      exact h.pos pole pole_mem
    · simp [c,z,h.a,pole]
  obtain ⟨t,i,j⟩ := (l.and r).exists
  exact ⟨γ t,orbit_circle pole_mem _,i,j⟩

def arch (σ t : ℝ) : Plane := (t,σ*Real.sqrt (1-t^2))

lemma arch_mem {σ t : ℝ} (u : σ^2 = 1) (m : t ∈ Icc (-1:ℝ) 1) :
    arch σ t ∈ circle 1 := by
  change t^2 + (σ*Real.sqrt (1-t^2))^2 = 1
  rw [mul_pow,u,Real.sq_sqrt (by nlinarith [m.1,m.2])]
  ring

lemma bounds {x : Plane} (m : x ∈ circle 1) : x.1 ∈ Icc (-1:ℝ) 1 := by
  change x.1^2+x.2^2 = 1 at m
  constructor <;> nlinarith [sq_nonneg x.2]

lemma arch_eq {x : Plane} {σ : ℝ} (u : σ^2 = 1) (m : x ∈ circle 1) (n : 0 ≤ σ*x.2) :
    arch σ x.1 = x := by
  change x.1^2 + x.2^2 = 1 at m
  have v : 1-x.1^2 = (σ*x.2)^2 := by rw [mul_pow,u]; linarith
  refine Prod.ext ?_ ?_
  · rfl
  change σ*Real.sqrt (1-x.1^2) = _
  rw [v,Real.sqrt_sq n,← mul_assoc,← pow_two,u,one_mul]

lemma Normal.side (h : Normal A) {σ : ℝ} (u : σ^2 = 1) {x : Plane}
    (m : x ∈ circle 1) (n : 0 < σ*x.2) : 0 < σ*(A x).2 := by
  let g := fun t => σ*(A (arch σ t)).2
  have cg : Continuous g := by
    have a := h.s.continuous
    unfold g arch
    fun_prop
  have nz (t) (i : t ∈ Ioo (-1:ℝ) 1) : g t ≠ 0 := by
    intro e
    have w := arch_mem u (Ioo_subset_Icc_self i)
    have l : (A (arch σ t)).2 = 0 := (mul_eq_zero.mp e).resolve_left (by intro a; simp [a] at u)
    have b := h.k w
    have f := h.j b w (h.axis_fixed b l)
    rw [f] at l
    rcases axis w l with z|z <;> have q := congrArg Prod.fst z <;>
      simp [arch,pole] at q <;> linarith [i.1,i.2]
  have interior {y : Plane} (a : y ∈ circle 1) (b : 0 < σ*y.2) : y.1 ∈ Ioo (-1:ℝ) 1 := by
    have l : y.2 ≠ 0 := right_ne_zero_of_mul b.ne'
    change y.1^2+y.2^2 = 1 at a
    constructor <;> nlinarith [sq_pos_of_ne_zero l]
  obtain ⟨y,a,b,c⟩ := h.sample u
  by_contra! bad
  obtain ⟨t,i,e⟩ := isPreconnected_Ioo.intermediate_value (interior m n) (interior a b)
    cg.continuousOn (show (0:ℝ) ∈ Icc (g x.1) (g y.1) by
      unfold g; rw [arch_eq u m n.le,arch_eq u a b.le]; exact ⟨bad,c.le⟩)
  exact nz t i e

lemma Normal.arch_mono (h : Normal A) {σ : ℝ} (u : σ^2 = 1) :
    StrictMonoOn (fun t => (A (arch σ t)).1) (Icc (-1:ℝ) 1) := by
  have side (t) (m : t ∈ Icc (-1:ℝ) 1) : 0 ≤ σ*(A (arch σ t)).2 := by
    have n : 0 ≤ σ*(arch σ t).2 := by
      simp only [arch,← mul_assoc,← pow_two,u,one_mul]
      exact Real.sqrt_nonneg _
    rcases n.eq_or_lt with q|q
    · rw [h.axis_fixed (arch_mem u m) ((mul_eq_zero.mp q.symm).resolve_left
        (by intro e; simp [e] at u))]
      exact n
    exact (h.side u (arch_mem u m) q).le
  have a := h.s.continuous
  apply ContinuousOn.strictMonoOn_of_injOn_Icc (by norm_num)
  · rw [show arch σ (-1) = -pole by simp [arch,pole],show arch σ 1 = pole by simp [arch,pole],
      h.a,h.b]
    norm_num [pole]
  · unfold arch; fun_prop
  intro x mx y my e
  have v := arch_eq u (h.k (arch_mem u mx)) (side x mx)
  change (A (arch σ x)).1 = (A (arch σ y)).1 at e
  rw [e,arch_eq u (h.k (arch_mem u my)) (side y my)] at v
  exact congrArg Prod.fst (h.j (arch_mem u mx) (arch_mem u my) v.symm)

lemma mix_pos {x y t : ℝ} (p : 0 < x) (q : 0 < y) (m : t ∈ Icc (0:ℝ) 1) :
    0 < (1-t)*x + t*y := by
  rcases m.1.eq_or_lt with z|z
  · simpa [← z] using p
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr m.2) p.le) (mul_pos z q)

def mix (A : Plane → Plane) (t : ℝ) (x : Plane) := (1-t) • x + t • A x

lemma Normal.mix_inj (h : Normal A) (t : ℝ) (m : t ∈ Icc (0:ℝ) 1) :
    InjOn (mix A t) (circle 1) := by
  intro x mx y my e
  obtain ⟨σ,u,n⟩ : ∃ σ : ℝ, σ^2 = 1 ∧ 0 ≤ σ*(mix A t x).2 := by
    rcases le_total 0 (mix A t x).2 with z|z
    · exact ⟨1,by norm_num,by simpa⟩
    exact ⟨-1,by norm_num,by simpa⟩
  have aux (z : Plane) (a : z ∈ circle 1) (b : 0 ≤ σ*(mix A t z).2) : 0 ≤ σ*z.2 := by
    by_contra! l
    have p : 0 < -σ*z.2 := by linarith
    have q := mix_pos p (h.side (σ := -σ) (by simpa using u) a p) m
    simp only [mix,Prod.snd_add,Prod.smul_snd,smul_eq_mul] at b
    linarith
  have ex := arch_eq u mx (aux x mx n)
  rw [e] at n
  have ey := arch_eq u my (aux y my n)
  have w : StrictMonoOn (fun r => (1-t)*r + t*(A (arch σ r)).1) (Icc (-1:ℝ) 1) := by
    intro a ma b mb l
    linarith [mix_pos (sub_pos.mpr l) (sub_pos.mpr (h.arch_mono u ma mb l)) m]
  have eq : x.1 = y.1 := by
    apply w.injOn (bounds mx) (bounds my)
    dsimp only
    rw [ex,ey]
    exact congrArg Prod.fst e
  exact ex.symm.trans ((congrArg (arch σ) eq).trans ey)

lemma Normal.extend (h : Normal A) : Extends (𝓟 (circle 1)) A := by
  have s : ContDiff ℝ ∞ (Function.uncurry (mix A)) := by
    have := h.s
    unfold Function.uncurry mix
    fun_prop
  have w := curve_transfer zero_lt_one s h.mix_inj (by
    intro t ht x m
    have d : HasFDerivAt (mix A t) _ x :=
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (1-t)).add
        (((h.s.differentiable (by simp) x).hasFDerivAt).const_smul t)
    rw [d.fderiv,add_apply,smul_apply,
      smul_apply,ContinuousLinearMap.id_apply,spin_eq h.s h.k m]
    intro z
    by_cases b : x.2 = 0
    · rw [h.axis_fixed m b,smul_smul,← add_smul] at z
      have a := mix_pos zero_lt_one (h.pos x m) ht
      rw [mul_one] at a
      exact (smul_ne_zero a.ne' (rot_ne zero_lt_one m)) z
    obtain ⟨σ,u,l⟩ : ∃ σ : ℝ, σ^2 = 1 ∧ 0 < σ*x.2 := by
      rcases lt_or_gt_of_ne b with q|q
      · exact ⟨-1,by norm_num,by simpa⟩
      exact ⟨1,by norm_num,by simpa⟩
    have v := congrArg Prod.fst z
    simp [rot] at v
    have g := mix_pos l (mul_pos (h.pos x m) (h.side u m l)) ht
    linarith [congrArg (fun y : ℝ => σ*y) v])
  rw [show mix A 0 = id by funext; simp [mix],show mix A 1 = A by funext; simp [mix]] at w
  exact w.mp ⟨id,id,id_equiv,EventuallyEq.rfl⟩

lemma frame {x : Plane} (p : 0 < R) (m : x ∈ circle R) {σ : ℝ} (u : σ^2 = 1) :
    ∃ L : Plane ≃L[ℝ] Plane, L pole = x ∧ L (rot pole) = σ • rot x ∧
      MapsTo L (circle 1) (circle R) ∧ MapsTo L.symm (circle R) (circle 1) := by
  let D : Plane →ₗ[ℝ] Plane :=
    { toFun := fun y => y.1 • x + y.2 • (σ • rot x)
      map_add' := by intros; simp [add_smul]; abel
      map_smul' := by intros; simp [smul_add,smul_smul,mul_assoc] }
  have norm (y : Plane) : radiusSq (D y) = R * radiusSq y := by
    rw [← show radiusSq x = R from m]
    simp [radiusSq,D,rot]
    linear_combination y.2^2 * (x.1^2+x.2^2) * u
  have j : Function.Injective D := by
    intro a b h
    by_contra n
    have v := norm (a-b)
    rw [map_sub,h,sub_self,show radiusSq 0 = 0 by simp [radiusSq]] at v
    exact (mul_pos p (radius_pos (sub_ne_zero.mpr n))).ne v
  obtain ⟨L,z⟩ := invertible_of_injective (D := D.toContinuousLinearMap) j
  have e (y) : L y = D y := DFunLike.congr_fun z y
  refine ⟨L,by simp [e,D,pole],by simp [e,D,rot],?_,?_⟩
  · intro y hy
    change radiusSq (L y) = R
    rw [e,norm,show radiusSq y = 1 from hy,mul_one]
  intro y hy
  have b := norm (L.symm y)
  rw [← e,L.apply_symm_apply,show radiusSq y = R from hy] at b
  exact mul_left_cancel₀ p.ne' (show R * radiusSq (L.symm y) = R*1 by rw [← b,mul_one])

lemma normal_of_spin (s : ContDiff ℝ ∞ A) (j : InjOn A (circle 1))
    (k : MapsTo A (circle 1) (circle 1))
    (d : ∀ x ∈ circle 1, (fderiv ℝ A x).IsInvertible)
    (a : A pole = pole) (b : A (-pole) = -pole) (l : 0 ≤ spin A pole) :
    Normal A := by
  refine ⟨s,j,k,a,b,?_⟩
  have c : Continuous (spin A) := by
    have v := s.continuous
    have w := s.continuous_fderiv (by simp)
    change Continuous (fun x => spin A x)
    simp only [spin,dot,rot,LinearMap.coe_mk,AddHom.coe_mk]
    fun_prop
  intro x m
  by_contra! bad
  obtain ⟨y,n,z⟩ := (connected_circle zero_lt_one).intermediate_value m pole_mem
    c.continuousOn (show (0:ℝ) ∈ Icc (spin A x) (spin A pole) from ⟨bad,l⟩)
  have e := spin_eq s k n
  obtain ⟨D,h⟩ := d y n
  rw [z,zero_smul,← h] at e
  exact rot_ne zero_lt_one n (D.injective (e.trans (map_zero D).symm))

theorem circle_extension : CircleExtension := by
  intro R p A s j k d
  obtain ⟨x,m,o⟩ := opposite p s j k
  obtain ⟨Q,a,_,_,b⟩ := frame zero_lt_one (k m) (σ := 1) (by norm_num)
  let v := dot (rot pole) (Q.symm (fderiv ℝ A x (rot x)))
  obtain ⟨σ,u,z⟩ : ∃ σ : ℝ, σ^2 = 1 ∧ 0 ≤ σ*v := by
    rcases le_total 0 v with l|l
    · exact ⟨1,by norm_num,by simpa⟩
    exact ⟨-1,by norm_num,by simpa⟩
  obtain ⟨L,i,r,c,f⟩ := frame p m u
  let B := Q.symm ∘ A ∘ L
  have der (y : Plane) : HasFDerivAt B
      ((Q.symm : Plane →L[ℝ] Plane).comp ((fderiv ℝ A (L y)).comp L)) y :=
    Q.symm.hasFDerivAt.comp y (((s.differentiable (by simp) (L y)).hasFDerivAt).comp y
      L.hasFDerivAt)
  have e : B pole = pole := by simp [B,i,← a]
  have n : Normal B := by
    refine normal_of_spin (Q.symm.contDiff.comp (s.comp L.contDiff))
      (Q.symm.injective.injOn.comp (j.comp L.injective.injOn c) (mapsTo_univ _ _))
      (b.comp (k.comp c)) ?_ e ?_ ?_
    · intro y my
      obtain ⟨D,h⟩ := d _ (c my)
      rw [(der y).fderiv,← h]
      exact ⟨(L.trans D).trans Q.symm,rfl⟩
    · change Q.symm (A (L (-pole))) = -pole
      rw [map_neg,i,o,map_neg,← a,Q.symm_apply_apply]
    · unfold spin
      rw [e,(der pole).fderiv]
      change 0 ≤ dot (rot pole) (Q.symm (fderiv ℝ A (L pole) (L (rot pole))))
      rw [i,r,map_smul,map_smul,map_smul,smul_eq_mul]
      exact z
  obtain ⟨G,J,w,t⟩ := n.extend
  refine ⟨_,_,(linear_equiv Q).comp (w.comp (linear_equiv L.symm)),eventuallyEq_principal.mpr ?_⟩
  intro y hy
  change Q (G (L.symm y)) = A y
  rw [eventuallyEq_principal.mp t (f hy)]
  simp [B]

end Conformal
end Deform
end Disk

theorem plane_disk_smoothing : plane_disk_smoothingSpec :=
  Disk.Deform.Conformal.reduce_circle Disk.Deform.Conformal.circle_extension

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original
