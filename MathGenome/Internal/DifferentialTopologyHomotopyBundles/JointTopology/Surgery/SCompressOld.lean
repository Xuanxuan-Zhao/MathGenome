import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCompressOld
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SIntervalCompress
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue

noncomputable section
namespace JointTopology.Surgery
open HandleData SurgeryData Set Topology Filter SmoothManifolds DGlue
universe u

namespace OldMotion
variable {n k q : ℕ} {W Y : Body.{u} n} {a : Wall k q → W.X}
  {P : Pushout W Y a}

lemma smoothTest (W : Body.{u} n) (f : W.X → W.X)
    (test : ∀ m (s : Set (ModelData.Euclidean m)) (g : s → W.X) (z : s),
      charts W.smooth s g z → charts W.smooth s (f ∘ g) z) :
    IsSmooth W.smooth W.smooth f := by
  have coord : ∀ c ∈ W.smooth.smoothStructure.val, ∀ x ∈ c.source,
      charts W.smooth (ModelData.modelSet n W.kind) (f ∘ c.symm) (c x) := by
    intro c hc x hx
    have hz := c.map_source hx
    apply test
    exact (testChart W.smooth hc _ _ _ (c.map_target hz)).mpr
      ⟨c.symm.continuousAt hz, univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,
       (c.open_target.eventually_mem hz).mono fun _ hw =>
         congrArg Subtype.val (c.right_inv hw).symm⟩
  intro x
  constructor
  · obtain ⟨c,hc,hx⟩ := W.smooth.smoothStructure.property.1.1 x
    apply ((coord c hc x hx).1.comp (c.continuousAt hx)).congr
    filter_upwards [c.open_source.eventually_mem hx] with y hy
    exact congrArg f (c.left_inv hy)
  intro c hc d hd hx hy
  obtain ⟨V,hV,hxV,F,hF,ef⟩ := (coord c hc x hx).2 d hd
    (by simp only [Function.comp_apply,c.left_inv hx]; exact hy)
  refine ⟨V,hV,hxV,F,hF,?_⟩
  filter_upwards [(c.continuousAt hx).eventually ef,c.open_source.eventually_mem hx] with y ey hy'
  exact ey.trans (congrArg (fun t => (d (f t)).val) (c.left_inv hy'))

lemma spheres (k : ℕ) : CompactSpace (Sphere k) := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere,dist_zero_right] using!
    (isCompact_sphere (0 : V k) 1)

variable (R : Rounding P)

abbrev liftPlane {ρ : ℝ} (T : Plane → Plane) (ht : MapsTo T (leftHalf ρ) (leftHalf ρ))
    (p : Rim k q × leftHalf ρ) : Rim k q × leftHalf ρ :=
  (p.1, ⟨T p.2.val, ht p.2.property⟩)

lemma extend {h : ℝ} (small : h < R.radius) (T : Plane → Plane)
    (ht : MapsTo T (leftHalf R.radius) (leftHalf R.radius))
    (sm : ContDiff ℝ (⊤ : ℕ∞) T)
    (fix : ∀ p ∈ leftHalf R.radius, p ∉ square h → T p = p) :
    ∃ f : W.X → W.X, IsSmooth W.smooth W.smooth f ∧
      (∀ p, f (R.left p) = R.left (liftPlane T ht p)) ∧
      ∀ x ∉ range R.left, f x = x := by
  classical
  let f := fun x => if e : x ∈ range R.left then
    R.left (liftPlane T ht e.choose) else x
  have onChart : ∀ p, f (R.left p) = R.left (liftPlane T ht p) := by
    intro p
    have e : R.left p ∈ range R.left := ⟨p,rfl⟩
    simp only [f,dite_eq_left e,R.leftProduct.1.injective e.choose_spec]
  have off : ∀ x ∉ range R.left, f x = x := fun x hx => dite_eq_right hx
  refine ⟨f,smoothTest W f ?_,onChart,off⟩
  intro m s g z hg
  by_cases hz : g z ∈ range R.left
  · have : Nonempty (Rim k q × leftHalf R.radius) := ⟨hz.choose⟩
    let i := R.leftProduct.1
    let b := (i.toOpenPartialHomeomorph R.left).symm ∘ g
    have eb : R.left ∘ b =ᶠ[𝓝 z] g := by
      filter_upwards [hg.1.eventually (i.isOpen_range.eventually_mem hz)] with y hy
      exact i.toOpenPartialHomeomorph_right_inv R.left hy
    obtain ⟨U,hU,hu,H,hH,eH⟩ := (R.leftProduct.2 _ m s b z rfl).mpr
      ((chartsCongr W.smooth eb).mpr hg)
    refine (chartsCongr W.smooth (f := R.left ∘ (liftPlane T ht ∘ b)) ?_).mp ?_
    swap
    · apply (R.leftProduct.2 _ m s _ z rfl).mp
      refine ⟨U,hU,hu,fun w => ((H w).1,(H w).2.1,T (H w).2.2),
        hH.fst.prodMk (hH.snd.fst.prodMk (sm.comp_contDiffOn hH.snd.snd)),?_⟩
      exact eH.fun_comp (fun w => (w.1,w.2.1,T w.2.2))
    · filter_upwards [eb] with y hy
      exact (onChart (b y)).symm.trans (congrArg f hy)
  have := spheres k
  have := spheres q
  have := W.smooth.topologicalManifold.hausdorff
  let D := Rim k q × Icc (0:ℝ) h × Icc (-h) h
  let b : D → Rim k q × leftHalf R.radius := fun p =>
    (p.1,⟨(p.2.1.val,p.2.2.val),⟨by
        rw [abs_of_nonneg p.2.1.property.1]
        exact p.2.1.property.2.trans_lt small,
      (abs_le.mpr p.2.2.property).trans_lt small⟩,p.2.1.property.1⟩)
  have cb : Continuous b := by unfold b; fun_prop
  have cl := (isCompact_range (R.leftProduct.1.continuous.comp cb)).isClosed
  have outside : g z ∈ (range (R.left ∘ b))ᶜ :=
    fun ⟨p,e⟩ => hz ⟨b p,e⟩
  refine (chartsCongr W.smooth (f := g) ?_).mp hg
  filter_upwards [hg.1.eventually (cl.isOpen_compl.eventually_mem outside)] with y hy
  change g y = f (g y)
  by_cases he : g y ∈ range R.left
  · obtain ⟨p,hp⟩ := he
    rw [← hp,onChart]
    have out : p.2.val ∉ square h := fun hsq => hy
      ⟨(p.1,⟨_,p.2.property.2,(le_abs_self _).trans hsq.1.le⟩,
        ⟨_,abs_le.mp hsq.2.le⟩),hp⟩
    exact congrArg R.left (Prod.ext rfl (Subtype.ext (fix _ p.2.property out).symm))
  exact (off _ he).symm

structure Axis (h : ℝ) (g : Plane → ℝ) : Prop where
  mono : ∀ t, StrictMono (fun x => g (t,x))
  zero : ∀ t, g (t,0) = 0
  fixed : ∀ t x, h ≤ |t| ∨ h ≤ |x| → g (t,x) = x

variable {h ρ : ℝ} {g : Plane → ℝ}

lemma Axis.bound (a : Axis h g) (hs : h < ρ) (t x : ℝ) (hx : |x| < ρ) :
    |g (t,x)| < ρ := by
  have hp := (abs_nonneg x).trans_lt hx
  have lo : g (t,-ρ) = -ρ := a.fixed _ _ (.inr (by simpa [abs_of_pos hp] using hs.le))
  have hi : g (t,ρ) = ρ := a.fixed _ _ (.inr (by simpa [abs_of_pos hp] using hs.le))
  exact abs_lt.mpr ⟨lo ▸ (show g (t,-ρ) < g (t,x) from (a.mono t) (abs_lt.mp hx).1),
    hi ▸ (show g (t,x) < g (t,ρ) from (a.mono t) (abs_lt.mp hx).2)⟩

def U (g : Plane → ℝ) (p : Plane) : Plane := (g (p.2,p.1),p.2)
def Vmove (g : Plane → ℝ) (p : Plane) : Plane := (p.1,-g (p.1,-p.2))

lemma Axis.umap (a : Axis h g) (hs : h < ρ) :
    MapsTo (U g) (leftHalf ρ) (leftHalf ρ) := by
  intro p hp
  exact ⟨⟨a.bound hs _ _ hp.1.1,hp.1.2⟩,(a.zero _).symm.le.trans
    ((a.mono _).monotone hp.2)⟩

lemma Axis.vmap (a : Axis h g) (hs : h < ρ) :
    MapsTo (Vmove g) (leftHalf ρ) (leftHalf ρ) := by
  intro p hp
  refine ⟨⟨hp.1.1,?_⟩,hp.2⟩
  change |-g (p.1,-p.2)| < ρ
  rw [abs_neg]
  exact a.bound hs _ _ (by rw [abs_neg]; exact hp.1.2)

lemma Axis.edge (a : Axis h g) (hs : h < ρ) (v : ℝ) (hv : v ∈ Ioo (-ρ) 0) :
    -g (0,-v) ∈ Ioo (-ρ) 0 := by
  have b : g (0,ρ) = ρ := a.fixed _ _ (.inr (hs.le.trans (le_abs_self _)))
  exact ⟨neg_lt_neg ((show g (0,-v) < g (0,ρ) from (a.mono 0)
    (by linarith [hv.1])).trans_le b.le),neg_neg_of_pos ((a.zero 0).symm.le.trans_lt
    ((a.mono 0) (neg_pos.mpr hv.2)))⟩

lemma Axis.out (a : Axis h g) {p : Plane} (hp : p ∉ square h) :
    U g p = p ∧ Vmove g p = p := by
  have e : h ≤ |p.1| ∨ h ≤ |p.2| := by
    by_contra! hn
    exact hp hn
  simp [U,Vmove,a.fixed _ _ e.symm,a.fixed p.1 (-p.2) (by rwa [abs_neg])]

end OldMotion
open OldMotion

set_option maxHeartbeats 1600000 in
theorem compressOld : compressOldType.{u} := by
  intro d k q W Y L M F G a _ _ S _ δ r hd dr hr R ρ B
  obtain ⟨h,rh,hs⟩ := exists_between hr
  have rp := hd.trans dr
  have hp := rp.trans rh
  obtain ⟨b,c,sb,sc,A⟩ := intervalCompress (-h) 0 r h r h δ
    (neg_lt_zero.mpr hp) rp.le rh rp rh hd
  obtain ⟨g,j,sg,sj,D⟩ := intervalCompress (δ/4) (δ/2) r h r h (δ/2)
    (by linarith) (by linarith) rh rp rh (by linarith)
  have cut : ∀ t x : ℝ, h ≤ |t| ∨ h ≤ |x| → h ≤ |t| ∨ x ≤ -h ∨ h ≤ x := by
    intro t x e
    by_contra! hn
    exact e.elim (not_le.mpr hn.1) (not_le.mpr (abs_lt.mpr hn.2))
  have fa : ∀ t x, h ≤ |t| ∨ h ≤ |x| → b (t,x) = x ∧ c (t,x) = x :=
    fun t x e => (A t).2.2.2.2.2.2.1 x (cut t x e)
  have fd : ∀ t x, h ≤ |t| ∨ h ≤ |x| → g (t,x) = x ∧ j (t,x) = x := by
    intro t x e
    apply (D t).2.2.2.2.2.2.1
    rcases cut t x e with e|e|e
    · exact .inl e
    · exact .inr (.inl (by linarith))
    · exact .inr (.inr e)
  have z : ∀ t, g (t,0) = 0 ∧ j (t,0) = 0 :=
    fun t => (D t).2.2.2.2.2.2.1 0 (.inr (.inl (by linarith)))
  have ab : Axis h b := ⟨fun t => (A t).1,fun t => (A t).2.2.1,fun t x e => (fa t x e).1⟩
  have ac : Axis h c := ⟨fun t => (A t).2.1,fun t => (A t).2.2.2.1,fun t x e => (fa t x e).2⟩
  have ag : Axis h g := ⟨fun t => (D t).1,fun t => (z t).1,fun t x e => (fd t x e).1⟩
  have aj : Axis h j := ⟨fun t => (D t).2.1,fun t => (z t).2,fun t x e => (fd t x e).2⟩
  have m := (ac.umap hs).comp (aj.vmap hs)
  have m' := (ag.vmap hs).comp (ab.umap hs)
  obtain ⟨f,sf,ef,of'⟩ := OldMotion.extend R hs (U c ∘ Vmove j) m
    (by unfold U Vmove; fun_prop)
    (fun p _ e => by rw [Function.comp_apply,(aj.out e).2,(ac.out e).1])
  obtain ⟨i,si,ei,oi⟩ := OldMotion.extend R hs (Vmove g ∘ U b) m'
    (by unfold U Vmove; fun_prop)
    (fun p _ e => by rw [Function.comp_apply,(ab.out e).1,(ag.out e).2])
  have left : Function.LeftInverse i f := by
    intro x
    by_cases hx : x ∈ range R.left
    · obtain ⟨p,rfl⟩ := hx
      rw [ef,ei]
      apply congrArg R.left
      refine Prod.ext rfl (Subtype.ext ?_)
      simp only [  Function.comp_apply,U,Vmove,neg_neg,
        show ∀ t x, b (t,c (t,x)) = x from fun t => (A t).2.2.2.2.2.1,
        show ∀ t x, g (t,j (t,x)) = x from fun t => (D t).2.2.2.2.2.1]
    rw [of' x hx,oi x hx]
  have right : Function.RightInverse i f := by
    intro x
    by_cases hx : x ∈ range R.left
    · obtain ⟨p,rfl⟩ := hx
      rw [ei,ef]
      apply congrArg R.left
      refine Prod.ext rfl (Subtype.ext ?_)
      simp only [  Function.comp_apply,U,Vmove,neg_neg,
        show ∀ t x, c (t,b (t,x)) = x from fun t => (A t).2.2.2.2.1,
        show ∀ t x, j (t,g (t,x)) = x from fun t => (D t).2.2.2.2.1]
    rw [oi x hx,of' x hx]
  refine ⟨δ/4,h,g,j,f,by linarith,by linarith,hs,sg,sj,fun t =>
    ⟨ag.mono t,aj.mono t,(D t).2.2.2.2.1,(D t).2.2.2.2.2.1,(D t).2.2.2.2.2.2.1⟩,
    fun v hv => ⟨ag.edge hs v hv,aj.edge hs v hv⟩,⟨sf,i,si,left,right⟩,?_,?_,?_⟩
  · intro x hx hn
    by_cases e : x ∈ range R.left
    · obtain ⟨p,rfl⟩ := e
      have u0 := (R.leftFace p).mp hx
      have vp : 0 ≤ p.2.val.2 := by
        by_contra! hv
        exact hn ⟨p.1,p.2.val.2,⟨(abs_lt.mp p.2.property.1.2).1,hv⟩,
          congrArg R.left (Prod.ext rfl (Subtype.ext (Prod.ext u0.symm rfl)))⟩
      have eq := ((D 0).2.2.2.2.2.2.1 (-p.2.val.2) (.inr (.inl (by linarith)))).2
      rw [ef]
      apply congrArg R.left
      refine Prod.ext rfl (Subtype.ext ?_)
      simp [U,Vmove,u0,eq,ac.zero]
      exact Prod.ext u0.symm rfl
    exact of' x e
  · intro z v hv
    refine ⟨aj.edge hs v hv,?_⟩
    unfold B
    rw [ef]
    apply congrArg R.left
    refine Prod.ext rfl (Subtype.ext ?_)
    simp [U,Vmove,ac.zero]
  intro p ep
  let t := b (p.2.val.2,p.2.val.1)
  have t0 : 0 ≤ t := (ab.zero _).symm.le.trans ((ab.mono _).monotone p.2.property.2)
  have td : t < δ := by
    simpa only [zero_add] using (A p.2.val.2).2.2.2.2.2.2.2 p.2.val.1
      ep.2.le p.2.property.2 (le_of_abs_le ep.1.le)
  have tr : |t| < r := by rw [abs_of_nonneg t0]; exact td.trans dr
  have vr : |-p.2.val.2| < r := by rw [abs_neg]; exact ep.2
  have gd : g (t,-p.2.val.2) < δ := by
    by_cases e : δ/2 ≤ -p.2.val.2
    · have := (D t).2.2.2.2.2.2.2 _ tr.le e (le_of_abs_le vr.le)
      linarith
    have lt : g (t,-p.2.val.2) < g (t,δ/2) := (ag.mono t) (lt_of_not_ge e)
    rw [(D t).2.2.1] at lt
    linarith
  have gl : -r < g (t,-p.2.val.2) := by
    have lt : g (t,-r) < g (t,-p.2.val.2) := (ag.mono t) (abs_lt.mp vr).1
    rwa [((D t).2.2.2.2.2.2.1 (-r) (.inr (.inl (by linarith)))).1] at lt
  refine ⟨liftPlane _ m' p,⟨tr,?_⟩,td,neg_lt_neg gd,?_⟩
  · change |-g (t,-p.2.val.2)| < r
    rw [abs_neg]
    exact abs_lt.mpr ⟨gl,gd.trans dr⟩
  · rw [← ei,right]
end JointTopology.Surgery
