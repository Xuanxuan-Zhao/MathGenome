import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTubeRimAlign
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAttachTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCollarCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim

/-!
Compare the quadrant charts first. Their wall reparametrization lifts to the old
body by shrinking the two framings to the same half-radius framing. The remaining
half-plane comparison fixes the wall pointwise. Both comparisons use a common
Euclidean extension argument, proved below in namespace Transverse.
-/
noncomputable section
namespace JointTopology.BallTube
open HandleData SurgeryData Set SmoothManifolds Filter Topology
universe u
namespace RimAlignment
open Surgery Surgery.Remark
set_option maxHeartbeats 800000

variable {d : ℕ}
abbrev Edge (d : ℕ) (a : ℝ) := Rim 1 d × Ico (0:ℝ) a
def edgeTests (d : ℕ) (a : ℝ) : Plots (Edge d a) :=
  ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val))

variable {A M : Closed.{u} d} (D : Cobordism A M)

def Relative (D : Cobordism A M) (l : D.W.X ≃ₜ D.W.X) : Prop :=
  Preserves (charts D.W.smooth) (charts D.W.smooth) l ∧
  ∃ U : Set D.W.X, IsOpen U ∧ range D.incoming.map ⊆ U ∧ EqOn l id U

theorem Relative.compInv {l r : D.W.X ≃ₜ D.W.X}
    (hl : Relative D l) (hr : Relative D r) : Relative D (l.trans r.symm) := by
  obtain ⟨p,U,ho,hu,eu⟩ := hl
  obtain ⟨q,V,hv,hv',ev⟩ := hr
  refine ⟨Preserves.comp (j := ⇑l) (l := ⇑r.symm) (Preserves.inv (e := r) q) p,U ∩ V,ho.inter hv,subset_inter hu hv',?_⟩
  intro x hx
  change r.symm (l x) = x
  exact r.symm_apply_eq.mpr ((eu hx.1).trans (ev hx.2).symm)

open CollarLift

/-- Lift an ambient isotopy of the outgoing face with support away from the incoming face. -/
theorem liftEnd {H : unitInterval × M.X → M.X}
    (hH : IsAmbientIsotopy M.smooth H) :
    ∃ l : D.W.X ≃ₜ D.W.X, Relative D l ∧
      ∀ x, l (D.outgoing.map x) = D.outgoing.map (H (1,x)) := by
  let : CompactSpace D.W.X := D.compact
  obtain ⟨J,K,_⟩ := DCollar.disjoint D.incoming D.outgoing D.separate
  let c : Collared D := ⟨J,K⟩
  obtain ⟨F,χ,r,δ,hχ,hδ,hdr,hr,h1,h0,hj,hout,ε,hε,hfix⟩ := lift c hH
  obtain ⟨E,hE,hp⟩ := lift_homeo c.right.product hH hχ F hj
    (off_collar c hH hr h0 hj hout)
  refine ⟨E,⟨hp,c.left.j '' {p | p.2.val < ε},c.left.product.1.isOpenMap _
    (isOpen_lt continuous_snd.subtype_val continuous_const),?_,?_⟩,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨(x,⟨0,le_rfl,c.left.pos⟩),hε,c.left.base x⟩
  · rintro _ ⟨⟨x,s⟩,hs,rfl⟩
    rw [hE]
    exact hfix x s hs
  · intro x
    rw [hE,← c.right.base x,hj,h1 0 hδ.le,c.right.base]

/-- A half-radius framing is the common endpoint for the original and reparametrized feet. -/
theorem shrinkFoot (a : Framing M 1 d) :
    ∃ l : D.W.X ≃ₜ D.W.X, Relative D l ∧
      ∀ z : Wall 1 d, ∃ y : Disk d, y.val = (1/2 : ℝ) • z.2.val ∧
        l (D.outgoing.map (a.a z)) = D.outgoing.map (a.a (z.1,y)) := by
  obtain ⟨b,hb,hb0,hb1⟩ := shrinkAttachment a (1/2) (by norm_num) (by norm_num)
  obtain ⟨H,_,hH,_,_,_,eq⟩ := extendAttachment b hb univ isOpen_univ
    (fun _ _ => mem_univ _)
  obtain ⟨l,hl,el⟩ := liftEnd D hH
  refine ⟨l,hl,?_⟩
  intro z
  obtain ⟨y,hy,ey⟩ := hb1 1 z
  refine ⟨y,by simpa using hy,?_⟩
  have e := eq 1 z
  rw [hb0,ey] at e
  rw [el,e]

theorem extendFoot (a : Framing M 1 d) (φ : Wall 1 d ≃ₜ Wall 1 d)
    (hp : Preserves (wallPlots 1 d) (wallPlots 1 d) φ)
    (he : ∀ z, ‖z.2.val‖ ≤ 1/2 → φ z = z) :
    ∃ l : D.W.X ≃ₜ D.W.X, Relative D l ∧
      ∀ z, l (D.outgoing.map (a.a z)) = D.outgoing.map (a.a (φ z)) := by
  let b : Framing M 1 d := ⟨a.dim,a.a ∘ φ,a.emb.comp φ.isEmbedding,
    Preserves.comp a.smooth hp⟩
  obtain ⟨l,hl,el⟩ := shrinkFoot D a
  obtain ⟨r,hr,er⟩ := shrinkFoot D b
  refine ⟨l.trans r.symm,Relative.compInv D hl hr,?_⟩
  intro z
  obtain ⟨y,hy,ey⟩ := el z
  obtain ⟨w,hw,ew⟩ := er z
  have h : ‖y.val‖ ≤ 1/2 := by
    rw [hy,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    exact mul_le_of_le_one_right (by norm_num) z.2.property
  have e : w = y := Subtype.ext (hw.trans hy.symm)
  change r.symm (l _) = _
  apply r.symm_apply_eq.mpr
  change l _ = r (D.outgoing.map (b.a z))
  rw [ey,ew,e]
  exact congrArg (D.outgoing.map ∘ a.a) (he (z.1,y) h).symm

section Ambient
open scoped ContDiff Manifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Compact support globalizes local inverses on a whole time interval about a fixed slice. -/
theorem ambientStep (f : ℝ × E → E) {a : ℝ} {K : Set E}
    (hk : IsCompact K) (hf : ∀ x, f (a,x) = x)
    (ho : ∀ t x, x ∉ K → f (t,x) = x)
    (hs : ∀ x ∈ K, ∃ U : Set (ℝ × E), IsOpen U ∧ (a,x) ∈ U ∧ ContDiffOn ℝ ∞ f U) :
    ∀ᶠ t in 𝓝 a, ∃ F : E ≃ₜ E, (∀ x, F x = f (t,x)) ∧
      ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm := by
  classical
  let T : ℝ × E → ℝ × E := fun z => (z.1,f z)
  have patch (x : E) (hx : x ∈ K) :
      ∃ j : OpenPartialHomeomorph (ℝ × E) (ℝ × E), (a,x) ∈ j.source ∧
        (j : ℝ × E → ℝ × E) = T ∧ ContDiffOn ℝ ∞ j.symm j.target := by
    obtain ⟨U,hU,hx',h⟩ := hs x hx
    exact Radial.sliceInverse _ hU h hx' (uniqueDiffOn_univ x (mem_univ _))
      (mem_univ _) (Eventually.of_forall hf)
  have inj : InjOn T ({a} ×ˢ K) := by
    rintro ⟨s,x⟩ ⟨hs,_⟩ ⟨t,y⟩ ⟨ht,_⟩ h
    change s = a at hs
    change t = a at ht
    subst s t
    simpa [T,hf] using h
  have ct (x : E) (hx : x ∈ K) : ContinuousAt T (a,x) := by
    obtain ⟨j,hj,e,_⟩ := patch x hx
    rw [← e]
    exact j.continuousAt hj
  obtain ⟨V,hv,sub,iv⟩ := inj.exists_isOpen_superset (isCompact_singleton.prod hk)
    (by
      rintro ⟨t,x⟩ ⟨ht,hx⟩
      obtain rfl : t = a := ht
      exact ct x hx)
    (by
      rintro ⟨t,x⟩ ⟨ht,hx⟩
      obtain rfl : t = a := ht
      obtain ⟨j,hj,e,_⟩ := patch x hx
      exact ⟨_,j.open_source.mem_nhds hj,e ▸ j.injOn⟩)
  have near : ∀ᶠ t in 𝓝 a, ∀ x ∈ K,
      (t,x) ∈ V ∧ T (t,x) ∈ V ∧ ContDiffAt ℝ ∞ (fun y => f (t,y)) x ∧
      ∃ g : E → E, ContDiffAt ℝ ∞ g x ∧ ∀ᶠ y in 𝓝 x, f (t,g y) = y := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨j,hj,e,hg⟩ := patch x hx
    obtain ⟨U,hU,hx',h⟩ := hs x hx
    have hV := hv.mem_nhds (sub (show (a,x) ∈ {a} ×ˢ K from ⟨rfl,hx⟩))
    have ex : T (a,x) = (a,x) := Prod.ext rfl (hf x)
    have hT : (a,x) ∈ j.target := by rw [← ex,← e]; exact j.map_source hj
    filter_upwards [hV,ct x hx (show V ∈ 𝓝 (T (a,x)) by rwa [ex]),
      hU.mem_nhds hx',j.open_target.mem_nhds hT] with z hz hz' hu ht
    have hp : ContDiffAt ℝ ∞ (fun y : E => (z.1,y)) z.2 :=
      contDiffAt_const.prodMk contDiffAt_id
    refine ⟨hz,hz',(h.contDiffAt (hU.mem_nhds hu)).comp _ hp,
      fun y => (j.symm (z.1,y)).2,
      ((hg.contDiffAt (j.open_target.mem_nhds ht)).comp _ hp).snd,?_⟩
    filter_upwards [hp.continuousAt.eventually (j.open_target.eventually_mem ht)] with y hy
    have eq := j.right_inv hy
    change (j : ℝ × E → ℝ × E) _ = _ at eq
    rw [e] at eq
    have h1 : (j.symm (z.1,y)).1 = z.1 := by exact (congrArg Prod.fst eq : (T (j.symm (z.1,y))).1 = (z.1,y).1)
    exact (congrArg f (Prod.ext h1.symm rfl : (z.1,(j.symm (z.1,y)).2) =
      j.symm (z.1,y))).trans (congrArg Prod.snd eq)
  filter_upwards [near] with t ht
  have hi : Function.Injective (fun x => f (t,x)) := by
    have aux (x y : E) (hx : x ∈ K) (e : f (t,x) = f (t,y)) : x = y := by
      have hy : (t,y) ∈ V := by
        by_cases h : y ∈ K
        · exact (ht y h).1
        · have e' : T (t,x) = (t,y) := Prod.ext rfl (e.trans (ho t y h))
          exact e' ▸ (ht x hx).2.1
      exact congrArg Prod.snd (iv (ht x hx).1 hy (Prod.ext rfl e))
    intro x y e
    by_cases hx : x ∈ K
    · exact aux x y hx e
    by_cases hy : y ∈ K
    · exact (aux y x hy e.symm).symm
    exact (ho t x hx).symm.trans (e.trans (ho t y hy))
  have allx (x : E) : ContDiffAt ℝ ∞ (fun y => f (t,y)) x ∧
      ∃ g : E → E, ContDiffAt ℝ ∞ g x ∧ ∀ᶠ y in 𝓝 x, f (t,g y) = y := by
    by_cases hx : x ∈ K
    · exact (ht x hx).2.2
    have e : (fun y => f (t,y)) =ᶠ[𝓝 x] id :=
      (hk.isClosed.isOpen_compl.eventually_mem hx).mono fun y hy => ho t y hy
    exact ⟨contDiffAt_id.congr_of_eventuallyEq e,id,contDiffAt_id,e⟩
  choose g hg eg using fun x => (allx x).2
  let G := fun x => g x x
  have er : Function.RightInverse G (fun x => f (t,x)) := fun x => (eg x).self_of_nhds
  have dg : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.mpr fun x =>
    (hg x).congr_of_eventuallyEq ((eg x).mono fun y hy => hi ((er y).trans hy.symm))
  have df := contDiff_iff_contDiffAt.mpr (fun x => (allx x).1)
  exact ⟨⟨⟨_,G,fun x => hi (er _),er⟩,df.continuous,dg.continuous⟩,fun _ => rfl,df,dg⟩

variable {C : Type*} (mark : E → C) (U K : Set E)

/-- A change of ambient coordinates preserving a marking, relative to the exterior of U. -/
def RelatedGerm (g h : E → E) : Prop :=
  ∃ F : E ≃ₜ E, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm ∧
    (∀ x, mark (F x) = mark x) ∧ EqOn F id Uᶜ ∧
    ∀ x ∈ K, F ∘ g =ᶠ[𝓝 x] h

variable {mark U K} {g h k : E → E}

omit [FiniteDimensional ℝ E] in
theorem RelatedGerm.symm (p : RelatedGerm mark U K g h) : RelatedGerm mark U K h g := by
  obtain ⟨F,d,e,m,r,b⟩ := p
  refine ⟨F.symm,e,d,fun x => ?_,fun x hx => F.symm_apply_eq.mpr (r hx).symm,?_⟩
  · simpa using (m (F.symm x)).symm
  · exact fun x hx => (b x hx).mono fun y hy => F.symm_apply_eq.mpr hy.symm

omit [FiniteDimensional ℝ E] in
theorem RelatedGerm.trans (p : RelatedGerm mark U K g h) (q : RelatedGerm mark U K h k) :
    RelatedGerm mark U K g k := by
  obtain ⟨F,d,e,m,r,b⟩ := p
  obtain ⟨G,d',e',m',r',b'⟩ := q
  exact ⟨F.trans G,d'.comp d,e.comp e',fun x => (m' _).trans (m x),
    fun x hx => (congrArg G (r hx)).trans (r' hx),
    fun x hx => ((b x hx).fun_comp G).trans (b' x hx)⟩

theorem localReverse (hk : IsCompact K) (f : E → E) (hf : EqOn f id K)
    {V : Set E} (hv : IsOpen V) (sub : K ⊆ V) (hd : ContDiffOn ℝ ∞ f V)
    (hi : ∀ x ∈ K, Function.Injective (fderiv ℝ f x)) :
    ∃ (g : E → E) (W : Set E), IsOpen W ∧ K ⊆ W ∧ ContDiffOn ℝ ∞ g W ∧
      MapsTo g W V ∧ RightInvOn g f W ∧ ∀ x ∈ K, g ∘ f =ᶠ[𝓝 x] id := by
  classical
  have inj : InjOn f K := fun x hx y hy e => (hf hx).symm.trans (e.trans (hf hy))
  obtain ⟨B,hB,hkb,hb⟩ := inj.exists_isOpen_superset hk
    (fun x hx => (hd.contDiffAt (hv.mem_nhds (sub hx))).continuousAt)
    (by
      intro x hx
      obtain ⟨j,hj,e,_⟩ := Radial.smoothInverse hv hd (sub hx) (hi x hx)
      exact ⟨_,j.open_source.mem_nhds hj,e ▸ j.injOn⟩)
  let g := Function.invFunOn f B
  let W := interior {y | g y ∈ V ∧ f (g y) = y ∧ ContDiffAt ℝ ∞ g y}
  have mem (x : E) (hx : x ∈ K) : x ∈ W := by
    obtain ⟨j,hj,e,d⟩ := Radial.smoothInverse hv hd (sub hx) (hi x hx)
    have ex : j x = x := (congrFun e x).trans (hf hx)
    have htx := j.map_source hj
    rw [ex] at htx
    have ey : j.symm x = x := by simpa only [ex] using j.left_inv hj
    have hs : ∀ᶠ y in 𝓝 x, j.symm y ∈ B ∩ V := j.continuousAt_symm htx
      ((hB.inter hv).mem_nhds (ey.symm ▸ (show x ∈ B ∩ V from ⟨hkb hx,sub hx⟩)))
    have eq : g =ᶠ[𝓝 x] j.symm := by
      filter_upwards [hs,j.open_target.eventually_mem htx] with y hy hy'
      have er : f (j.symm y) = y := by rw [← e]; exact j.right_inv hy'
      exact (congrArg g er.symm).trans (hb.leftInvOn_invFunOn hy.1)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hs,j.open_target.eventually_mem htx,eventually_eventually_nhds.mpr eq]
      with y hy hy' eq'
    refine ⟨eq'.self_of_nhds.symm ▸ hy.2,?_,
      (d.contDiffAt (j.open_target.mem_nhds hy')).congr_of_eventuallyEq eq'⟩
    rw [eq'.self_of_nhds,← e]
    exact j.right_inv hy'
  have prop (y : E) (hy : y ∈ W) : g y ∈ V ∧ f (g y) = y ∧ ContDiffAt ℝ ∞ g y :=
    (show W ⊆ {y | g y ∈ V ∧ f (g y) = y ∧ ContDiffAt ℝ ∞ g y} from interior_subset) hy
  exact ⟨g,W,isOpen_interior,mem,fun y hy => (prop y hy).2.2.contDiffWithinAt,
    fun y hy => (prop y hy).1,fun y hy => (prop y hy).2.1,fun x hx =>
      (hB.eventually_mem (hkb hx)).mono fun y hy => hb.leftInvOn_invFunOn hy⟩

/-- Extend a marked deformation of a compact fixed set. Markings can record the two
face inequalities, the wall, and individual points of any prescribed stationary set. -/
theorem extendDeformation (mark : E → C) (hk : IsCompact K) (hu : IsOpen U) (ku : K ⊆ U)
    (H : ℝ → E → E) {V : Set E} (hv : IsOpen V) (kv : K ⊆ V)
    (hd : ContDiffOn ℝ ∞ (fun z : ℝ × E => H z.1 z.2) (univ ×ˢ V))
    (fix : ∀ a : unitInterval, EqOn (H a.val) id K)
    (hm : ∀ a : unitInterval, ∀ x ∈ V, mark (H a.val x) = mark x)
    (hi : ∀ a : unitInterval, ∀ x ∈ K, Function.Injective (fderiv ℝ (H a.val) x)) :
    RelatedGerm mark U K (H 0) (H 1) := by
  classical
  have step (a : unitInterval) :
      ∀ᶠ t in 𝓝 a, RelatedGerm mark U K (H a.val) (H t.val) := by
    have ds : ContDiffOn ℝ ∞ (H a.val) V :=
      hd.comp (contDiffOn_const.prodMk contDiffOn_id) (fun x hx => ⟨mem_univ _,hx⟩)
    obtain ⟨g,W,hw,kw,dg,maps,er,el⟩ := localReverse hk _ (fix a) hv kv ds (hi a)
    obtain ⟨L,hl,kl,lu⟩ := exists_compact_between hk (hu.inter hw) (subset_inter ku kw)
    obtain ⟨χ,hχ,off,bd⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
      𝓘(ℝ,E) (n := ⊤) hk.isClosed kl
    have dc : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.mp χ.contMDiff
    let time := fun z : ℝ × E => a.val + χ z.2 * (z.1 - a.val)
    let f : ℝ × E → E := fun z => if z.2 ∈ W then H (time z) (g z.2) else z.2
    have fa (x : E) : f (a.val,x) = x := by
      by_cases h : x ∈ W
      · simpa [f,h,time] using er h
      · simp [f,h]
    have out (t : ℝ) (x : E) (hx : x ∉ L) : f (t,x) = x := by
      by_cases h : x ∈ W
      · simpa [f,h,time,off x hx] using er h
      · simp [f,h]
    have df : ContDiffOn ℝ ∞ f (univ ×ˢ W) := by
      have dt : ContDiff ℝ ∞ time :=
        contDiff_const.add ((dc.comp contDiff_snd).mul (contDiff_fst.sub contDiff_const))
      apply (hd.comp (dt.contDiffOn.prodMk (dg.comp contDiffOn_snd
        (show MapsTo Prod.snd (univ ×ˢ W : Set (ℝ × E)) W from fun _ hz => hz.2)))
        (fun z hz => ⟨mem_univ _,maps hz.2⟩)).congr
      intro z hz
      simp only [f,hz.2,ite_true,Function.comp_apply]
    have small := ambientStep f hl fa out (fun x hx =>
      ⟨_,isOpen_univ.prod hw,⟨mem_univ _,(lu hx).2⟩,df⟩)
    filter_upwards [continuous_subtype_val.continuousAt.eventually small] with t ht
    obtain ⟨F,e,dF,dG⟩ := ht
    refine ⟨F,dF,dG,?_,fun x hx => (e x).trans (out t x (fun h => hx (lu h).1)),?_⟩
    · intro x
      rw [e]
      by_cases hx : x ∈ W
      · have ht' : time (t.val,x) ∈ Icc (0:ℝ) 1 := by
          have h := convex_Icc (𝕜 := ℝ) (0:ℝ) 1 a.property t.property
            (sub_nonneg.mpr (bd x).2) (bd x).1 (sub_add_cancel 1 (χ x))
          convert h using 1
          simp only [time,smul_eq_mul]
          ring
        simp only [f,hx,ite_true]
        exact (hm ⟨_,ht'⟩ _ (maps hx)).trans
          ((hm a _ (maps hx)).symm.trans (congrArg mark (er hx)))
      · simp [f,hx]
    · intro x hx
      have ca : Tendsto (H a.val) (𝓝 x) (𝓝 x) := by
        have h := (ds.contDiffAt (hv.mem_nhds (kv hx))).continuousAt.tendsto
        rwa [show H a.val x = x from fix a hx] at h
      filter_upwards [ca (hw.mem_nhds (kw hx)),ca (nhds_le_nhdsSet hx hχ),el x hx]
        with y hy he hy'
      change H a.val y ∈ W at hy
      change χ (H a.val y) = 1 at he
      change g (H a.val y) = y at hy'
      simp [Function.comp_apply,e,f,time,hy,he,hy']
  let S : Set unitInterval := {a | RelatedGerm mark U K (H 0) (H a.val)}
  have cl : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun a ha => (step a).mono fun t ht h =>
        ha (RelatedGerm.trans h ht.symm)
    · exact isOpen_iff_mem_nhds.mpr fun a ha => (step a).mono fun t ht =>
        RelatedGerm.trans ha ht
  have first : (0 : unitInterval) ∈ S :=
    ⟨Homeomorph.refl E,contDiff_id,contDiff_id,fun _ => rfl,fun _ _ => rfl,fun _ _ => .rfl⟩
  have last : (1 : unitInterval) ∈ S := cl.eq_univ ⟨_,first⟩ ▸ mem_univ _
  exact last

end Ambient

section Transitions
open scoped ContDiff
variable {X Y E G : Type} {Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Get an actual smooth map on ambient vector spaces for a chart transition.
The transition is only prescribed on the original domain, which can have corners. -/
theorem extendTransition [LocallyCompactSpace Z] [T2Space Z]
    {e : X → E} (ec : Continuous e) (ei : Function.Injective e)
    {g : Y → G} {P : Plots Z} {i : X → Z} {j : Y → Z}
    (hi : openProduct (ambient e) P i) (hj : openProduct (ambient g) P j)
    {K : Set X} (hk : IsCompact K) (h : MapsTo i K (range j)) :
    ∃ (F : E → G) (U : Set X), ContDiff ℝ ∞ F ∧ IsOpen U ∧ K ⊆ U ∧
      ∀ x ∈ U, ∃ y, j y = i x ∧ F (e x) = g y := by
  let : LocallyCompactSpace X := hi.1.locallyCompactSpace
  let : T2Space X := hi.1.isEmbedding.t2Space
  obtain ⟨L,hl,kl,lu⟩ := exists_compact_between hk
    (hj.1.isOpen_range.preimage hi.1.continuous) h
  let : CompactSpace L := isCompact_iff_compactSpace.mp hl
  choose a ha using fun x : L => (show ∃ y, j y = i x.val from lu x.property)
  have aux : ∀ n (s : Set (ModelData.Euclidean n)) (p : s → L) x,
      ambient (e ∘ Subtype.val) s p x → ambient (g ∘ a) s p x := by
    intro n s p x hp
    have hp' := (hi.2 _ n s (Subtype.val ∘ p) x rfl).mp hp
    rw [show i ∘ Subtype.val ∘ p = j ∘ a ∘ p from funext fun z => (ha (p z)).symm] at hp'
    exact (hj.2 _ n s (a ∘ p) x rfl).mpr hp'
  obtain ⟨F,dF,hF⟩ := Radial.extendPlot (e ∘ (Subtype.val : L → X))
    (ec.comp continuous_subtype_val) (ei.comp Subtype.val_injective) (g ∘ a) aux
  refine ⟨F,interior L,dF,isOpen_interior,kl,?_⟩
  intro x hx
  let p : L := ⟨x,interior_subset hx⟩
  exact ⟨a p,ha p,hF p⟩
end Transitions

abbrev Space (d : ℕ) := V 1 × V d × Plane
abbrev Patch (d : ℕ) (U : Set Plane) := Rim 1 d × U

def coord {U : Set Plane} (p : Patch d U) : Space d := (p.1.1.val,p.1.2.val,p.2.val)

def corePoint {U : Set Plane} (h : (0 : Plane) ∈ U) (z : Rim 1 d) : Patch d U :=
  (z,⟨0,h⟩)

theorem coreCompact {U : Set Plane} (h : (0 : Plane) ∈ U) :
    IsCompact (range (corePoint (d := d) h)) := by
  let : CompactSpace (HandleData.Sphere 1) := Radial.sphereCompact
  let : CompactSpace (HandleData.Sphere d) := Radial.sphereCompact
  exact isCompact_range (continuous_id.prodMk continuous_const)

/-- The same extension applies to both halves even when the chart radii differ. -/
theorem chartChange {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {P : Plots Z} {U V : Set Plane} (hu : (0 : Plane) ∈ U) (hv : (0 : Plane) ∈ V)
    {i : Patch d U → Z} {j : Patch d V → Z}
    (hi : openProduct (seamPlots 1 d U) P i) (hj : openProduct (seamPlots 1 d V) P j)
    (h : ∀ z, i (corePoint hu z) = j (corePoint hv z)) :
    ∃ (F : Space d → Space d) (W : Set (Patch d U)),
      ContDiff ℝ (⊤ : ℕ∞) F ∧ IsOpen W ∧ range (corePoint hu) ⊆ W ∧
      ∀ x ∈ W, ∃ y, j y = i x ∧ F (coord x) = coord y := by
  apply extendTransition (e := coord) (g := coord) _ _ hi hj (coreCompact hu)
  · rintro _ ⟨z,rfl⟩
    exact ⟨_,(h z).symm⟩
  · unfold coord
    fun_prop
  · intro p q e
    exact Prod.ext (Prod.ext (Subtype.ext (congrArg Prod.fst e))
      (Subtype.ext (congrArg (fun z => z.2.1) e))) (Subtype.ext (congrArg (fun z => z.2.2) e))

theorem wallEmbedding : IsEmbedding (wall : Wall 1 d → Handle 1 d) := by
  have e : IsEmbedding (fun z : HandleData.Sphere 1 =>
      (⟨z.val,z.property.le⟩ : Disk 1)) :=
    IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  exact e.prodMap IsEmbedding.id

/-- Recover the wall marking from a block automorphism preserving the attaching face. -/
theorem restrictBlock (r : Handle 1 d ≃ₜ Handle 1 d)
    (pr : Preserves (handlePlots 1 d) (handlePlots 1 d) r)
    (hr : ∀ x, r x ∈ range wall ↔ x ∈ range wall) :
    ∃ φ : Wall 1 d ≃ₜ Wall 1 d, Preserves (wallPlots 1 d) (wallPlots 1 d) φ ∧
      ∀ z, r (wall z) = wall (φ z) := by
  choose f ef using fun z => (hr (wall z)).mpr (mem_range_self _)
  choose g eg using fun z => (hr (r.symm (wall z))).mp
    (show r (r.symm (wall z)) ∈ range wall by rw [r.apply_symm_apply]; exact mem_range_self _)
  have cf : Continuous f := wallEmbedding.continuous_iff.mpr
    ((show wall ∘ f = r ∘ wall from funext ef).symm ▸ r.continuous.comp wallEmbedding.continuous)
  have cg : Continuous g := wallEmbedding.continuous_iff.mpr
    ((show wall ∘ g = r.symm ∘ wall from funext eg).symm ▸
      r.symm.continuous.comp wallEmbedding.continuous)
  have gf (x) : g (f x) = x :=
    wallEmbedding.injective (by rw [eg,ef,r.symm_apply_apply])
  have fg (x) : f (g x) = x :=
    wallEmbedding.injective (by rw [ef,eg,r.apply_symm_apply])
  refine ⟨⟨⟨f,g,gf,fg⟩,cf,cg⟩,?_,fun z => (ef z).symm⟩
  intro z n s p x _
  have eq := pr _ n s (wall ∘ p) x rfl
  rw [show r ∘ wall ∘ p = wall ∘ f ∘ p from funext fun y => (ef (p y)).symm] at eq
  exact eq

section Assembly
variable {D : Cobordism A M} {N L : Closed.{u} d}
  {E : Cobordism A N} {C : Cobordism A L} {a : Framing M 1 d}
  (S : Step D.outgoing E.outgoing a) (B : Step D.outgoing C.outgoing a)

abbrev axis {s : ℝ} (v : Ico (0:ℝ) s) : Plane := (0,v.val)

lemma axisSquare {s : ℝ} (v : Ico (0:ℝ) s) : axis v ∈ square s :=
  ⟨by simpa using v.property.1.trans_lt v.property.2,by
    simpa [axis,abs_of_nonneg v.property.1] using v.property.2⟩

def oldAxis {s : ℝ} (v : Ico (0:ℝ) s) : leftHalf s :=
  ⟨axis v,axisSquare v,le_rfl⟩

def blockAxis {s : ℝ} (v : Ico (0:ℝ) s) : quadrant s :=
  ⟨axis v,axisSquare v,le_rfl,v.property.1⟩

def sharpAxis {s : ℝ} (v : Ico (0:ℝ) s) : angle s :=
  ⟨axis v,axisSquare v,Or.inl le_rfl⟩

theorem axisFaces {i : Edge d S.glue.rounding.radius → Wall 1 d}
    (e : ∀ p, S.glue.old ((D.outgoing.map ∘ a.a) (i p)) =
      S.glue.rounding.chart (p.1,S.glue.rounding.change (sharpAxis p.2))) :
    ∀ z v, S.glue.rounding.left (z,oldAxis v) = D.outgoing.map (a.a (i (z,v))) ∧
      S.glue.rounding.right (z,blockAxis v) = wall (i (z,v)) := by
  intro z v
  constructor
  · apply S.glue.oldEmb.injective
    exact (S.glue.rounding.oldChart _).trans (e (z,v)).symm
  · apply S.glue.blockEmb.injective
    exact (S.glue.rounding.blockChart _).trans ((e (z,v)).symm.trans
      ((S.glue.meet _ _).mpr ⟨_,rfl,rfl⟩))

def BlockAligned (r : Handle 1 d ≃ₜ Handle 1 d) (t : ℝ) : Prop :=
  ∀ z (p : quadrant S.glue.rounding.radius) (v : quadrant B.glue.rounding.radius),
    p.val ∈ square t → p.val = v.val →
    r (S.glue.rounding.right (z,p)) = B.glue.rounding.right (z,v)

def LeftAligned (l : D.W.X ≃ₜ D.W.X) (t : ℝ) : Prop :=
  ∀ z (p : leftHalf S.glue.rounding.radius) (v : leftHalf B.glue.rounding.radius),
    p.val ∈ square t → p.val = v.val →
    l (S.glue.rounding.left (z,p)) = B.glue.rounding.left (z,v)

def EdgeAligned (l : D.W.X ≃ₜ D.W.X) (t : ℝ) : Prop :=
  ∀ z (p : Ico (0:ℝ) S.glue.rounding.radius) (v : Ico (0:ℝ) B.glue.rounding.radius),
    p.val < t → p.val = v.val →
    l (S.glue.rounding.left (z,oldAxis p)) = B.glue.rounding.left (z,oldAxis v)

/-- A block comparison supported outside the inner half determines the wall
map. The induced map lifts over the old summand with the exact same edge germ. -/
theorem liftBlock {i : Edge d S.glue.rounding.radius → Wall 1 d}
    {j : Edge d B.glue.rounding.radius → Wall 1 d}
    (ei : ∀ p, S.glue.old ((D.outgoing.map ∘ a.a) (i p)) =
      S.glue.rounding.chart (p.1,S.glue.rounding.change (sharpAxis p.2)))
    (ej : ∀ p, B.glue.old ((D.outgoing.map ∘ a.a) (j p)) =
      B.glue.rounding.chart (p.1,B.glue.rounding.change (sharpAxis p.2)))
    {r : Handle 1 d ≃ₜ Handle 1 d} {t : ℝ}
    (pr : Preserves (handlePlots 1 d) (handlePlots 1 d) r)
    (hr : ∀ x, r x ∈ range wall ↔ x ∈ range wall)
    (inner : ∀ z, ‖z.2.val‖ ≤ 1/2 → r (wall z) = wall z)
    (align : BlockAligned S B r t) :
    ∃ (φ : Wall 1 d ≃ₜ Wall 1 d) (l : D.W.X ≃ₜ D.W.X),
      Preserves (wallPlots 1 d) (wallPlots 1 d) φ ∧ Relative D l ∧
      (∀ z, l (D.outgoing.map (a.a z)) = D.outgoing.map (a.a (φ z))) ∧
      (∀ z, r (wall z) = wall (φ z)) ∧ EdgeAligned S B l t := by
  obtain ⟨φ,hφ,eq⟩ := restrictBlock r pr hr
  obtain ⟨l,hl,el⟩ := extendFoot D a φ hφ
    (fun z hz => wallEmbedding.injective ((eq z).symm.trans (inner z hz)))
  refine ⟨φ,l,hφ,hl,el,eq,?_⟩
  intro z p v hp ep
  have sq : axis p ∈ square t := axisSquare (s := t) ⟨p.val,p.property.1,hp⟩
  have he := align z (blockAxis p) (blockAxis v) sq (Prod.ext rfl ep)
  obtain ⟨old,block⟩ := axisFaces S ei z p
  obtain ⟨old',block'⟩ := axisFaces B ej z v
  rw [block,block',eq] at he
  rw [old,old',el,wallEmbedding.injective he]

end Assembly

section Localize
variable {X : Type} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {P : Plots X} {Q : Plots Y}

/-- Plot tests on the summands are continuous and depend only on germs. -/
structure LocalPlots (P : Plots Y) : Prop where
  cont : ∀ {n} {s : Set (ModelData.Euclidean n)} {x : s} {f : s → Y},
    P s f x → ContinuousAt f x
  germ : ∀ {n} {s : Set (ModelData.Euclidean n)} {x : s} {f g : s → Y},
    f =ᶠ[𝓝 x] g → (P s f x ↔ P s g x)

theorem bodyLocal {n : ℕ} (W : Body.{u} n) : LocalPlots (charts W.smooth) :=
  ⟨fun h => h.1,fun e => ⟨fun h => CollarComparison.charts_congr h e,
    fun h => CollarComparison.charts_congr h e.symm⟩⟩

theorem blockLocal : LocalPlots (handlePlots 1 d) := by
  constructor
  · intro n s x f h
    obtain ⟨U,ho,hx,g,dg,eg⟩ := h
    have c : ContinuousAt (fun y : s => ((f y).1.val,(f y).2.val)) x :=
      ((dg.contDiffAt (ho.mem_nhds hx)).continuousAt.comp continuousAt_subtype_val).congr eg
    exact (IsInducing.subtypeVal.continuousAt_iff.mpr c.fst).prodMk_nhds
      (IsInducing.subtypeVal.continuousAt_iff.mpr c.snd)
  · intro n s x f g e
    constructor
    · rintro ⟨U,o,a,F,h,b⟩
      exact ⟨U,o,a,F,h,b.trans (e.fun_comp _)⟩
    · rintro ⟨U,o,a,F,h,b⟩
      exact ⟨U,o,a,F,h,b.trans (e.symm.fun_comp _)⟩

/-- Extend a change supported compactly inside an open product, retaining both
plot directions across the frontier. -/
theorem pushChange [T2Space Y] [CompactSpace Y] (q : LocalPlots Q)
    {j : X → Y} (hj : openProduct P Q j)
    (F : X ≃ₜ X) (p : Preserves P P F) {K : Set X} (hk : IsCompact K)
    (fix : EqOn F id Kᶜ) :
    ∃ G : Y ≃ₜ Y, Preserves Q Q G ∧ (∀ x, G (j x) = j (F x)) ∧
      EqOn G id (j '' K)ᶜ := by
  classical
  let e := Equiv.ofInjective j hj.1.injective
  let g := (show Equiv.Perm X from F.toEquiv).extendDomain e
  have eq (x) : g (j x) = j (F x) := (show Equiv.Perm X from F.toEquiv).extendDomain_apply_image e x
  have out : EqOn g id (j '' K)ᶜ := by
    intro y hy
    by_cases h : y ∈ range j
    · obtain ⟨x,rfl⟩ := h
      exact (eq x).trans (congrArg j (fix (fun h => hy ⟨x,h,rfl⟩)))
    exact (show Equiv.Perm X from F.toEquiv).extendDomain_apply_not_subtype e h
  have exterior (y) (hy : y ∉ range j) : g =ᶠ[𝓝 y] id :=
    ((hk.image hj.1.continuous).isClosed.isOpen_compl.eventually_mem
      (show y ∉ j '' K from fun h => hy (image_subset_range _ _ h))).mono fun _ h => out h
  have cg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases h : y ∈ range j
    · obtain ⟨x,rfl⟩ := h
      apply hj.1.continuousAt_iff.mp
      rw [show g ∘ j = j ∘ F from funext eq]
      exact (hj.1.continuous.comp F.continuous).continuousAt
    exact continuousAt_id.congr (exterior y h).symm
  let G := cg.homeoOfEquivCompactToT2
  refine ⟨G,?_,eq,out⟩
  intro y m s f x ex
  subst y
  by_cases cf : ContinuousAt f x
  · by_cases h : f x ∈ range j
    · obtain ⟨z,hz⟩ := h
      let : Nonempty X := ⟨z⟩
      let a := Function.invFun j ∘ f
      have ea : j ∘ a =ᶠ[𝓝 x] f := by
        filter_upwards [cf.eventually (hj.1.isOpen_range.eventually_mem ⟨z,hz⟩)] with w hw
        exact Function.invFun_eq hw
      have eb : j ∘ F ∘ a =ᶠ[𝓝 x] G ∘ f := by
        filter_upwards [ea] with w hw
        exact (eq (a w)).symm.trans (congrArg G hw)
      exact (q.germ ea).symm.trans ((hj.2 _ m s a x rfl).symm.trans
        ((p _ m s a x rfl).trans ((hj.2 _ m s (F ∘ a) x rfl).trans (q.germ eb))))
    exact (q.germ (show G ∘ f =ᶠ[𝓝 x] f from cf.eventually (exterior _ h))).symm
  exact iff_of_false (fun h => cf (q.cont h))
    (fun h => cf (G.isEmbedding.continuousAt_iff.mpr (q.cont h)))

open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restrict a smooth ambient change to a preserved coordinate locus. -/
theorem pullChange {e : X → E} (he : IsEmbedding e)
    (F : E ≃ₜ E) (df : ContDiff ℝ ∞ F) (dg : ContDiff ℝ ∞ F.symm)
    (h : ∀ z, F z ∈ range e ↔ z ∈ range e) :
    ∃ f : X ≃ₜ X, Preserves (ambient e) (ambient e) f ∧ ∀ x, e (f x) = F (e x) := by
  choose f ef using fun x => (h (e x)).mpr (mem_range_self _)
  choose g eg using fun x => (h (F.symm (e x))).mp
    (show F (F.symm (e x)) ∈ range e by rw [F.apply_symm_apply]; exact mem_range_self _)
  have cf : Continuous f := he.continuous_iff.mpr
    ((show e ∘ f = F ∘ e from funext ef).symm ▸ F.continuous.comp he.continuous)
  have cg : Continuous g := he.continuous_iff.mpr
    ((show e ∘ g = F.symm ∘ e from funext eg).symm ▸ F.symm.continuous.comp he.continuous)
  have gf (x) : g (f x) = x := he.injective (by rw [eg,ef,F.symm_apply_apply])
  have fg (x) : f (g x) = x := he.injective (by rw [ef,eg,F.apply_symm_apply])
  refine ⟨⟨⟨f,g,gf,fg⟩,cf,cg⟩,?_,ef⟩
  intro z n s a x _
  change ambient e s a x ↔ ambient e s (f ∘ a) x
  constructor
  · intro ha
    have hb := Radial.ambient_comp ha isOpen_univ (mem_univ _) df.contDiffOn
    rw [← show e ∘ f = F ∘ e from funext ef] at hb
    exact hb
  · intro ha
    have hb := Radial.ambient_comp ha isOpen_univ (mem_univ _) dg.contDiffOn
    rw [← show e ∘ g = F.symm ∘ e from funext eg] at hb
    change ambient e s (g ∘ f ∘ a) x at hb
    rwa [show g ∘ f ∘ a = a from funext fun y => gf (a y)] at hb

end Localize

theorem coordEmbedding {U : Set Plane} :
    IsEmbedding (coord : Patch d U → Space d) := by
  let e : (HandleData.Sphere 1 × HandleData.Sphere d) × U ≃ₜ
      HandleData.Sphere 1 × HandleData.Sphere d × U := Homeomorph.prodAssoc _ _ _
  exact (IsEmbedding.subtypeVal.prodMap
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)).comp e.isEmbedding

theorem uniformSquare {U : Set Plane} (hu : (0 : Plane) ∈ U)
    (P : Patch d U → Prop) (hp : ∀ z, ∀ᶠ x in 𝓝 (corePoint hu z), P x) :
    ∃ t : ℝ, 0 < t ∧ ∀ z (p : U), p.val ∈ square t → P (z,p) := by
  let : CompactSpace (HandleData.Sphere 1) := Radial.sphereCompact
  let : CompactSpace (HandleData.Sphere d) := Radial.sphereCompact
  have h : ∀ᶠ p : U in 𝓝 ⟨0,hu⟩, ∀ z ∈ (univ : Set (Rim 1 d)), P (z,p) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro z _
    exact continuous_swap.continuousAt.eventually (hp z)
  obtain ⟨t,ht,bt⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨t,ht,fun z p h => bt ?_ z (mem_univ z)⟩
  change dist p.val (0 : Plane) < t
  rw [dist_zero_right,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  exact h

section Deploy
open scoped ContDiff
variable {Y : Type u} [TopologicalSpace Y] {U V : Set Plane} {P : Plots Y}
  {C : Type*}

/-- Ambient extension problem on the target coordinate locus. -/
def Realizes (hu : (0 : Plane) ∈ U) (hv : (0 : Plane) ∈ V)
    (i : Patch d U → Y) (j : Patch d V → Y) (mark : Y → C) : Prop :=
  ∀ O : Set (Space d), IsOpen O → (∀ z, coord (corePoint hv z) ∈ O) →
    ∃ F : Space d ≃ₜ Space d, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm ∧
      EqOn F id Oᶜ ∧
      (∀ x, F x ∈ range (coord : Patch d V → Space d) ↔ x ∈ range (coord : Patch d V → Space d)) ∧
      (∀ x y : Patch d V, coord y = F (coord x) → mark (j y) = mark (j x)) ∧
      ∀ z, ∀ᶠ x in 𝓝 (corePoint hu z), ∃ y, i x = j y ∧ F (coord y) = coord x

theorem deploy [T2Space Y] [CompactSpace Y] (q : LocalPlots P)
    {hu : (0 : Plane) ∈ U} {hv : (0 : Plane) ∈ V}
    {i : Patch d U → Y} {j : Patch d V → Y} {mark : Y → C}
    (hj : openProduct (seamPlots 1 d V) P j)
    (H : Realizes hu hv i j mark)
    {A : Set Y} (ha : IsOpen A) (hA : ∀ z, j (corePoint hv z) ∈ A) :
    ∃ (G : Y ≃ₜ Y) (K : Set Y) (t : ℝ), Preserves P P G ∧
      IsCompact K ∧ K ⊆ A ∧ EqOn G id Kᶜ ∧ (∀ y, mark (G y) = mark y) ∧
      0 < t ∧ ∀ z (p : U) (v : V), p.val ∈ square t → p.val = v.val →
        G (i (z,p)) = j (z,v) := by
  let : LocallyCompactSpace (Patch d V) := hj.1.locallyCompactSpace
  obtain ⟨K,hk,sub,kA⟩ := exists_compact_between (coreCompact (d := d) hv)
    (ha.preimage hj.1.continuous) (by rintro _ ⟨z,rfl⟩; exact hA z)
  obtain ⟨O,ho,eo⟩ := (coordEmbedding (d := d) (U := V)).isInducing.isOpen_iff.mp
    (isOpen_interior (s := K))
  obtain ⟨F,dF,dG,fix,pr,m,eq⟩ := H O ho (fun z =>
    show corePoint hv z ∈ coord ⁻¹' O by rw [eo]; exact sub (mem_range_self z))
  obtain ⟨f,hf,ef⟩ := pullChange coordEmbedding F dF dG pr
  have hfix : EqOn f id Kᶜ := by
    intro x hx
    apply coordEmbedding.injective
    rw [ef]
    apply fix
    intro h
    have hx' : x ∈ coord ⁻¹' O := h
    rw [eo] at hx'
    exact hx (interior_subset hx')
  obtain ⟨G,hG,eG,out⟩ := pushChange q hj f hf hk hfix
  obtain ⟨t,ht,bt⟩ := uniformSquare hu
    (fun x => ∃ y, i x = j y ∧ F (coord y) = coord x) eq
  refine ⟨G,j '' K,t,hG,hk.image hj.1.continuous,image_subset_iff.mpr kA,out,?_,ht,?_⟩
  · intro y
    by_cases h : y ∈ range j
    · obtain ⟨x,rfl⟩ := h
      rw [eG]
      exact m _ _ (ef x)
    exact congrArg mark (out (fun hy => h (image_subset_range _ _ hy)))
  · intro z p v hp e
    obtain ⟨y,hy,ey⟩ := bt z p hp
    rw [hy,eG]
    exact congrArg j (coordEmbedding.injective ((ef y).trans
      (ey.trans (Prod.ext rfl (Prod.ext rfl e)))))

end Deploy

theorem originL {s : ℝ} (hs : 0 < s) : (0 : Plane) ∈ leftHalf s :=
  ⟨by simpa [square] using hs,le_rfl⟩

theorem originR {s : ℝ} (hs : 0 < s) : (0 : Plane) ∈ quadrant s :=
  ⟨by simpa [square] using hs,le_rfl,le_rfl⟩

section Reduction
variable {D : Cobordism A M} {N L : Closed.{u} d}
  {E : Cobordism A N} {C : Cobordism A L} {a : Framing M 1 d}
  (S : Step D.outgoing E.outgoing a) (B : Step D.outgoing C.outgoing a)

def BlockProblem : Prop :=
  let R := S.glue.rounding
  let T := B.glue.rounding
  Realizes (originR (R.pos.trans R.small)) (originR (T.pos.trans T.small))
    R.right T.right (fun x => x ∈ range wall)

def wallMark (b : Wall 1 d → D.W.X) (x : D.W.X) : Set (Wall 1 d) :=
  {z | b z = x}

def OldProblem (l : D.W.X ≃ₜ D.W.X) : Prop :=
  let R := S.glue.rounding
  let T := B.glue.rounding
  Realizes (originL (R.pos.trans R.small)) (originL (T.pos.trans T.small))
    (l ∘ R.left) T.left (wallMark (D := D) (D.outgoing.map ∘ a.a))

theorem deployBlock (H : BlockProblem S B) :
    ∃ (r : Handle 1 d ≃ₜ Handle 1 d) (t : ℝ),
      Preserves (handlePlots 1 d) (handlePlots 1 d) r ∧
      (∀ x, r x ∈ range wall ↔ x ∈ range wall) ∧
      (∀ z, ‖z.2.val‖ ≤ 1/2 → r (wall z) = wall z) ∧ 0 < t ∧ BlockAligned S B r t := by
  let : CompactSpace (Disk 1) := Radial.ballCompact
  let : CompactSpace (Disk d) := Radial.ballCompact
  let U := {z : Handle 1 d | 1/2 < ‖z.2.val‖}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_snd.subtype_val.norm
  let T := B.glue.rounding
  have h (z) : T.right (corePoint (originR (T.pos.trans T.small)) z) ∈ U := by
    rw [T.center _ rfl]
    change (1:ℝ)/2 < ‖z.2.val‖
    rw [z.2.property]
    norm_num
  obtain ⟨r,K,t,p,_,sub,out,m,ht,e⟩ := deploy (P := handlePlots 1 d) (i := S.glue.rounding.right) (j := T.right) (mark := fun x => x ∈ range wall) blockLocal T.rightProduct H ho h
  refine ⟨r,t,p,?_,?_,ht,e⟩
  · intro x
    exact (m x).to_iff
  · intro z hz
    apply out (x := wall z)
    intro h
    have hh := sub h
    change (1:ℝ)/2 < ‖z.2.val‖ at hh
    exact hz.not_gt hh

theorem oldCenter (z : Rim 1 d) :
    S.glue.rounding.left (corePoint (originL
      (S.glue.rounding.pos.trans S.glue.rounding.small)) z) =
        D.outgoing.map (a.a (rim z)) := by
  let R := S.glue.rounding
  apply S.glue.oldEmb.injective
  have h := (S.glue.meet _ (wall (rim z))).mpr ⟨rim z,rfl,rfl⟩
  have e := R.center (corePoint (originR (R.pos.trans R.small)) z) rfl
  exact (R.oldChart _).trans ((R.blockChart _).symm.trans
    ((congrArg S.glue.block e).trans h.symm))

theorem deployOld (l : D.W.X ≃ₜ D.W.X) (_hl : Relative D l)
    (H : OldProblem S B l) :
    ∃ (g : D.W.X ≃ₜ D.W.X) (t : ℝ), Relative D g ∧
      (∀ z, g (D.outgoing.map (a.a z)) = D.outgoing.map (a.a z)) ∧
      0 < t ∧ LeftAligned S B (l.trans g) t := by
  let : CompactSpace A.X := A.closed.1
  let : CompactSpace D.W.X := D.compact
  let : T2Space D.W.X := D.W.smooth.topologicalManifold.hausdorff
  have hc : Continuous D.incoming.map :=
    continuous_subtype_val.comp (continuous_iff_continuousAt.mpr fun x =>
      (D.incoming.embedding.1 x).1)
  have ho := (isCompact_range hc).isClosed.isOpen_compl
  let T := B.glue.rounding
  have h (z) : T.left (corePoint (originL (T.pos.trans T.small)) z) ∈
      (range D.incoming.map)ᶜ := by
    rw [show T.left _ = _ from oldCenter B z]
    rintro ⟨x,hx⟩
    exact disjoint_left.mp D.separate (mem_range_self x) ⟨a.a (rim z),Subtype.ext hx.symm⟩
  obtain ⟨g,K,t,p,hk,sub,out,m,ht,e⟩ := deploy (bodyLocal D.W) T.leftProduct H ho h
  refine ⟨g,t,⟨p,Kᶜ,hk.isClosed.isOpen_compl,fun _ hx h => sub h hx,out⟩,?_,ht,e⟩
  intro z
  have em := Set.ext_iff.mp (m (D.outgoing.map (a.a z))) z
  exact (em.mpr rfl).symm
end Reduction

theorem assemble
    (blocks : ∀ {d : ℕ}, 0 < d → ∀ {A M N L : Closed.{u} d}
      {D : Cobordism A M} {E : Cobordism A N} {C : Cobordism A L}
      {a : Framing M 1 d} (S : Step D.outgoing E.outgoing a)
      (B : Step D.outgoing C.outgoing a), BlockProblem S B)
    (old : ∀ {d : ℕ}, 0 < d → ∀ {A M N L : Closed.{u} d}
      {D : Cobordism A M} {E : Cobordism A N} {C : Cobordism A L}
      {a : Framing M 1 d} (S : Step D.outgoing E.outgoing a)
      (B : Step D.outgoing C.outgoing a)
      (i : Edge d S.glue.rounding.radius → Wall 1 d)
      (j : Edge d B.glue.rounding.radius → Wall 1 d),
      openProduct (edgeTests d S.glue.rounding.radius) (wallPlots 1 d) i →
      (∀ p, p.2.val = 0 → i p = rim p.1) →
      (∀ z v, S.glue.rounding.left (z,oldAxis v) = D.outgoing.map (a.a (i (z,v)))) →
      openProduct (edgeTests d B.glue.rounding.radius) (wallPlots 1 d) j →
      (∀ p, p.2.val = 0 → j p = rim p.1) →
      (∀ z v, B.glue.rounding.left (z,oldAxis v) = D.outgoing.map (a.a (j (z,v)))) →
      ∀ (l : D.W.X ≃ₜ D.W.X) (t : ℝ), Relative D l → 0 < t →
      EdgeAligned S B l t → OldProblem S B l) :
    alignRimPiecesType.{u} := by
  intro d hd A M N L D E C a S B _ _
  dsimp only
  intro i j hi ci ei hj cj ej
  obtain ⟨r,t,pr,hr,hf,ht,er⟩ := deployBlock S B (blocks hd S B)
  obtain ⟨φ,l,pφ,hl,el,eφ,edge⟩ := liftBlock S B (i := i) (j := j) ei ej pr hr hf er
  obtain ⟨g,s,hg,eg,hs,ex⟩ := deployOld S B l hl (old hd S B i j hi ci
    (fun z v => (axisFaces S (i := i) ei z v).1) hj cj
    (fun z v => (axisFaces B (i := j) ej z v).1) l t hl ht edge)
  obtain ⟨pl,U,ou,iu,eu⟩ := hl
  obtain ⟨pg,V,ov,iv,ev⟩ := hg
  have pos := lt_min (S.glue.rounding.pos.trans S.glue.rounding.small)
    (B.glue.rounding.pos.trans B.glue.rounding.small)
  refine ⟨φ,l.trans g,r,pφ,Preserves.comp (j := ⇑l) (l := ⇑g) pg pl,pr,?_,eφ,
    ⟨U ∩ V,ou.inter ov,subset_inter iu iv,?_⟩,min (min s t) _,lt_min (lt_min hs ht) pos,
    min_le_right _ _,?_,?_⟩
  · intro z
    exact (congrArg g (el z)).trans (eg (φ z))
  · intro x hx
    exact (congrArg g (eu hx.1)).trans (ev hx.2)
  · intro z p v hp e
    exact ex z p v ⟨(lt_min_iff.mp (lt_min_iff.mp hp.1).1).1,
      (lt_min_iff.mp (lt_min_iff.mp hp.2).1).1⟩ e
  · intro z p v hp e
    exact er z p v ⟨(lt_min_iff.mp (lt_min_iff.mp hp.1).1).2,
      (lt_min_iff.mp (lt_min_iff.mp hp.2).1).2⟩ e

section Path
open scoped ContDiff
variable {Y : Type u} {C : Type*} {U V : Set Plane}
  {hu : (0 : Plane) ∈ U} {hv : (0 : Plane) ∈ V}
  {i : Patch d U → Y} {j : Patch d V → Y} {mark : Y → C}

def seam (d : ℕ) : Set (Space d) :=
  range (fun z : Rim 1 d => (z.1.val,z.2.val,(0:Plane)))

lemma seamCompact : IsCompact (seam d) := by
  let : CompactSpace (HandleData.Sphere 1) := Radial.sphereCompact
  let : CompactSpace (HandleData.Sphere d) := Radial.sphereCompact
  exact isCompact_range (by fun_prop)

def traceMark (j : Patch d V → Y) (mark : Y → C) (x : Space d) : Set C :=
  {c | ∃ y, coord y = x ∧ mark (j y) = c}

lemma traceMark_coord (x : Patch d V) :
    traceMark j mark (coord x) = {mark (j x)} := by
  ext c
  constructor
  · rintro ⟨y,hy,h⟩
    obtain rfl := coordEmbedding.injective hy
    exact h.symm
  · rintro rfl
    exact ⟨x,rfl,rfl⟩

lemma traceMark_range (x : Space d) :
    (traceMark j mark x).Nonempty ↔ x ∈ range (coord : Patch d V → Space d) := by
  constructor
  · rintro ⟨_,y,h,_⟩
    exact ⟨y,h⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,y,rfl,rfl⟩

/-- The remaining local condition involves no global bijectivity or support requirements. -/
theorem realizesOfPath (H : ℝ → Space d → Space d)
    {W : Set (Space d)} (hw : IsOpen W) (kw : seam d ⊆ W)
    (hd : ContDiffOn ℝ ∞ (fun z : ℝ × Space d => H z.1 z.2) (univ ×ˢ W))
    (fix : ∀ a : unitInterval, EqOn (H a.val) id (seam d))
    (hm : ∀ a : unitInterval, ∀ x ∈ W, traceMark j mark (H a.val x) = traceMark j mark x)
    (hi : ∀ a : unitInterval, ∀ x ∈ seam d, Function.Injective (fderiv ℝ (H a.val) x))
    (start : ∀ z, ∀ᶠ x in 𝓝 (corePoint hu z), H 0 (coord x) = coord x)
    (finish : ∀ z, ∀ᶠ x in 𝓝 (corePoint hu z), ∃ y, j y = i x ∧ H 1 (coord x) = coord y) :
    Realizes hu hv i j mark := by
  intro O ho ko
  have sub : seam d ⊆ O := by rintro _ ⟨z,rfl⟩; exact ko z
  obtain ⟨F,dF,dG,m,out,e⟩ := (extendDeformation (traceMark j mark)
    seamCompact ho sub H hw kw hd fix hm hi).symm
  refine ⟨F,dF,dG,out,?_,?_,?_⟩
  · intro x
    rw [← traceMark_range (j := j) (mark := mark),m,traceMark_range]
  · intro x y h
    have q := m (coord x)
    rw [← h,traceMark_coord,traceMark_coord] at q
    exact singleton_injective q
  · intro z
    have k : coord (corePoint hu z) ∈ seam d := ⟨z,rfl⟩
    filter_upwards [start z,finish z,coordEmbedding.continuous.continuousAt.eventually
      (e _ k)] with x h0 h1 he
    obtain ⟨y,hy,h⟩ := h1
    exact ⟨y,hy.symm,(congrArg F h.symm).trans (he.trans h0)⟩

end Path

def sector (block : Bool) (s : ℝ) := if block then quadrant s else leftHalf s

lemma originSector (block : Bool) {s : ℝ} (hs : 0 < s) : (0 : Plane) ∈ sector block s := by
  cases block
  · exact originL hs
  · exact originR hs

def onEdge (p : Plane) := p.1 = 0 ∧ 0 ≤ p.2

def respects (block : Bool) (x y : Space d) : Prop :=
  (x.2.2.1 = 0 ↔ y.2.2.1 = 0) ∧
  if block then (x.2.2.2 = 0 ↔ y.2.2.2 = 0)
  else (onEdge x.2.2 ∨ onEdge y.2.2 → x = y)

lemma respects.symm {b : Bool} {x y : Space d} (h : respects b x y) : respects b y x := by
  refine ⟨h.1.symm,?_⟩
  cases b
  · exact fun he => (h.2 he.symm).symm
  · exact Iff.symm h.2

section Sectors
variable {s t : ℝ} {b : Bool} {Y : Type u} {C : Type*}

/-- The two ambient extensions only have to be mutually inverse on their sectors.
A condition on the ambient derivative off the locus would be unjustified. -/
def LocalInverse (b : Bool) (s t : ℝ) (hs : 0 < s) (F G : Space d → Space d) : Prop :=
  ∀ z, ∀ᶠ x in 𝓝 (corePoint (d := d) (originSector b hs) z),
    ∃ y : Patch d (sector b t), F (coord x) = coord y ∧ G (coord y) = coord x ∧
      respects b (coord x) (coord y)

def Invariant (b : Bool) (s : ℝ) (hs : 0 < s) (m : Patch d (sector b s) → C) :=
  ∃ W : Set (Patch d (sector b s)), IsOpen W ∧
    range (corePoint (originSector b hs)) ⊆ W ∧
    ∀ x ∈ W, ∀ y ∈ W, respects b (coord x) (coord y) → m x = m y

def Interpolation (d : ℕ) (C : Type*) : Prop :=
  ∀ (b : Bool) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (m : Patch d (sector b t) → C), Invariant b t ht m →
    ∀ (F G : Space d → Space d), ContDiff ℝ (⊤ : ℕ∞) F → ContDiff ℝ (⊤ : ℕ∞) G →
    EqOn F id (seam d) → EqOn G id (seam d) →
    LocalInverse b s t hs F G → LocalInverse b t s ht G F →
    ∃ (H : ℝ → Space d → Space d) (W : Set (Space d)), IsOpen W ∧ seam d ⊆ W ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × Space d => H z.1 z.2) (univ ×ˢ W) ∧
      (∀ a : unitInterval, EqOn (H a.val) id (seam d)) ∧
      (∀ a : unitInterval, ∀ x ∈ W, traceMark id m (H a.val x) = traceMark id m x) ∧
      (∀ a : unitInterval, ∀ x ∈ seam d, Function.Injective (fderiv ℝ (H a.val) x)) ∧
      ∀ z, ∀ᶠ x in 𝓝 (corePoint (d := d) (originSector b hs) z),
        H 0 (coord x) = coord x ∧ H 1 (coord x) = F (coord x)

variable [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {P : Plots Y} {i : Patch d (sector b s) → Y} {j : Patch d (sector b t) → Y}

omit [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] in
theorem inverseOnSector (hs : 0 < s) (ht : 0 < t)
    (hj : Function.Injective j) (h : ∀ z,
      i (corePoint (originSector b hs) z) = j (corePoint (originSector b ht) z))
    {F G : Space d → Space d} (df : Continuous F)
    {U : Set (Patch d (sector b s))} (ho : IsOpen U)
    (hu : range (corePoint (originSector b hs)) ⊆ U)
    (ef : ∀ x ∈ U, ∃ y, j y = i x ∧ F (coord x) = coord y)
    {V : Set (Patch d (sector b t))} (vo : IsOpen V)
    (hv : range (corePoint (originSector b ht)) ⊆ V)
    (eg : ∀ y ∈ V, ∃ x, i x = j y ∧ G (coord y) = coord x)
    (hi : Function.Injective i)
    (rel : ∀ z, ∀ᶠ p in 𝓝 (corePoint (originSector b hs) z,corePoint (originSector b ht) z),
      i p.1 = j p.2 → respects b (coord p.1) (coord p.2)) :
    EqOn F id (seam d) ∧ LocalInverse b s t hs F G := by
  have fc (z) : F (coord (corePoint (originSector b hs) z)) =
      coord (corePoint (originSector b ht) z) := by
    obtain ⟨y,hy,e⟩ := ef _ (hu (mem_range_self z))
    exact e.trans (congrArg coord (hj (hy.trans (h z))))
  refine ⟨?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact fc z
  intro z
  let x := corePoint (originSector b hs) z
  let y := corePoint (originSector b ht) z
  obtain ⟨A,ha,B,hb,sub⟩ := mem_nhds_prod_iff.mp (rel z)
  obtain ⟨D,hd,hdo,hdy⟩ := mem_nhds_iff.mp (inter_mem hb (vo.mem_nhds (hv (mem_range_self z))))
  obtain ⟨O,o,rfl⟩ := coordEmbedding.isInducing.isOpen_iff.mp hdo
  have ct : Tendsto (F ∘ coord) (𝓝 x) (𝓝 (coord y)) := by
    rw [← show F (coord x) = coord y from fc z]
    exact (df.comp coordEmbedding.continuous).continuousAt
  filter_upwards [ho.mem_nhds (hu (mem_range_self z)),ha,ct (o.mem_nhds hdy)] with p hp hA hO
  obtain ⟨q,hq,eq⟩ := ef p hp
  have hm : coord q ∈ O := eq ▸ (show F (coord p) ∈ O from hO)
  have hq' := hd (show q ∈ coord ⁻¹' O from hm)
  obtain ⟨w,hw,ew⟩ := eg q hq'.2
  exact ⟨q,eq,ew.trans (congrArg coord (hi (hw.trans hq))),
    sub (a := (p,q)) ⟨hA,hq'.1⟩ hq.symm⟩

theorem compareSectors (interp : Interpolation d C) (hs : 0 < s) (ht : 0 < t)
    {mark : Y → C}
    (hi : openProduct (seamPlots 1 d _) P i)
    (hj : openProduct (seamPlots 1 d _) P j)
    (inv : Invariant b t ht (mark ∘ j))
    (h : ∀ z, i (corePoint (originSector b hs) z) = j (corePoint (originSector b ht) z))
    (rel : ∀ z, ∀ᶠ p in 𝓝 (corePoint (originSector b hs) z,corePoint (originSector b ht) z),
      i p.1 = j p.2 → respects b (coord p.1) (coord p.2)) :
    Realizes (originSector b hs) (originSector b ht) i j mark := by
  obtain ⟨F,U,df,ho,hu,ef⟩ := chartChange _ _ hi hj h
  obtain ⟨G,V,dg,vo,hv,eg⟩ := chartChange (originSector b ht) (originSector b hs)
    hj hi (fun z => (h z).symm)
  obtain ⟨ff,lf⟩ := inverseOnSector hs ht hj.1.injective h df.continuous ho hu ef
    vo hv eg hi.1.injective rel
  obtain ⟨fg,lg⟩ := inverseOnSector ht hs hi.1.injective (fun z => (h z).symm)
    dg.continuous vo hv eg ho hu ef hj.1.injective (fun z =>
      (continuous_swap.continuousAt.eventually (rel z)).mono fun _ h e => (h e.symm).symm)
  obtain ⟨H,W,o,k,dh,fix,m,inj,endpts⟩ := interp b s t hs ht _ inv F G df dg ff fg lf lg
  apply realizesOfPath (j := j) (mark := mark) H o k dh fix m inj (fun z => (endpts z).mono fun _ e => e.1)
  intro z
  filter_upwards [endpts z,ho.eventually_mem (hu (mem_range_self z))] with x e hx
  obtain ⟨y,hy,ey⟩ := ef x hx
  exact ⟨y,hy,e.2.trans ey⟩
end Sectors

section Application
variable {D : Cobordism A M} {N L : Closed.{u} d}
  {E : Cobordism A N} {C : Cobordism A L} {a : Framing M 1 d}
  (S : Step D.outgoing E.outgoing a) (B : Step D.outgoing C.outgoing a)

theorem blockOfInterpolation (interp : Interpolation d Prop) : BlockProblem S B := by
  let : CompactSpace (Disk 1) := Radial.ballCompact
  let : CompactSpace (Disk d) := Radial.ballCompact
  let R := S.glue.rounding
  let T := B.glue.rounding
  apply compareSectors (b := true) (s := R.radius) (t := T.radius) (i := R.right)
    (j := T.right) (mark := fun x => x ∈ range wall) interp (R.pos.trans R.small)
    (T.pos.trans T.small) R.rightProduct T.rightProduct
  · refine ⟨univ,isOpen_univ,subset_univ _,?_⟩
    intro x _ y _ h
    exact propext ((T.rightWall x).trans (h.1.trans (T.rightWall y).symm))
  · intro z
    exact (R.center _ rfl).trans (T.center (corePoint (originR (T.pos.trans T.small)) z) rfl).symm
  · intro z
    filter_upwards with p e
    have eq : R.right p.1 = T.right p.2 := e
    exact ⟨(R.rightWall _).symm.trans ((iff_of_eq (congrArg (· ∈ range wall) eq)).trans
      (T.rightWall _)),(R.rightFree _).symm.trans
        ((iff_of_eq (congrArg (· ∈ freeFace 1 d) eq)).trans (T.rightFree _))⟩

theorem oldInvariant {j : Edge d B.glue.rounding.radius → Wall 1 d}
    (hj : openProduct (edgeTests d B.glue.rounding.radius) (wallPlots 1 d) j)
    (ej : ∀ z v, B.glue.rounding.left (z,oldAxis v) = D.outgoing.map (a.a (j (z,v)))) :
    Invariant false B.glue.rounding.radius
      (B.glue.rounding.pos.trans B.glue.rounding.small)
      (wallMark (D := D) (D.outgoing.map ∘ a.a) ∘ B.glue.rounding.left) := by
  let T := B.glue.rounding
  let b := D.outgoing.map ∘ a.a
  obtain ⟨O,ho,eo⟩ := B.glue.foot.2.2.1.isInducing.isOpen_iff.mp hj.1.isOpen_range
  refine ⟨T.left ⁻¹' O,ho.preimage T.leftProduct.1.continuous,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    let v : Ico (0:ℝ) T.radius := ⟨0,le_rfl,T.pos.trans T.small⟩
    change T.left (z,oldAxis v) ∈ O
    rw [show T.left (z,oldAxis v) = b (j (z,v)) from ej z v]
    exact show j (z,v) ∈ b ⁻¹' O by rw [show b ⁻¹' O = range j from eo]; exact mem_range_self _
  have ed (x : Patch d (leftHalf T.radius)) (hx : T.left x ∈ O)
      (w : Wall 1 d) (hw : b w = T.left x) : onEdge (coord x).2.2 := by
    have hm : w ∈ b ⁻¹' O := show b w ∈ O by rwa [hw]
    rw [show b ⁻¹' O = range j from eo] at hm
    obtain ⟨⟨z,v⟩,rfl⟩ := hm
    have e : (z,oldAxis v) = x := T.leftProduct.1.injective ((ej z v).trans hw)
    rw [← e]
    exact ⟨rfl,v.property.1⟩
  intro x hx y hy rel
  have he : onEdge (coord x).2.2 ∨ onEdge (coord y).2.2 → x = y :=
    fun h => coordEmbedding.injective (rel.2 h)
  ext w
  constructor
  · intro e
    rw [← he (Or.inl (ed x hx w e))]
    exact e
  · intro e
    rw [he (Or.inr (ed y hy w e))]
    exact e

theorem oldOfInterpolation (interp : Interpolation d (Set (Wall 1 d)))
    {j : Edge d B.glue.rounding.radius → Wall 1 d}
    (hj : openProduct (edgeTests d B.glue.rounding.radius) (wallPlots 1 d) j)
    (ej : ∀ z v, B.glue.rounding.left (z,oldAxis v) = D.outgoing.map (a.a (j (z,v))))
    (l : D.W.X ≃ₜ D.W.X) (t : ℝ) (hl : Relative D l) (ht : 0 < t)
    (edge : EdgeAligned S B l t) : OldProblem S B l := by
  let R := S.glue.rounding
  let T := B.glue.rounding
  let : CompactSpace D.W.X := D.compact
  let : T2Space D.W.X := D.W.smooth.topologicalManifold.hausdorff
  have ha := R.pos.trans R.small
  have hb := T.pos.trans T.small
  have op : openProduct (seamPlots 1 d _) (charts D.W.smooth) (l ∘ R.left) :=
    ⟨l.isOpenEmbedding.comp R.leftProduct.1,
      Preserves.comp (j := R.left) (l := ⇑l) hl.1 R.leftProduct.2⟩
  refine compareSectors (b := false) (s := R.radius) (t := T.radius)
    (i := l ∘ R.left) (j := T.left) interp ha hb op T.leftProduct
    (oldInvariant B hj ej) ?_ ?_
  · intro z
    exact edge z ⟨0,le_rfl,ha⟩ ⟨0,le_rfl,hb⟩ ht rfl
  intro z
  let X := Patch d (leftHalf R.radius)
  let Y := Patch d (leftHalf T.radius)
  let x : X := corePoint (originL ha) z
  let y : Y := corePoint (originL hb) z
  have nx : ∀ᶠ p : X × Y in 𝓝 (x,y), p.1.2.val.2 < min t T.radius :=
    (continuous_fst.snd.subtype_val.snd.continuousAt).eventually
      (gt_mem_nhds (show x.2.val.2 < min t T.radius from lt_min ht hb))
  have ny : ∀ᶠ p : X × Y in 𝓝 (x,y), p.2.2.val.2 < min t R.radius :=
    (continuous_snd.snd.subtype_val.snd.continuousAt).eventually
      (gt_mem_nhds (show y.2.val.2 < min t R.radius from lt_min ht ha))
  filter_upwards [nx,ny] with p hp hq e
  change l (R.left p.1) = T.left p.2 at e
  refine ⟨?_,?_⟩
  · have dl := (CollarLift.smooth_equiv (W := D.W) (e := l) hl.1).2 (R.left p.1)
    rw [e] at dl
    exact (R.leftFace p.1).symm.trans (dl.symm.trans (T.leftFace p.2))
  change onEdge p.1.2.val ∨ onEdge p.2.2.val → coord p.1 = coord p.2
  rintro (h|h)
  · let u : Ico (0:ℝ) R.radius :=
      ⟨p.1.2.val.2,h.2,(le_abs_self _).trans_lt p.1.2.property.1.2⟩
    let v : Ico (0:ℝ) T.radius := ⟨p.1.2.val.2,h.2,(lt_min_iff.mp hp).2⟩
    have a : (p.1.1,oldAxis u) = p.1 := Prod.ext rfl (Subtype.ext (Prod.ext h.1.symm rfl))
    have b := edge p.1.1 u v (lt_min_iff.mp hp).1 rfl
    rw [a,e] at b
    exact (congrArg coord a).symm.trans (congrArg coord (T.leftProduct.1.injective b).symm)
  · let u : Ico (0:ℝ) R.radius := ⟨p.2.2.val.2,h.2,(lt_min_iff.mp hq).2⟩
    let v : Ico (0:ℝ) T.radius :=
      ⟨p.2.2.val.2,h.2,(le_abs_self _).trans_lt p.2.2.property.1.2⟩
    have a : (p.2.1,oldAxis v) = p.2 := Prod.ext rfl (Subtype.ext (Prod.ext h.1.symm rfl))
    have b := edge p.2.1 u v (lt_min_iff.mp hq).1 rfl
    rw [a,← e] at b
    exact (congrArg coord (R.leftProduct.1.injective (l.injective b))).symm.trans
      (congrArg coord a)
end Application

theorem ofInterpolation
    (interp : ∀ d : ℕ, 0 < d → ∀ C : Type, Interpolation d C) :
    alignRimPiecesType.{u} := by
  apply assemble
  · intro d hd A M N L D E C a S B
    exact blockOfInterpolation S B (interp d hd Prop)
  intro d hd A M N L D E C a S B i j _ _ _ hj _ ej l t hl ht edge
  exact oldOfInterpolation S B (interp d hd _) hj ej l t hl ht edge

namespace Transverse
open scoped ContDiff
open Radial (normalizeV normalizeV_norm normalizeV_unit)

variable {b : Bool} {s t : ℝ} {F G : Space d → Space d}

def cone (b : Bool) (d : ℕ) : Set (Space d) :=
  if b then {x | x.2.2.1 ≤ 0 ∧ 0 ≤ x.2.2.2} else {x | 0 ≤ x.2.2.1}

def tip (z : Rim 1 d) : Space d := (z.1.val,z.2.val,0)

lemma tip_mem (z : Rim 1 d) : tip z ∈ cone b d := by cases b <;> simp [tip,cone]

lemma coneUnique (b : Bool) (d : ℕ) : UniqueDiffOn ℝ (cone b d) := by
  let u := fun x : Space d => x.2.2.1
  let v := fun x : Space d => x.2.2.2
  have cu : Continuous u := continuous_snd.snd.fst
  have cv : Continuous v := continuous_snd.snd.snd
  apply uniqueDiffOn_convex
  · intro x hx y hy a c ha hc _
    cases b
    · exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hc hy)
    exact ⟨add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx.1)
      (mul_nonpos_of_nonneg_of_nonpos hc hy.1),add_nonneg (mul_nonneg ha hx.2)
        (mul_nonneg hc hy.2)⟩
  · cases b
    · refine ⟨(0,0,1,0),mem_interior_iff_mem_nhds.mpr ?_⟩
      exact (cu.continuousAt.eventually (lt_mem_nhds zero_lt_one)).mono fun x hx => le_of_lt hx
    refine ⟨(0,0,-1,1),mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [(isOpen_lt cu continuous_const).eventually_mem
      (show u (0,0,-1,1) < 0 from neg_one_lt_zero),
      (isOpen_lt continuous_const cv).eventually_mem
      (show 0 < v (0,0,-1,1) from zero_lt_one)] with x hx hy
    exact ⟨le_of_lt hx,le_of_lt hy⟩

def proj (x : Space d) : Space d := (normalizeV x.1,normalizeV x.2.1,x.2.2)
def resetU (x : Space d) : Space d := (x.1,x.2.1,0,x.2.2.2)
def resetV (x : Space d) : Space d := (x.1,x.2.1,x.2.2.1,0)
def weight (t : ℝ) := t * Real.smoothTransition (2-t) * Real.smoothTransition (t+1)
lemma weight_unit (a : unitInterval) : weight a.val = a.val := by
  unfold weight
  rw [Real.smoothTransition.one_of_one_le (by linarith [a.property.2] : 1 ≤ 2 - a.val),
    Real.smoothTransition.one_of_one_le (by linarith [a.property.1] : 1 ≤ a.val + 1)]
  simp

def mix {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℝ) (x y : E) :=
  (1 - s) • x + s • y

/-- Subtract the value on each constrained coordinate hyperplane. On the
sector this leaves the transition unchanged. It also forces the corresponding
transverse component to vanish on the entire hyperplane. -/
def normal (b : Bool) (F : Space d → Space d) (x : Space d) : Plane :=
  ((F x).2.2.1 - (F (resetU x)).2.2.1,
    if b then (F x).2.2.2 - (F (resetV x)).2.2.2 else (F x).2.2.2)

/-- Keep both radial variables unchanged while interpolating the unit
directions. The time cutoff bounds the angular interpolation even outside
the interval on which we prescribe the deformation. -/
def path (b : Bool) (F : Space d → Space d) (s : ℝ) (x : Space d) : Space d :=
  let y := proj x
  let r := weight s
  (‖x.1‖ • normalizeV (mix r y.1 (F y).1),
   ‖x.2.1‖ • normalizeV (mix r y.2.1 (F y).2.1),
   mix r x.2.2 (normal b F y))

lemma proj_coord {U : Set Plane} (x : Patch d U) : proj (coord x) = coord x := by
  simp [proj,coord,normalizeV_unit x.1.1.property,normalizeV_unit x.1.2.property]

lemma mix_self {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) (x : E) :
    mix r x x = x := by rw [mix,← add_smul,sub_add_cancel,one_smul]

lemma path_zero (b : Bool) (F : Space d → Space d) (x : Space d) : path b F 0 x = x := by
  have h {k : ℕ} (a : V k) : ‖a‖ • normalizeV (normalizeV a) = a := by
    by_cases e : a = 0
    · simp [e]
    rw [normalizeV_unit (normalizeV_norm e),normalizeV,smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr e),one_smul]
  simp [path,weight,mix,proj,h]

lemma normal_zero (b : Bool) (ff : EqOn F id (seam d)) (x : Space d)
    (hx : x ∈ seam d) : normal b F x = 0 := by
  obtain ⟨z,rfl⟩ := hx
  have h : F (tip z) = tip z := ff (show tip z ∈ seam d from ⟨z,rfl⟩)
  change normal b F (tip z) = 0
  rw [normal,show resetU (tip z) = tip z from rfl,show resetV (tip z) = tip z from rfl,h]
  cases b <;> simp [tip]

lemma path_flat (b : Bool) (ff : EqOn F id (seam d)) (s : ℝ) (x : Space d)
    (h1 : x.1 ≠ 0) (h2 : x.2.1 ≠ 0) (h : x.2.2 = 0) : path b F s x = x := by
  have hy : proj x ∈ seam d := ⟨(⟨_,normalizeV_norm h1⟩,⟨_,normalizeV_norm h2⟩),
    Prod.ext rfl (Prod.ext rfl h.symm)⟩
  have e : F (proj x) = proj x := ff hy
  rw [path]
  simp only [normal_zero b ff _ hy,e,h,mix_self]
  simp only [proj,normalizeV_unit (normalizeV_norm h1),normalizeV_unit (normalizeV_norm h2)]
  simp only [normalizeV,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h1),
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr h2),one_smul]
  exact Prod.ext rfl (Prod.ext rfl h.symm)

lemma nonzero {k} (x : HandleData.Sphere k) : x.val ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [x.property]; norm_num)

def regular (F : Space d → Space d) (x : Space d) : Prop :=
  x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ ∀ r : ℝ,
    mix (weight r) (proj x).1 (F (proj x)).1 ≠ 0 ∧
    mix (weight r) (proj x).2.1 (F (proj x)).2.1 ≠ 0

lemma normSmooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : ℕ} {f : X → V k} {U : Set X} (hf : ContDiffOn ℝ ∞ f U)
    (h : ∀ x ∈ U, f x ≠ 0) : ContDiffOn ℝ ∞ (fun x => normalizeV (f x)) U :=
  ((hf.norm ℝ h).inv (fun x hx => norm_ne_zero_iff.mpr (h x hx))).smul hf

lemma pathSmooth (b : Bool) (df : ContDiff ℝ ∞ F) {W : Set (Space d)}
    (hw : ∀ x ∈ W, regular F x) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space d => path b F z.1 z.2) (univ ×ˢ W) := by
  let U : Set (ℝ × Space d) := univ ×ˢ W
  have h1 (z : ℝ × Space d) (hz : z ∈ U) : z.2.1 ≠ 0 := (hw _ hz.2).1
  have h2 (z : ℝ × Space d) (hz : z ∈ U) : z.2.2.1 ≠ 0 := (hw _ hz.2).2.1
  have c1 : ContDiffOn ℝ ∞ (fun z : ℝ × Space d => z.2.1) U := by fun_prop
  have c2 : ContDiffOn ℝ ∞ (fun z : ℝ × Space d => z.2.2.1) U := by fun_prop
  have cp : ContDiffOn ℝ ∞ (fun z : ℝ × Space d => proj z.2) U :=
    (normSmooth c1 h1).prodMk ((normSmooth c2 h2).prodMk (by fun_prop))
  have cw : ContDiff ℝ ∞ weight := by
    unfold weight
    exact (contDiff_id.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub contDiff_id))).mul
        (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))
  have cf := df.comp_contDiffOn cp
  have cu : ContDiff ℝ ∞ (resetU (d := d)) := by unfold resetU; fun_prop
  have cv : ContDiff ℝ ∞ (resetV (d := d)) := by unfold resetV; fun_prop
  have ct : ContDiffOn ℝ ∞ (fun z : ℝ × Space d => weight z.1) U :=
    (cw.comp contDiff_fst).contDiffOn
  have nt : ContDiffOn ℝ ∞ (fun z : ℝ × Space d => normal b F (proj z.2)) U := by
    refine (cf.snd.snd.fst.sub ((df.comp cu).comp_contDiffOn cp).snd.snd.fst).prodMk ?_
    cases b
    · exact cf.snd.snd.snd
    · exact cf.snd.snd.snd.sub ((df.comp cv).comp_contDiffOn cp).snd.snd.snd
  have nc : ContDiffOn ℝ ∞ (fun z : ℝ × Space d => 1 - weight z.1) U := contDiffOn_const.sub ct
  refine ((c1.norm ℝ h1).smul (normSmooth ((nc.smul cp.fst).add (ct.smul cf.fst))
    (fun z hz => ((hw _ hz.2).2.2 _).1))).prodMk ?_
  exact ((c2.norm ℝ h2).smul (normSmooth ((nc.smul cp.snd.fst).add (ct.smul cf.snd.fst))
    (fun z hz => ((hw _ hz.2).2.2 _).2))).prodMk
      ((nc.smul (show ContDiffOn ℝ ∞ (fun z : ℝ × Space d => z.2.2.2) U by fun_prop)).add
        (ct.smul nt))

lemma proj_tip (z : Rim 1 d) : proj (tip z) = tip z := by
  simp [proj,tip,normalizeV_unit z.1.property,normalizeV_unit z.2.property]

lemma projCont (z : Rim 1 d) : ContinuousAt proj (tip z) := by
  have h1 : (tip z).1 ≠ 0 := nonzero z.1
  have h2 : (tip z).2.1 ≠ 0 := nonzero z.2
  unfold proj Radial.normalizeV
  fun_prop (disch := simp [h1,h2])

lemma nearRegular (ff : EqOn F id (seam d)) (df : Continuous F) (z : Rim 1 d) :
    ∀ᶠ x in 𝓝 (tip z), regular F x := by
  have h1 : (tip z).1 ≠ 0 := nonzero z.1
  have h2 : (tip z).2.1 ≠ 0 := nonzero z.2
  have eq : F (tip z) = tip z := ff (show tip z ∈ seam d from ⟨z,rfl⟩)
  have near : ∀ᶠ x in 𝓝 (tip z), ∀ r ∈ Icc (-2:ℝ) 2,
      mix r (proj x).1 (F (proj x)).1 ≠ 0 ∧ mix r (proj x).2.1 (F (proj x)).2.1 ≠ 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro r _
    have cp : ContinuousAt (fun w : Space d × ℝ => proj w.1) (tip z,r) :=
      (projCont z).comp (f := Prod.fst) (x := (tip z,r)) continuousAt_fst
    have cf := df.continuousAt.comp cp
    have cr : ContinuousAt (Prod.snd : Space d × ℝ → ℝ) (tip z,r) := continuousAt_snd
    have h := ((continuousAt_const (y := (1:ℝ))).sub cr)
    exact ((((h.smul cp.fst).add (cr.smul cf.fst)).eventually_ne
        (by simpa [Function.comp_def,proj_tip,eq,← add_smul] using h1))).and
      (((h.smul cp.snd.fst).add (cr.smul cf.snd.fst)).eventually_ne
        (by simpa [Function.comp_def,proj_tip,eq,← add_smul] using h2))
  filter_upwards [near,continuousAt_fst.eventually_ne h1,
    continuousAt_snd.fst.eventually_ne h2] with x hx a c
  refine ⟨a,c,fun r => hx _ ?_⟩
  unfold weight
  by_cases l : r ≤ -1
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : r + 1 ≤ 0)]
    norm_num
  by_cases u : 2 ≤ r
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2-r ≤ 0)]
    norm_num
  have aux (x y : ℝ) (hx : x ∈ Icc (-2:ℝ) 2) (hy : 0 ≤ y) (hy' : y ≤ 1) :
      x*y ∈ Icc (-2:ℝ) 2 := by
    constructor <;> nlinarith [hx.1,hx.2]
  exact aux _ _ (aux _ _ ⟨by linarith,by linarith⟩ (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

lemma pathFix (b : Bool) (ff : EqOn F id (seam d)) (s : ℝ) (z : Rim 1 d) :
    path b F s (tip z) = tip z :=
  path_flat b ff s _ (nonzero z.1) (nonzero z.2) rfl

lemma pathDiff (b : Bool) (ff : EqOn F id (seam d)) (df : ContDiff ℝ ∞ F)
    (s : ℝ) (z : Rim 1 d) : ContDiffAt ℝ ∞ (path b F s) (tip z) := by
  let W := interior {x | regular F x}
  have hw : tip z ∈ W := mem_interior_iff_mem_nhds.mpr (nearRegular ff df.continuous z)
  exact ((pathSmooth b df (W := W) (fun x hx =>
    (show W ⊆ {x | regular F x} from interior_subset) hx)).comp
      (contDiffOn_const.prodMk contDiffOn_id) (show MapsTo (fun x => (s,x)) W (univ ×ˢ W)
        from fun _ hx => ⟨mem_univ _,hx⟩)).contDiffAt (isOpen_interior.mem_nhds hw)

lemma inRange (hs : 0 < s) (z : Rim 1 d) :
    ∀ᶠ x in 𝓝 (tip z), x ∈ cone b d → proj x ∈ range (coord : Patch d (sector b s) → _) := by
  have ho : IsOpen (square s) := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  have ex : (tip z).2.2 ∈ square s := (originL hs).1
  filter_upwards [(continuous_snd.snd.continuousAt).eventually (ho.eventually_mem ex),
    continuousAt_fst.eventually_ne (show (tip z).1 ≠ 0 from nonzero z.1),
    continuousAt_snd.fst.eventually_ne (show (tip z).2.1 ≠ 0 from nonzero z.2)]
      with x hx h1 h2 hc
  have h : x.2.2 ∈ sector b s := by
    cases b
    · exact ⟨hx,hc⟩
    · exact ⟨hx,hc⟩
  exact ⟨((⟨_,normalizeV_norm h1⟩,⟨_,normalizeV_norm h2⟩),⟨_,h⟩),rfl⟩

lemma projected {hs : 0 < s} (loc : LocalInverse b s t hs F G) (z : Rim 1 d) :
    ∀ᶠ x in 𝓝 (tip z), x ∈ cone b d →
      (∃ y : Patch d (sector b t), F (proj x) = coord y) ∧
      G (F (proj x)) = proj x ∧ respects b (proj x) (F (proj x)) := by
  obtain ⟨A,sub,ha,hz⟩ := mem_nhds_iff.mp (loc z)
  obtain ⟨O,ho,rfl⟩ := coordEmbedding.isInducing.isOpen_iff.mp ha
  have hm : proj (tip z) ∈ O := by rw [proj_tip]; exact hz
  filter_upwards [inRange (b := b) hs z,(projCont z).eventually (ho.eventually_mem hm)]
    with x hx hy hc
  obtain ⟨p,hp⟩ := hx hc
  obtain ⟨y,ey,eg,rel⟩ := sub (show p ∈ coord ⁻¹' O from
    show coord p ∈ O by rwa [hp])
  rw [← hp,ey]
  exact ⟨⟨y,rfl⟩,eg,rel⟩

lemma path_finish {hs : 0 < s} (loc : LocalInverse b s t hs F G) (z : Rim 1 d) :
    ∀ᶠ x in 𝓝 (tip z), x ∈ cone b d →
      path b F 1 x = (‖x.1‖ • (F (proj x)).1, ‖x.2.1‖ • (F (proj x)).2.1,
        (F (proj x)).2.2) ∧ F (proj x) ∈ range (coord : Patch d (sector b t) → _) ∧
      G (F (proj x)) = proj x ∧ respects b (proj x) (F (proj x)) := by
  have cu : Tendsto resetU (𝓝 (tip z)) (𝓝 (tip z)) :=
    (show Continuous (resetU (d := d)) by unfold resetU; fun_prop).continuousAt
  have cv : Tendsto resetV (𝓝 (tip z)) (𝓝 (tip z)) :=
    (show Continuous (resetV (d := d)) by unfold resetV; fun_prop).continuousAt
  filter_upwards [projected loc z,cu.eventually (projected loc z),cv.eventually (projected loc z)]
    with x h hu hv hc
  obtain ⟨⟨y,ey⟩,eg,rel⟩ := h hc
  have hu' : resetU x ∈ cone b d := by
    cases b
    · exact le_refl (0:ℝ)
    · exact ⟨le_rfl,hc.2⟩
  have hv' : resetV x ∈ cone b d := by
    cases b
    · exact hc
    · exact ⟨hc.1,le_rfl⟩
  have u0 : (F (resetU (proj x))).2.2.1 = 0 := (hu hu').2.2.1.mp rfl
  have n : normal b F (proj x) = (F (proj x)).2.2 := by
    refine Prod.ext ?_ ?_
    · simp [normal,u0]
    cases b
    · rfl
    have v0 : (F (resetV (proj x))).2.2.2 = 0 := Iff.mp (hv hv').2.2.2 rfl
    simp [normal,v0]
  refine ⟨?_,⟨y,ey.symm⟩,eg,rel⟩
  have w1 : weight 1 = 1 := weight_unit 1
  simp only [path,w1,n,ey,mix,sub_self,zero_smul,one_smul,zero_add]
  simp [coord,normalizeV_unit y.1.1.property,normalizeV_unit y.1.2.property]

lemma thick_coord (a : V 1) (b : V d) (ha : a ≠ 0) (hb : b ≠ 0)
    {U : Set Plane} (y : Patch d U) :
    let v : Space d := (‖a‖ • (coord y).1,‖b‖ • (coord y).2.1,(coord y).2.2)
    ‖v.1‖ = ‖a‖ ∧ ‖v.2.1‖ = ‖b‖ ∧ proj v = coord y := by
  have aux {k : ℕ} (x : V k) (hx : x ≠ 0) (z : HandleData.Sphere k) :
      ‖‖x‖ • z.val‖ = ‖x‖ ∧ normalizeV (‖x‖ • z.val) = z.val := by
    have e : ‖‖x‖ • z.val‖ = ‖x‖ := by simp [norm_smul,z.property]
    exact ⟨e,by rw [normalizeV,e,smul_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]⟩
  exact ⟨(aux a ha _).1,(aux b hb _).1,Prod.ext (aux a ha _).2 (Prod.ext (aux b hb _).2 rfl)⟩

lemma path_inverse {hs : 0 < s} {ht : 0 < t}
    (ff : EqOn F id (seam d)) (df : ContDiff ℝ ∞ F)
    (lf : LocalInverse b s t hs F G) (lg : LocalInverse b t s ht G F)
    (z : Rim 1 d) :
    path b G 1 ∘ path b F 1 =ᶠ[𝓝[cone b d] (tip z)] id := by
  have cf := (pathDiff b ff df 1 z).continuousAt.tendsto
  rw [pathFix b ff] at cf
  have near : ∀ᶠ x in 𝓝 (tip z), x ∈ cone b d →
      path b G 1 (path b F 1 x) = x := by
    filter_upwards [path_finish lf z,cf.eventually (path_finish lg z),
      nearRegular ff df.continuous z] with x hx hy reg hc
    obtain ⟨e,⟨y,ey⟩,back,_⟩ := hx hc
    have h : path b F 1 x ∈ cone b d := by
      rw [e,← ey]
      cases b
      · exact y.2.property.2
      · exact y.2.property.2
    have a := (hy h).1
    rw [e,← ey] at a
    obtain ⟨n,m,q⟩ := thick_coord x.1 x.2.1 reg.1 reg.2.1 y
    rw [n,m,q,ey,back] at a
    rw [e,a]
    simp [proj,normalizeV,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr reg.1),
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr reg.2.1)]
  exact (near.filter_mono nhdsWithin_le_nhds).mp (by
    filter_upwards [self_mem_nhdsWithin] with x hx he
    exact he hx)

/-- The thickened transition has a smooth left inverse on a convex cone
with interior. This determines the differential even at the vertex. -/
lemma path_bijective {hs : 0 < s} {ht : 0 < t}
    (ff : EqOn F id (seam d)) (df : ContDiff ℝ ∞ F)
    (fg : EqOn G id (seam d)) (dg : ContDiff ℝ ∞ G)
    (lf : LocalInverse b s t hs F G) (lg : LocalInverse b t s ht G F)
    (z : Rim 1 d) :
    Function.Bijective (fderiv ℝ (path b F 1) (tip z)) := by
  have h := ((pathDiff b ff df 1 z).differentiableAt (by simp)).hasFDerivAt
  have k := ((pathDiff b fg dg 1 z).differentiableAt (by simp)).hasFDerivAt
  have e := pathFix b ff 1 z
  have hk : HasFDerivAt (path b G 1) (fderiv ℝ (path b G 1) (tip z))
      (path b F 1 (tip z)) := by rwa [e]
  have eq := path_inverse ff df lf lg z
  have ed := coneUnique b d _ (tip_mem z) |>.eq (hk.comp (tip z) h).hasFDerivWithinAt
    ((hasFDerivAt_id (𝕜 := ℝ) (tip z)).hasFDerivWithinAt.congr_of_eventuallyEq eq
      (eq.eq_of_nhdsWithin (tip_mem z)))
  have hi : Function.Injective (fderiv ℝ (path b F 1) (tip z)) :=
    Function.LeftInverse.injective (g := fderiv ℝ (path b G 1) (tip z))
      (fun x => DFunLike.congr_fun ed x)
  exact ⟨hi,(LinearMap.injective_iff_surjective (f :=
    (fderiv ℝ (path b F 1) (tip z)).toLinearMap)).mp hi⟩

section RealLine
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {D : E →L[ℝ] ℝ} {x : E}

lemma along (h : HasFDerivAt f D x) (v : E) :
    HasDerivAt (fun r : ℝ => f (x + r • v)) (D v) 0 := by
  have hd : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have k : HasFDerivAt f D (x + (0:ℝ) • v) := by simpa
  exact k.comp_hasDerivAt _ hd

lemma vanishing (h : HasFDerivAt f D x) (v : E)
    (h0 : ∀ᶠ r : ℝ in 𝓝 (0:ℝ), f (x + r • v) = 0) : D v = 0 :=
  (along h v).unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq h0)

lemma nonnegRay (h : HasFDerivAt f D x) (v : E) (fx : f x = 0)
    (pos : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 ≤ f (x + r • v)) : 0 ≤ D v := by
  have lim := hasDerivWithinAt_iff_tendsto_slope.mp
    ((along h v).hasDerivWithinAt (s := Ici 0))
  rw [Ici_sdiff_left] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin,pos] with r hr hp
  simpa [slope_def_field,fx] using div_nonneg hp (le_of_lt hr)

/-- Compare the function to its value on the coordinate hyperplane using
strict differentiability, with both evaluation points moving. -/
lemma lineSign (h : HasStrictFDerivAt f D x) {v : E} (hv : ‖v‖ = 1)
    (p : E → ℝ) (cp : Continuous p) (px : p x = 0) (pd : 0 < D v) :
    ∀ᶠ y in 𝓝 x, f (y - p y • v) = 0 → ∃ a : ℝ, 0 < a ∧ f y = a * p y := by
  have ht : Tendsto (fun y => (y,y - p y • v)) (𝓝 x) (𝓝 (x,x)) := by
    have c : Continuous (fun y => (y,y - p y • v)) := by fun_prop
    simpa [px] using c.continuousAt (x := x) |>.tendsto
  filter_upwards [ht.eventually (h.isLittleO.def (half_pos pd))] with y hy hz
  change ‖f y - f (y - p y • v) - D (y - (y - p y • v))‖ ≤
    D v / 2 * ‖y - (y - p y • v)‖ at hy
  rw [hz,sub_zero,sub_sub_cancel,map_smul,smul_eq_mul,Real.norm_eq_abs,
    norm_smul,hv,mul_one,Real.norm_eq_abs] at hy
  have e := abs_le.mp hy
  rcases lt_trichotomy (p y) 0 with hn|he|hp
  · rw [abs_of_neg hn] at e
    exact ⟨_,div_pos_of_neg_of_neg (show f y < 0 by nlinarith) hn, (div_mul_cancel₀ _ hn.ne).symm⟩
  · rw [he,zero_smul,sub_zero] at hz
    exact ⟨1,one_pos,by rw [hz,he,mul_zero]⟩
  · rw [abs_of_pos hp] at e
    exact ⟨_,div_pos (show 0 < f y by nlinarith) hp, (div_mul_cancel₀ _ hp.ne').symm⟩
end RealLine

def eu (d : ℕ) : Space d := (0,0,1,0)
def ev (d : ℕ) : Space d := (0,0,0,1)

lemma firstZero (b : Bool) (F : Space d → Space d) (x : Space d)
    (hx : x.2.2.1 = 0) : (path b F 1 x).2.2.1 = 0 := by
  have h : resetU (proj x) = proj x := Prod.ext rfl (Prod.ext rfl (Prod.ext hx.symm rfl))
  simp [path,mix,normal,h,hx]

lemma secondZero (F : Space d → Space d) (x : Space d)
    (hx : x.2.2.2 = 0) : (path true F 1 x).2.2.2 = 0 := by
  have h : resetV (proj x) = proj x := Prod.ext rfl (Prod.ext rfl (Prod.ext rfl hx.symm))
  simp [path,mix,normal,h,hx]

lemma firstD (z : Rim 1 d) {D : Space d →L[ℝ] Space d}
    (h : HasFDerivAt (path b F 1) D (tip z)) (v : Space d) :
    (D v).2.2.1 = v.2.2.1 * (D (eu d)).2.2.1 := by
  have e := vanishing h.snd.snd.fst (v - v.2.2.1 • eu d)
    (Eventually.of_forall fun r => firstZero _ _ _ (by simp [tip,eu]))
  change (D (v - v.2.2.1 • eu d)).2.2.1 = 0 at e
  simpa [map_sub,map_smul,sub_eq_zero] using e

lemma secondD (z : Rim 1 d) {D : Space d →L[ℝ] Space d}
    (h : HasFDerivAt (path true F 1) D (tip z)) (v : Space d) :
    (D v).2.2.2 = v.2.2.2 * (D (ev d)).2.2.2 := by
  have e := vanishing h.snd.snd.snd (v - v.2.2.2 • ev d)
    (Eventually.of_forall fun r => secondZero _ _ (by simp [tip,ev]))
  change (D (v - v.2.2.2 • ev d)).2.2.2 = 0 at e
  simpa [map_sub,map_smul,sub_eq_zero] using e

lemma flatD (z : Rim 1 d) {a : ℝ} {D : Space d →L[ℝ] Space d}
    (ff : EqOn F id (seam d)) (h : HasFDerivAt (path b F a) D (tip z))
    (v : Space d) (hv : v.2.2 = 0) : D v = v := by
  let c := fun r : ℝ => tip z + r • v
  have hc : HasDerivAt c v 0 := by
    simpa [c] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (tip z)
  have ct : Tendsto c (𝓝 0) (𝓝 (tip z)) := by simpa [c] using hc.continuousAt.tendsto
  have h' : HasFDerivAt (path b F a) D (c 0) := by simpa [c]
  apply (h'.comp_hasDerivAt 0 hc).unique
  apply hc.congr_of_eventuallyEq
  filter_upwards [ct.eventually (continuousAt_fst.eventually_ne
    (show (tip z).1 ≠ 0 from nonzero z.1)),ct.eventually (continuousAt_snd.fst.eventually_ne
    (show (tip z).2.1 ≠ 0 from nonzero z.2))] with r h1 h2
  exact path_flat _ ff _ _ h1 h2 (by simp [c,tip,hv])

lemma lowerD (z : Rim 1 d) {D : Space d →L[ℝ] Space d}
    (ff : EqOn F id (seam d)) (h : HasFDerivAt (path b F 1) D (tip z))
    (v : Space d) (hv : v.2.2.1 = 0) : (D v).2.2.2 = v.2.2.2 * (D (ev d)).2.2.2 := by
  have e := flatD z ff h (v - v.2.2.2 • ev d) (by ext <;> simp [ev,hv])
  rw [map_sub,map_smul] at e
  simpa [map_sub,map_smul,ev,sub_eq_zero] using congrArg (fun w => w.2.2.2) e

lemma rayNear (z : Rim 1 d) (v : Space d) :
    Tendsto (fun r : ℝ => tip z + r • v) (𝓝[>] 0) (𝓝 (tip z)) := by
  have c : Continuous (fun r : ℝ => tip z + r • v) := by fun_prop
  exact (by simpa using c.continuousAt (x := 0) |>.tendsto :
    Tendsto _ (𝓝 (0:ℝ)) (𝓝 (tip z))).mono_left nhdsWithin_le_nhds

lemma firstPositive {hs : 0 < s} (z : Rim 1 d) {D : Space d →L[ℝ] Space d}
    (ff : EqOn F id (seam d)) (h : HasFDerivAt (path b F 1) D (tip z))
    (sur : Function.Surjective D) (lf : LocalInverse b s t hs F G) :
    0 < (D (eu d)).2.2.1 := by
  obtain ⟨v,hv⟩ := sur (eu d)
  have e := firstD z h v
  rw [hv] at e
  have hn : (D (eu d)).2.2.1 ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at e
    exact one_ne_zero e
  apply lt_of_le_of_ne _ hn.symm
  have hz : (path b F 1 (tip z)).2.2.1 = 0 := by rw [pathFix b ff]; rfl
  cases b
  · apply nonnegRay h.snd.snd.fst (eu d) hz
    filter_upwards [(rayNear z (eu d)).eventually (path_finish lf z),
      self_mem_nhdsWithin] with r hr pr
    obtain ⟨eq,⟨y,ey⟩,_⟩ := hr (show tip z + r • eu d ∈ cone false d by
      simpa [tip,eu,cone] using (show 0 ≤ r from le_of_lt pr))
    rw [eq,← ey]
    exact y.2.property.2
  · have pos : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ),
        0 ≤ -(path true F 1 (tip z + r • -eu d)).2.2.1 := by
      filter_upwards [(rayNear z (-eu d)).eventually (path_finish lf z),
        self_mem_nhdsWithin] with r hr pr
      obtain ⟨eq,⟨y,ey⟩,_⟩ := hr (show tip z + r • -eu d ∈ cone true d by
        simpa [tip,eu,cone] using (show 0 ≤ r from le_of_lt pr))
      rw [eq,← ey]
      exact neg_nonneg.mpr y.2.property.2.1
    have n := nonnegRay h.snd.snd.fst.neg (-eu d) (by exact neg_eq_zero.mpr hz) pos
    change 0 ≤ -(D (-eu d)).2.2.1 at n
    simpa using n

lemma secondPositive {hs : 0 < s} (z : Rim 1 d) {D : Space d →L[ℝ] Space d}
    (ff : EqOn F id (seam d)) (h : HasFDerivAt (path b F 1) D (tip z))
    (sur : Function.Surjective D) (lf : LocalInverse b s t hs F G) :
    0 < (D (ev d)).2.2.2 := by
  obtain ⟨v,hv⟩ := sur (ev d)
  have hu : v.2.2.1 = 0 := by
    have e := firstD z h v
    rw [hv] at e
    exact (mul_eq_zero.mp e.symm).resolve_right (firstPositive z ff h sur lf).ne'
  have e := lowerD z ff h v hu
  rw [hv] at e
  have hn : (D (ev d)).2.2.2 ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at e
    exact one_ne_zero e
  apply lt_of_le_of_ne _ hn.symm
  have hz : (path b F 1 (tip z)).2.2.2 = 0 := by rw [pathFix b ff]; rfl
  apply nonnegRay h.snd.snd.snd (ev d) hz
  filter_upwards [(rayNear z (ev d)).eventually (path_finish lf z),
    self_mem_nhdsWithin] with r hr pr
  have h0 : 0 ≤ r := le_of_lt pr
  obtain ⟨eq,⟨y,ey⟩,_,rel⟩ := hr (show tip z + r • ev d ∈ cone b d by
    cases b <;> simp [tip,ev,cone,h0])
  change 0 ≤ (path b F 1 _).2.2.2
  rw [eq]
  cases b
  · have he : onEdge (proj (tip z + r • ev d)).2.2 := by simp [proj,tip,ev,onEdge,h0]
    rw [← show proj _ = F (proj (tip z + r • ev d)) from rel.2 (Or.inl he)]
    exact he.2
  · rw [← ey]
    exact y.2.property.2.2

lemma path_plane (a : unitInterval) (b : Bool) (F : Space d → Space d) (x : Space d) :
    (path b F a.val x).2.2 = mix a.val x.2.2 (path b F 1 x).2.2 := by
  have h : weight 1 = 1 := weight_unit 1
  simp [path,weight_unit,h,mix]

lemma mixD (a : unitInterval) (z : Rim 1 d)
    {D L : Space d →L[ℝ] Space d}
    (h : HasFDerivAt (path b F 1) D (tip z))
    (k : HasFDerivAt (path b F a.val) L (tip z)) (v : Space d) :
    (L v).2.2 = mix a.val v.2.2 (D v).2.2 := by
  have hi := (hasFDerivAt_id (𝕜 := ℝ) (tip z)).snd.snd
  have e := (hi.const_smul (1-a.val)).add (h.snd.snd.const_smul a.val)
  have eq := k.snd.snd.unique (e.congr_of_eventuallyEq
    (Eventually.of_forall (path_plane a b F)))
  exact DFunLike.congr_fun eq v

lemma mix_pos (a : unitInterval) {c : ℝ} (hc : 0 < c) :
    0 < (1-a.val) + a.val*c := by
  rcases a.property.1.eq_or_lt with h|h
  · rw [← h]; norm_num
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr a.property.2) (mul_pos h hc)

lemma mix_vanish (a : unitInterval) {u c : ℝ} (hc : 0 < c)
    (h : (1-a.val)*u + a.val*(u*c) = 0) : u = 0 :=
  (mul_eq_zero.mp (show u * ((1-a.val) + a.val*c) = 0 by linarith)).resolve_right
    (mix_pos a hc).ne'

/-- Triangular transverse differential and the identity on tangential
directions give injectivity throughout the interpolation. -/
lemma all_injective {hs : 0 < s} {ht : 0 < t}
    (ff : EqOn F id (seam d)) (df : ContDiff ℝ ∞ F)
    (fg : EqOn G id (seam d)) (dg : ContDiff ℝ ∞ G)
    (lf : LocalInverse b s t hs F G) (lg : LocalInverse b t s ht G F)
    (z : Rim 1 d) (a : unitInterval) :
    Function.Injective (fderiv ℝ (path b F a.val) (tip z)) := by
  have h := ((pathDiff b ff df 1 z).differentiableAt (by simp)).hasFDerivAt
  have k := ((pathDiff b ff df a.val z).differentiableAt (by simp)).hasFDerivAt
  have sur := (path_bijective ff df fg dg lf lg z).2
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have e := mixD a z h k v
  rw [hv] at e
  have u := congrArg Prod.fst e.symm
  have w := congrArg Prod.snd e.symm
  simp only [mix,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Prod.fst_zero,Prod.snd_zero,firstD z h v] at u w
  have hu := mix_vanish a (firstPositive z ff h sur lf) u
  rw [lowerD z ff h v hu] at w
  have hw := mix_vanish a (secondPositive z ff h sur lf) w
  exact (flatD z ff k v (Prod.ext hu hw)).symm.trans hv


lemma lineMix (a : unitInterval) {x y : ℝ} (h : ∃ c : ℝ, 0 < c ∧ y = c*x) :
    ∃ c : ℝ, 0 < c ∧ (1-a.val)*x + a.val*y = c*x := by
  obtain ⟨c,hc,rfl⟩ := h
  exact ⟨_,mix_pos a hc,by ring⟩

lemma factors {hs : 0 < s} {ht : 0 < t}
    (ff : EqOn F id (seam d)) (df : ContDiff ℝ ∞ F)
    (fg : EqOn G id (seam d)) (dg : ContDiff ℝ ∞ G)
    (lf : LocalInverse b s t hs F G) (lg : LocalInverse b t s ht G F)
    (z : Rim 1 d) :
    ∀ᶠ x in 𝓝 (tip z), ∀ a : unitInterval,
      (∃ c : ℝ, 0 < c ∧ (path b F a.val x).2.2.1 = c*x.2.2.1) ∧
      (b = true ∨ x.2.2.1 = 0 →
        ∃ c : ℝ, 0 < c ∧ (path b F a.val x).2.2.2 = c*x.2.2.2) := by
  have h := (pathDiff b ff df 1 z).hasStrictFDerivAt (by simp)
  have sur := (path_bijective ff df fg dg lf lg z).2
  have e := lineSign h.snd.snd.fst (v := eu d) (by simp [eu,Prod.norm_def])
    (fun x => x.2.2.1) (by fun_prop) rfl (firstPositive z ff h.hasFDerivAt sur lf)
  have f := lineSign h.snd.snd.snd (v := ev d) (by simp [ev,Prod.norm_def])
    (fun x => x.2.2.2) (by fun_prop) rfl (secondPositive z ff h.hasFDerivAt sur lf)
  filter_upwards [e,f,nearRegular ff df.continuous z] with x ex fx reg
  intro a
  rw [path_plane]
  refine ⟨lineMix a (ex (firstZero _ _ _ (by simp [eu]))),?_⟩
  intro he
  apply lineMix a
  apply fx
  rcases he with rfl|hu
  · exact secondZero _ _ (by simp [ev])
  · have h0 : (x - x.2.2.2 • ev d).2.2 = 0 := by ext <;> simp [ev,hu]
    rw [path_flat _ ff _ _ (by simpa [ev] using reg.1) (by simpa [ev] using reg.2.1) h0,h0]
    rfl

lemma path_norms (b : Bool) {x : Space d} (r : regular F x) (a : ℝ) :
    ‖(path b F a x).1‖ = ‖x.1‖ ∧ ‖(path b F a x).2.1‖ = ‖x.2.1‖ := by
  simp [path,norm_smul,normalizeV_norm (r.2.2 a).1,normalizeV_norm (r.2.2 a).2]

lemma edgeFixed {hs : 0 < s} (lf : LocalInverse false s t hs F G) (z : Rim 1 d) :
    ∀ᶠ x in 𝓝 (tip z), onEdge x.2.2 → ∀ a : ℝ, path false F a x = x := by
  filter_upwards [projected lf z,continuousAt_fst.eventually_ne
    (show (tip z).1 ≠ 0 from nonzero z.1),continuousAt_snd.fst.eventually_ne
    (show (tip z).2.1 ≠ 0 from nonzero z.2)] with x hx h1 h2 he a
  have hc : x ∈ cone false d := he.1.ge
  have e : F (proj x) = proj x := ((hx hc).2.2.2 (Or.inl he)).symm
  have h : resetU (proj x) = proj x := Prod.ext rfl (Prod.ext rfl (Prod.ext he.1.symm rfl))
  have n : normal false F (proj x) = x.2.2 := by
    rw [normal,h,e]
    exact Prod.ext ((sub_self _).trans he.1.symm) rfl
  simp only [path,n,e,mix_self]
  simp only [proj,normalizeV_unit (normalizeV_norm h1),
    normalizeV_unit (normalizeV_norm h2)]
  simp [normalizeV,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h1),
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr h2)]

lemma sameSector {hs : 0 < s} {ht : 0 < t}
    (ff : EqOn F id (seam d)) (df : ContDiff ℝ ∞ F)
    (fg : EqOn G id (seam d)) (dg : ContDiff ℝ ∞ G)
    (lf : LocalInverse b s t hs F G) (lg : LocalInverse b t s ht G F)
    (z : Rim 1 d) :
    ∀ᶠ x in 𝓝 (tip z), ∀ a : unitInterval, (path b F a.val x ∈ cone b d ↔ x ∈ cone b d) ∧
      respects b x (path b F a.val x) := by
  have fix : ∀ᶠ x in 𝓝 (tip z), b = false → onEdge x.2.2 →
      ∀ a : ℝ, path b F a x = x := by
    cases b
    · exact (edgeFixed lf z).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => Bool.noConfusion h
  filter_upwards [fix,factors ff df fg dg lf lg z] with x hx fac
  intro a
  obtain ⟨⟨c,hc,e⟩,v⟩ := fac a
  have u : x.2.2.1 = 0 ↔ (path b F a.val x).2.2.1 = 0 := by simp [e,hc.ne']
  cases b
  · refine ⟨?_,u,?_⟩
    · change 0 ≤ (path false F a.val x).2.2.1 ↔ 0 ≤ x.2.2.1
      rw [e,mul_nonneg_iff_of_pos_left hc]
    change onEdge x.2.2 ∨ onEdge (path false F a.val x).2.2 → _
    intro h
    apply Eq.symm
    apply hx rfl
    rcases h with h|h
    · exact h
    have hu := u.mpr h.1
    obtain ⟨k,hk,ek⟩ := v (Or.inr hu)
    exact ⟨hu,(mul_nonneg_iff_of_pos_left hk).mp (ek ▸ h.2)⟩
  obtain ⟨k,hk,ek⟩ := v (Or.inl rfl)
  refine ⟨?_,u,?_⟩
  · have hh : c*x.2.2.1 ≤ 0 ↔ x.2.2.1 ≤ 0 := by
      constructor
      · exact fun h => le_of_not_gt fun hgt => h.not_gt (mul_pos hc hgt)
      · exact mul_nonpos_of_nonneg_of_nonpos hc.le
    simp [cone,e,ek,mul_nonneg_iff_of_pos_left hk,hh]
  · change x.2.2.2 = 0 ↔ (path true F a.val x).2.2.2 = 0
    simp [ek,hk.ne']

lemma coordCriterion {hs : 0 < s} (z : Rim 1 d)
    {W : Set (Patch d (sector b s))} (o : IsOpen W)
    (hw : corePoint (originSector b hs) z ∈ W) :
    ∀ᶠ x in 𝓝 (tip z),
      (x ∈ range (coord : Patch d (sector b s) → _) ↔
        ‖x.1‖ = 1 ∧ ‖x.2.1‖ = 1 ∧ x ∈ cone b d) ∧
      ∀ p : Patch d (sector b s), coord p = x → p ∈ W := by
  obtain ⟨O,ho,rfl⟩ := coordEmbedding.isInducing.isOpen_iff.mp o
  filter_upwards [inRange (b := b) hs z,ho.eventually_mem (show tip z ∈ O from hw)] with x hx hO
  refine ⟨⟨?_,?_⟩,fun p hp => show coord p ∈ O by rwa [hp]⟩
  · rintro ⟨y,rfl⟩
    refine ⟨y.1.1.property,y.1.2.property,?_⟩
    cases b <;> exact y.2.property.2
  · rintro ⟨h1,h2,hc⟩
    simpa [proj,normalizeV_unit h1,normalizeV_unit h2] using hx hc

lemma pathUniform (ff : EqOn F id (seam d)) (df : ContDiff ℝ ∞ F)
    (b : Bool) (z : Rim 1 d) {P : Space d → Prop} (h : ∀ᶠ x in 𝓝 (tip z), P x) :
    ∀ᶠ x in 𝓝 (tip z), ∀ a : unitInterval, P (path b F a.val x) := by
  let W := interior {x | regular F x}
  have hw : tip z ∈ W := mem_interior_iff_mem_nhds.mpr (nearRegular ff df.continuous z)
  have aux : ∀ᶠ x in 𝓝 (tip z), ∀ a ∈ unitInterval, P (path b F a x) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro a _
    have hd := pathSmooth b df (W := W) (fun x hx =>
      (show W ⊆ {x | regular F x} from interior_subset) hx)
    have ht := (hd.contDiffAt ((isOpen_univ.prod isOpen_interior).mem_nhds
      (show (a,tip z) ∈ (univ : Set ℝ) ×ˢ W from ⟨mem_univ _,hw⟩))).continuousAt.tendsto
    simp only [pathFix b ff] at ht
    exact (continuous_swap.continuousAt (x := (tip z,a))).eventually (ht.eventually h)
  exact aux.mono fun x hx a => hx a.val a.property

lemma marks {C : Type*} {hs : 0 < s} {ht : 0 < t}
    {m : Patch d (sector b t) → C} (inv : Invariant b t ht m)
    (ff : EqOn F id (seam d)) (df : ContDiff ℝ ∞ F)
    (fg : EqOn G id (seam d)) (dg : ContDiff ℝ ∞ G)
    (lf : LocalInverse b s t hs F G) (lg : LocalInverse b t s ht G F)
    (z : Rim 1 d) :
    ∀ᶠ x in 𝓝 (tip z), ∀ a : unitInterval, traceMark id m (path b F a.val x) = traceMark id m x := by
  obtain ⟨W,o,sub,eq⟩ := inv
  have h := coordCriterion (hs := ht) z o (sub (mem_range_self z))
  filter_upwards [h,pathUniform ff df b z h,sameSector ff df fg dg lf lg z,
    nearRegular ff df.continuous z] with x hx hy hs reg
  intro a
  have e := (hy a).1
  obtain ⟨u,v⟩ := path_norms b reg a.val
  rw [u,v,(hs a).1,← hx.1] at e
  by_cases hp : x ∈ range (coord : Patch d (sector b t) → _)
  · obtain ⟨q,hq⟩ := e.mpr hp
    obtain ⟨p,hp⟩ := hp
    have r := (hs a).2
    have em := eq p (hx.2 p hp) q ((hy a).2 q hq) (by rw [hp,hq]; exact r)
    exact (congrArg (traceMark id m) hq.symm).trans ((traceMark_coord q).trans
      ((congrArg (fun w => ({w} : Set C)) em.symm).trans
        ((traceMark_coord p).symm.trans (congrArg (traceMark id m) hp))))
  have h0 := mt (traceMark_range (j := id) (mark := m) x).mp hp
  have h1 := mt (traceMark_range (j := id) (mark := m) (path b F a.val x)).mp (mt e.mp hp)
  exact (not_nonempty_iff_eq_empty.mp h1).trans (not_nonempty_iff_eq_empty.mp h0).symm

theorem interpolate (d : ℕ) (C : Type) : Interpolation d C := by
  intro b s t hs ht m inv F G df dg ff fg lf lg
  let W := interior {x | regular F x ∧ ∀ a : unitInterval,
    traceMark id m (path b F a.val x) = traceMark id m x}
  have p (x) (hx : x ∈ W) : regular F x ∧ ∀ a : unitInterval,
      traceMark id m (path b F a.val x) = traceMark id m x := by
    unfold W at hx
    exact interior_subset (s := {x | regular F x ∧ ∀ a : unitInterval,
      traceMark id m (path b F a.val x) = traceMark id m x}) hx
  refine ⟨path b F,W,isOpen_interior,?_,pathSmooth b df (fun x hx => (p x hx).1),
    ?_,fun a x hx => (p x hx).2 a,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr
      ((nearRegular ff df.continuous z).and (marks inv ff df fg dg lf lg z))
  · rintro a _ ⟨z,rfl⟩
    exact pathFix b ff a.val z
  · rintro a _ ⟨z,rfl⟩
    exact all_injective ff df fg dg lf lg z a
  · intro z
    have ct : Tendsto coord (𝓝 (corePoint (originSector b hs) z)) (𝓝 (tip z)) :=
      coordEmbedding.continuous.continuousAt
    filter_upwards [ct.eventually (path_finish lf z)] with x hx
    have hc : coord x ∈ cone b d := by cases b <;> exact x.2.property.2
    refine ⟨path_zero _ _ _,?_⟩
    rw [(hx hc).1,proj_coord]
    simp [coord,x.1.1.property,x.1.2.property]

end Transverse
end RimAlignment

/-- Exact comparison of both sharp product charts, with the same wall reparametrization. -/
theorem alignRimPieces : alignRimPiecesType.{u} :=
  RimAlignment.ofInterpolation (fun d _ C => RimAlignment.Transverse.interpolate d C)

end JointTopology.BallTube
