import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.RegularDomains
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleReverseWallSmoothing
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTubeSignedSmooth
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles.Wall
open JointTopology HandleData Set Topology Filter SmoothManifolds CornerData ModelData
open BallTube.SignedCorrection Flat CollarComparison Surgery.Radial
open scoped ContDiff
open Classical
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {s : Set (ModelData.Euclidean m)} {x : s}

lemma singleTest {W : CornerManifold (d+1) X} {c : CornerChart (d+1) X}
    (hc : c ∈ W.atlas) {g : s → X} (cg : ContinuousAt g x) (hx : g x ∈ c.2.source) :
    tests (cornerAtlas W) s g x ↔ Plot ((fun z => (c.2 z).val) ∘ g) x := by
  refine ⟨fun h => h.2 _ ⟨c,hc,rfl⟩ hx,fun h => ⟨cg,?_⟩⟩
  rintro _ ⟨b,hb,rfl⟩ hy
  let a := c.2.symm.trans b.2
  have mem (z : X) (hz : z ∈ c.2.source) (hz' : z ∈ b.2.source) :
      c.2 z ∈ a.source := ⟨c.2.map_source hz,by change c.2.symm (c.2 z) ∈ b.2.source; rwa [c.2.left_inv hz]⟩
  obtain ⟨U,ho,hu,F,hF,e⟩ := (W.maximal.1.2 c hc b hb).1 ⟨_,mem _ hx hy⟩
  have h' := ambient_comp (i := fun z => (c.2 z).val) (f := g) h ho hu hF
  obtain ⟨V,vo,vx,G,hG,eq⟩ := h'
  refine ⟨V,vo,vx,G,hG,eq.trans ?_⟩
  have ct := (continuous_subtype_val.continuousAt.comp (c.2.continuousAt hx)).comp cg
  filter_upwards [cg.eventually (c.2.open_source.eventually_mem hx),
    cg.eventually (b.2.open_source.eventually_mem hy),ct.eventually (ho.eventually_mem hu)]
      with y cy by' uy
  exact (e ⟨_,mem _ cy by'⟩ uy).trans
    (congrArg (fun z => (b.2 z).val) (c.2.left_inv cy))

local notation "E" => Flat.Space

lemma regularExtension {S : Set (E d)} {p : S} {j : S → E d}
    (emb : IsEmbedding j) (ud : UniqueDiffWithinAt ℝ S p.val)
    (test : ∀ {m} {D : Set (ModelData.Euclidean m)} (g : D → S) (t : D),
      g t = p → ContinuousAt g t → (Plot (Subtype.val ∘ g) t ↔ Plot (j ∘ g) t)) :
    ∃ F : E d → E d, Nice F p.val ∧ (fun y : S => F y.val) =ᶠ[𝓝 p] j ∧
      Function.Bijective (fderiv ℝ F p.val) := by
  obtain ⟨U,ou,hu,F,hF,ef⟩ := (test id p rfl continuousAt_id).mp (plotId S p)
  let e := emb.toHomeomorph
  obtain ⟨V,ov,hv,G,hG,eg⟩ := (test e.symm (e p) (e.symm_apply_apply p)
    e.symm.continuous.continuousAt).mpr ((plotCongr (show
      (Subtype.val : range j → E d) =ᶠ[𝓝 (e p)] j ∘ e.symm from
        Eventually.of_forall fun y => congrArg Subtype.val (e.apply_symm_apply y).symm)).mp
          (plotId _ _))
  have eq : (G ∘ F) =ᶠ[𝓝[S] p.val] id := by
    rw [← map_nhds_subtype_val p]
    apply eventually_map.mpr
    filter_upwards [ef,e.continuous.continuousAt.eventually eg] with y hy ey
    change G (F y.val) = y.val
    rw [show F y.val = j y from hy]
    exact ey.trans (congrArg Subtype.val (e.symm_apply_apply y))
  have nf : Nice F p.val := ⟨_,ou,hu,hF⟩
  have ng : Nice G (F p.val) := by
    rw [show F p.val = j p from ef.eq_of_nhds]
    exact ⟨_,ov,hv,hG⟩
  have der := (ng.diff.hasFDerivAt.comp p.val nf.diff.hasFDerivAt).hasFDerivWithinAt
    (s := S)
  have en := ud.eq (der.congr_of_eventuallyEq eq.symm (eq.eq_of_nhdsWithin p.property).symm)
    (hasFDerivWithinAt_id p.val S)
  have inj : Function.Injective (fderiv ℝ F p.val) :=
    Function.LeftInverse.injective (g := fderiv ℝ G (F p.val)) fun v => DFunLike.congr_fun en v
  exact ⟨F,nf,ef,inj,(LinearMap.injective_iff_surjective
    (f := (fderiv ℝ F p.val).toLinearMap)).mp inj⟩

def Regular (F : E d → E d) (p : E d) := Nice F p ∧ Function.Bijective (fderiv ℝ F p)

lemma Regular.inverse {F : E d → E d} {p : E d} (h : Regular F p) :
    ∃ j : OpenPartialHomeomorph (E d) (E d), p ∈ j.source ∧ ⇑j = F ∧
      ContDiffOn ℝ ∞ j.symm j.target := by
  obtain ⟨U,o,m,c⟩ := h.1
  exact InteriorInverse.euclidean_inverse ⊤ (by simp) F U o c p m _ h.1.diff.hasFDerivAt h.2

lemma Regular.near {F : E d → E d} {p : E d} (h : Regular F p) :
    ∀ᶠ y in 𝓝 p, Regular F y := by
  obtain ⟨j,hp,rfl,ci⟩ := h.inverse
  filter_upwards [h.1.near,j.open_source.eventually_mem hp] with y ny hy
  have inv : Nice j.symm (j y) := ⟨_,j.open_target,j.map_source hy,ci⟩
  have eq : j.symm ∘ j =ᶠ[𝓝 y] id :=
    (j.open_source.eventually_mem hy).mono fun _ ha => j.left_inv ha
  have der := (inv.diff.hasFDerivAt.comp y ny.diff.hasFDerivAt).congr_of_eventuallyEq eq.symm
  have en := der.unique (hasFDerivAt_id (𝕜 := ℝ) y)
  have inj : Function.Injective (fderiv ℝ j y) :=
    Function.LeftInverse.injective (g := fderiv ℝ j.symm (j y)) fun v => DFunLike.congr_fun en v
  exact ⟨ny,inj,(LinearMap.injective_iff_surjective
    (f := (fderiv ℝ j y).toLinearMap)).mp inj⟩

def Respects (j : E d → E d) (p : E d) (b : Bool) :=
  ∀ ⦃m⦄ ⦃D : Set (ModelData.Euclidean m)⦄ (g : D → E d) (t : D),
    g t = p → ContinuousAt g t → (∀ᶠ y in 𝓝 t, Side b (g y)) →
    (Plot g t ↔ Plot (j ∘ g) t)

lemma sideUnique (b : Bool) : UniqueDiffOn ℝ {y : E d | Side b y} := by
  cases b
  · exact uniqueDiffOn_halfSpaceSet _
  have eq : {y : E d | Side true y} =
      Set.pi {Fin.last d} (fun _ : Fin (d+1) => Iic (0:ℝ)) := by
    ext y
    simp [signSide,height]
  rw [eq]
  exact UniqueDiffOn.pi (fun _ _ => uniqueDiffOn_Iic 0)

lemma sideExtension {j : E d → E d} {p : E d} (hp : height p = 0)
    (cj : ∀ᶠ y in 𝓝 p, ContinuousAt j y)
    (ij : ∃ U ∈ 𝓝 p, InjOn j U) (b : Bool) (h : Respects j p b) :
    ∃ F, Regular F p ∧ ∀ᶠ y in 𝓝 p, Side b y → F y = j y := by
  obtain ⟨U,hu,inj⟩ := ij
  obtain ⟨C,hc,cp,sub⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (inter_mem hu cj))
  let S := {y : E d | Side b y} ∩ C
  have pm : Side b p := (signSide b _).mpr (by simp [hp])
  let a : S := ⟨p,pm,interior_subset cp⟩
  have cs : IsCompact S := hc.inter_left (isClosed_le continuous_const
    (continuous_height.comp (reflect b d).continuous))
  have emb : IsEmbedding (S.domRestrict j) := by
    have : CompactSpace S := isCompact_iff_compactSpace.mp cs
    refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · exact continuousOn_iff_continuous_domRestrict.mp fun y hy =>
        (show ContinuousAt j y from (interior_subset (sub hy.2)).2).continuousWithinAt
    exact fun y z e => Subtype.ext (inj (interior_subset (sub y.property.2)).1
      (interior_subset (sub z.property.2)).1 e)
  obtain ⟨F,nf,ef,bf⟩ := regularExtension (p := a) emb
    ((sideUnique b p pm).inter (mem_interior_iff_mem_nhds.mp cp))
    (fun g t e c => h _ t (congrArg Subtype.val e)
      (continuous_subtype_val.continuousAt.comp c) (Eventually.of_forall fun y => (g y).property.1))
  have eq : F =ᶠ[𝓝[S] p] j := by
    change F =ᶠ[𝓝[S] a.val] j
    rw [← map_nhds_subtype_val a]
    exact eventually_map.mpr ef
  refine ⟨F,⟨nf,bf⟩,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp eq,mem_interior_iff_mem_nhds.mp cp] with y ey hy
  exact fun h => ey ⟨h,hy⟩

lemma Regular.invGerm {A : E d → E d} {p : E d} (a : Regular A p) :
    ∃ B, Regular B (A p) ∧ (B ∘ A =ᶠ[𝓝 p] id) ∧ (A ∘ B =ᶠ[𝓝 (A p)] id) := by
  obtain ⟨j,hp,rfl,ci⟩ := a.inverse
  have inv : Nice j.symm (j p) := ⟨_,j.open_target,j.map_source hp,ci⟩
  have eq : j.symm ∘ j =ᶠ[𝓝 p] id :=
    (j.open_source.eventually_mem hp).mono fun _ ha => j.left_inv ha
  have en := ((inv.diff.hasFDerivAt.comp p a.1.diff.hasFDerivAt).congr_of_eventuallyEq
    eq.symm).unique (hasFDerivAt_id (𝕜 := ℝ) p)
  have sur : Function.Surjective (fderiv ℝ j.symm (j p)) :=
    fun v => ⟨fderiv ℝ j p v,DFunLike.congr_fun en v⟩
  exact ⟨j.symm,⟨inv,(LinearMap.injective_iff_surjective
    (f := (fderiv ℝ j.symm (j p)).toLinearMap)).mpr sur,sur⟩,eq,
      (j.open_target.eventually_mem (j.map_source hp)).mono fun _ ha => j.right_inv ha⟩

lemma Regular.comp {A B : E d → E d} {p : E d} (a : Regular A (B p)) (b : Regular B p) :
    Regular (A ∘ B) p := by
  refine ⟨a.1.comp b.1,?_⟩
  rw [fderiv_comp p a.1.diff b.1.diff]
  exact a.2.comp b.2

lemma halfDataOfTests {j : E d → E d} {p : E d} (hp : height p = 0)
    (cj : ∀ᶠ y in 𝓝 p, ContinuousAt j y)
    (ij : ∃ U ∈ 𝓝 p, InjOn j U)
    (fix : ∀ᶠ y in 𝓝 p, height y = 0 → j y = y)
    (sign : ∀ᶠ y in 𝓝 p, ∀ b, Side b y ↔ Side b (j y))
    (b : Bool) (h : Respects j p b) : HalfData (conjugate b j) (reflect b d p) := by
  obtain ⟨F,r,e⟩ := sideExtension hp cj ij b h
  let R := reflect b d
  have ct : Tendsto R (𝓝 (R p)) (𝓝 p) := by
    simpa only [R,twice] using R.continuous.tendsto (R p)
  have rr (y : E d) : Regular R y := by
    have n (x : E d) : Nice R x := Nice.of_global (reflSmooth b)
    have eq : R ∘ R =ᶠ[𝓝 y] id := Eventually.of_forall fun z => twice b z
    have en := (((n (R y)).diff.hasFDerivAt.comp y (n y).diff.hasFDerivAt).congr_of_eventuallyEq
      eq.symm).unique (hasFDerivAt_id (𝕜 := ℝ) y)
    have inj : Function.Injective (fderiv ℝ R y) :=
      Function.LeftInverse.injective (g := fderiv ℝ R (R y)) fun v => DFunLike.congr_fun en v
    exact ⟨n _,inj,(LinearMap.injective_iff_surjective
      (f := (fderiv ℝ R y).toLinearMap)).mp inj⟩
  have rf : Regular F (R (R p)) := by simpa [R]
  have rc := (rr _).comp (rf.comp (rr (R p)))
  refine ⟨?_,?_,conjugate b F,rc.1,?_,rc.2.2⟩
  · filter_upwards [ct.eventually fix] with y hy hz
    change R (j (R y)) = y
    rw [hy (by cases b; exact hz; exact neg_eq_zero.mpr hz),show R (R y) = y from twice b y]
  · filter_upwards [ct.eventually sign] with y hy hz
    have hn := (hy (!b)).not
    cases b
    · exact lt_of_not_ge fun h => hz.not_ge ((signSide true y).mp ((hy true).mpr ((signSide true _).mpr h)))
    · change 0 < -height (j (-y))
      exact neg_pos.mpr (lt_of_not_ge fun h => hz.not_ge (neg_nonneg.mp ((hy false).mpr h)))
  · apply eventually_nhdsWithin_iff.mpr
    filter_upwards [ct.eventually e] with y hy hm
    exact congrArg R (hy (by unfold Side R; rw [twice]; exact hm))

lemma compareHalves {G : E d → E d} {p : E d} (hp : height p = 0)
    (cg : ∀ᶠ y in 𝓝 p, ContinuousAt G y)
    (ig : ∃ U ∈ 𝓝 p, InjOn G U) (h : ∀ b, Respects G p b) :
    ∃ J A : E d → E d, Regular A p ∧ (G ∘ J =ᶠ[𝓝 p] A) ∧
      (∀ᶠ y in 𝓝 p, ContinuousAt J y) ∧
      (∀ᶠ y in 𝓝 p, height y = 0 → J y = y) ∧
      (∀ᶠ y in 𝓝 p, ∀ b, Side b y ↔ Side b (J y)) := by
  obtain ⟨A,ra,ea⟩ := sideExtension hp cg ig true (h true)
  obtain ⟨B,rb,eb⟩ := sideExtension hp cg ig false (h false)
  have a : ∀ᶠ y in 𝓝 p, height y ≤ 0 → A y = G y :=
    ea.mono fun y hy h => hy ((signSide true y).mpr h)
  have b : ∀ᶠ y in 𝓝 p, 0 ≤ height y → B y = G y := eb
  have ab := (a.self_of_nhds hp.le).trans (b.self_of_nhds hp.ge).symm
  obtain ⟨C,rc,ca,ac⟩ := ra.invGerm
  have ct : Tendsto B (𝓝 p) (𝓝 (A p)) := ab.symm ▸ rb.1.diff.continuousAt.tendsto
  let T := C ∘ B
  have rt : Regular T p := (show Regular C (B p) by rwa [← ab]).comp rb
  have fix : ∀ᶠ y in 𝓝 p, height y = 0 → T y = y := by
    filter_upwards [a,b,ca] with y ay by' cy hz
    exact (congrArg C ((by' hz.ge).trans (ay hz.le).symm)).trans cy
  have tp := fix.self_of_nhds hp
  have tt : Tendsto T (𝓝 p) (𝓝 p) := by simpa only [tp] using rt.1.diff.continuousAt.tendsto
  obtain ⟨U,hu,inj⟩ := ig
  have pos : ∀ᶠ y in 𝓝 p, 0 ≤ height y → 0 ≤ height (T y) := by
    filter_upwards [b,ct.eventually ac,tt.eventually a,hu,tt.eventually hu] with y by' ey ay uy vy hy
    by_contra! hn
    have e := inj vy uy (((ay hn.le).symm.trans ey).trans (by' hy))
    exact hn.not_ge (e.symm ▸ hy)
  obtain ⟨V,ov,vp,hv⟩ := rt.1
  have sign := BoundaryInverse.normal_sign_near (⊤ : ℕ∞) (by simp) T V ov hv p vp hp
    rt.2.2 (fix.mono fun y hy he => by rw [hy he]; exact he) pos
  obtain ⟨L,rl,lt',tl⟩ := rt.invGerm
  rw [tp] at rl tl
  have lp : L p = p := by simpa only [Function.comp_apply,tp,id_eq] using lt'.eq_of_nhds
  have cl : Tendsto L (𝓝 p) (𝓝 p) := by simpa only [lp] using rl.1.diff.continuousAt.tendsto
  have fl : ∀ᶠ y in 𝓝 p, height y = 0 → L y = y := by
    filter_upwards [lt',fix] with y ey fy hz
    exact (congrArg L (fy hz).symm).trans ey
  have pl : ∀ᶠ y in 𝓝 p, 0 < height y → 0 < height (L y) := by
    filter_upwards [cl.eventually sign,tl,cl.eventually fix] with y sy ty fy hy
    have e : T (L y) = y := ty
    have hn : 0 ≤ height (L y) := sy.mp (by rw [e]; exact hy.le)
    exact hn.lt_of_ne fun he => hy.ne (by rw [← e,fy he.symm]; exact he)
  let J := fun y => if 0 < height y then L y else y
  refine ⟨J,A,ra,?_,?_,?_,?_⟩
  · filter_upwards [a,pl,cl.eventually b,tl,cl.eventually (ct.eventually ac)] with y ay py by' ty ey
    change G (J y) = A y
    unfold J
    split
    next hy => exact ((by' (py hy).le).symm.trans ey.symm).trans (congrArg A ty)
    next hy => exact (ay (le_of_not_gt hy)).symm
  · filter_upwards [rl.1.near,fl] with y ny fy
    rcases lt_trichotomy (height y) 0 with hy|hy|hy
    · exact continuousAt_id.congr ((continuous_height.continuousAt.eventually
        (gt_mem_nhds hy)).mono fun z hz => (ite_eq_right (not_lt.mpr (le_of_lt hz))).symm)
    · intro S hs
      rw [show J y = y from ite_eq_right (not_lt.mpr hy.le)] at hs
      have hs' : S ∈ 𝓝 (L y) := by rwa [fy hy]
      change ∀ᶠ z in 𝓝 y, J z ∈ S
      have hl : ∀ᶠ z in 𝓝 y, L z ∈ S := ny.diff.continuousAt hs'
      filter_upwards [hs,hl] with z hz lz
      unfold J
      split <;> assumption
    · exact ny.diff.continuousAt.congr ((continuous_height.continuousAt.eventually
        (lt_mem_nhds hy)).mono fun z hz => (ite_eq_left hz).symm)
  · exact Eventually.of_forall fun _ hy => ite_eq_right (not_lt.mpr hy.le)
  filter_upwards [pl] with y py r
  unfold J
  split
  next hy => cases r <;> simp [signSide,hy.le,(py hy).le,hy.not_ge,(py hy).not_ge]
  exact Iff.rfl

local notation "Z" => ShellDomain
def side (r : Bool) (z : Z k q) := if r then ‖z.val.1‖ ≤ 1/2 else 1/2 ≤ ‖z.val.1‖
def innerZone (z : Z k q) := ‖z.val.1‖ < 3/4 ∧ ‖z.val.2‖ < 1
def wall (z : Z k q) := ‖z.val.1‖ = 1/2

structure Frame (k q d : ℕ) where
  read : Z k q → E d
  draw : E d → Z k q
  D : Set (E d)
  op : IsOpen D
  emb : IsOpenEmbedding (D.domRestrict draw)
  inv : ∀ y ∈ D, read (draw y) = y
  zone : ∀ y ∈ D, innerZone (draw y)
  sides : ∀ y ∈ D, ∀ b, Side b y ↔ side b (draw y)
  plots : ∀ ⦃m⦄ ⦃s : Set (ModelData.Euclidean m)⦄ (g : s → E d) (x : s),
    g x ∈ D → ContinuousAt g x → (Plot g x ↔ shellPlots k q s (draw ∘ g) x)

lemma ambientEq {Y : Type} {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {i : Y → L} {g : s → Y} {u : s → L} (e : i ∘ g =ᶠ[𝓝 x] u) :
    ambient i s g x ↔ ambient id s u x := by
  constructor <;> rintro ⟨U,o,h,F,c,a⟩
  · exact ⟨U,o,h,F,c,a.trans e⟩
  exact ⟨U,o,h,F,c,a.trans e.symm⟩

lemma shellTest {g : s → Z k q} (c : ContinuousAt g x) (h : innerZone (g x)) :
    shellPlots k q s g x ↔ ambient Subtype.val s g x := by
  have ne : (‖(g x).val.1‖,‖(g x).val.2‖) ≠ ((1:ℝ)/2,1) :=
    fun e => h.2.ne (congrArg Prod.snd e)
  simp only [shellPlots,c,ne,ite_false,true_and]

lemma frameExists (dim : k+q=d+1) (z : Z k q) (hz : wall z) (bz : ‖z.val.2‖ < 1) :
    ∃ (a : Frame k q d) (p : E d), p ∈ a.D ∧ a.draw p = z ∧ height p = 0 := by
  let L : (V k × V q) ≃L[ℝ] E d := ContinuousLinearEquiv.ofFinrankEq
    (by simp [V,Flat.Space,ModelData.Euclidean,Module.finrank_prod,dim])
  let F := fun y : E d => (1/4:ℝ) - ‖(L.symm y).1‖^2
  have cf : ContDiff ℝ ∞ F := contDiff_const.sub ((contDiff_fst.comp L.symm.contDiff).norm_sq ℝ)
  have ne : fderiv ℝ F (L z.val) ≠ 0 := by
    have df := ((hasFDerivAt_fst.comp (L z.val) (L.symm.hasFDerivAt)).norm_sq).const_sub (1/4:ℝ)
    intro eq
    rw [show fderiv ℝ F (L z.val) = _ from df.fderiv] at eq
    have hh := DFunLike.congr_fun eq (L z.val)
    simp [show ‖z.val.1‖ = 1/2 from hz] at hh
  obtain ⟨A,ha,ca,ci,axis⟩ := RegularDomains.euclidean_defining_coordinate F univ
    isOpen_univ cf.contDiffOn (L z.val) (mem_univ _) ne
  let v := L.symm ∘ A.symm
  let r := A ∘ L
  have cv : ContDiffOn ℝ ∞ v A.target := L.symm.contDiff.comp_contDiffOn ci
  let D := A.target ∩ v ⁻¹' {u | ‖u.1‖ < 3/4 ∧ ‖u.2‖ < 1}
  have op : IsOpen D := cv.continuousOn.isOpen_inter_preimage A.open_target
    ((isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const))
  let draw : E d → Z k q := fun y => if h : y ∈ D then
    ⟨v y,by
      obtain ⟨h1,h2⟩ : ‖(v y).1‖ < 3/4 ∧ ‖(v y).2‖ < 1 := h.2
      exact ⟨by linarith,by linarith,Or.inl h2.le⟩⟩ else z
  have val (y) (hy : y ∈ D) : (draw y).val = v y := by simp [draw,hy]
  have inv (y) (hy : y ∈ D) : r (v y) = y := by simp [r,v,A.right_inv hy.1]
  have emb : IsOpenEmbedding (D.domRestrict draw) := by
    have sub : D ⊆ A.target := inter_subset_left
    have e : (Subtype.val : Z k q → _) ∘ D.domRestrict draw = D.domRestrict v :=
      funext fun y => val _ y.property
    have iv : IsOpenEmbedding (D.domRestrict v) :=
      L.symm.toHomeomorph.isOpenEmbedding.comp (A.symm.isOpenEmbedding_restrict.comp
        (IsOpenEmbedding.of_comp (Set.inclusion sub) A.open_target.isOpenEmbedding_subtypeVal
          op.isOpenEmbedding_subtypeVal))
    refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp (by rw [e]; exact iv.isEmbedding),?_⟩
    rw [← show (Subtype.val : Z k q → _) ⁻¹' range (D.domRestrict v) =
      range (D.domRestrict draw) by
        rw [← e,range_comp,Set.preimage_image_eq _ Subtype.val_injective]]
    exact iv.isOpen_range.preimage continuous_subtype_val
  have sideEq (y) (hy : y ∈ D) : height y = ‖(v y).1‖^2 - 1/4 := by
    have h := axis (A.symm y) (A.map_target hy.1)
    rw [A.right_inv hy.1] at h
    exact h.trans (neg_sub _ _)
  have sides (y) (hy : y ∈ D) (b : Bool) : Side b y ↔ side b (draw y) := by
    rw [signSide,side,sideEq y hy,val y hy]
    have hn := norm_nonneg (v y).1
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> constructor <;>
      intro h <;> nlinarith
  have zone (y) (hy : y ∈ D) : innerZone (draw y) := by
    unfold innerZone
    rw [val y hy]
    exact hy.2
  let p := A (L z.val)
  have vp : v p = z.val := by simp [v,p,A.left_inv ha]
  have dp : p ∈ D := ⟨A.map_source ha,show ‖(v p).1‖ < 3/4 ∧ ‖(v p).2‖ < 1 by
    rw [vp]; exact ⟨by unfold wall at hz; linarith,bz⟩⟩
  refine ⟨⟨r ∘ Subtype.val,draw,D,op,emb,fun y hy => (congrArg r (val y hy)).trans (inv y hy),
    zone,sides,?_⟩,p,dp,Subtype.ext ((val p dp).trans vp),?_⟩
  · intro m s g x hx cg
    have eq : Subtype.val ∘ (draw ∘ g) =ᶠ[𝓝 x] v ∘ g :=
      (cg.eventually (op.eventually_mem hx)).mono fun _ hy => val _ hy
    have cd := IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr
      (((cv.continuousOn.continuousAt (A.open_target.mem_nhds hx.1)).comp cg).congr eq.symm)
    rw [shellTest cd (zone _ hx),ambientEq eq]
    refine ⟨fun h => ambient_comp (i := id) (f := g) h A.open_target hx.1 cv,fun h => ?_⟩
    have cr : ContDiffOn ℝ ∞ r (L ⁻¹' A.source) :=
      ca.comp L.contDiff.contDiffOn (fun _ h => h)
    have mem : v (g x) ∈ L ⁻¹' A.source := by
      simp only [mem_preimage,v,Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]
      exact A.map_target hx.1
    exact (plotCongr (f := r ∘ v ∘ g) (g := g) ((cg.eventually
      (op.eventually_mem hx)).mono fun _ hy => inv _ hy)).mp
        (ambient_comp (i := id) (f := v ∘ g) h (A.open_source.preimage L.continuous) mem cr)
  · rw [sideEq p dp,vp,show ‖z.val.1‖ = 1/2 from hz]
    norm_num

variable {W : CornerManifold (d+1) X} {f : Z k q → X}
  {a : Frame k q d} {p : E d}

lemma Frame.cont (a : Frame k q d) {y} (hy : y ∈ a.D) : ContinuousAt a.draw y :=
  (continuousOn_iff_continuous_domRestrict.mpr a.emb.continuous).continuousAt (a.op.mem_nhds hy)

lemma Frame.localInv (a : Frame k q d) {y} (hy : y ∈ a.D) :
    (∀ᶠ z in 𝓝 (a.draw y), a.read z ∈ a.D ∧ a.draw (a.read z) = z) ∧
    Tendsto a.read (𝓝 (a.draw y)) (𝓝 y) := by
  have e : map a.draw (𝓝 y) = 𝓝 (a.draw y) := by
    have h := a.emb.map_nhds_eq (⟨y,hy⟩ : a.D)
    change map (a.draw ∘ Subtype.val) _ = _ at h
    rw [← map_map,a.op.isOpenEmbedding_subtypeVal.map_nhds_eq] at h
    exact h
  rw [← e]
  constructor
  · apply eventually_map.mpr
    filter_upwards [a.op.eventually_mem hy] with z hz
    rw [a.inv _ hz]
    exact ⟨hz,rfl⟩
  · rw [tendsto_map'_iff]
    exact tendsto_id.congr' ((a.op.eventually_mem hy).mono fun _ hz => (a.inv _ hz).symm)

def GoodAt (W : CornerManifold (d+1) X) (f : Z k q → X) (z : Z k q) :=
  matchesAt (shellPlots k q) (tests (cornerAtlas W)) f z

def HalfAt (W : CornerManifold (d+1) X) (f : Z k q → X) (z : Z k q) :=
  ∀ ⦃m⦄ ⦃s : Set (ModelData.Euclidean m)⦄ (g : s → Z k q) (x : s),
    g x = z → ContinuousAt g x → ∀ b, (∀ᶠ y in 𝓝 x, side b (g y)) →
      (shellPlots k q s g x ↔ tests (cornerAtlas W) s (f ∘ g) x)

lemma testsEq {g u : s → X} (e : g =ᶠ[𝓝 x] u) :
    tests (cornerAtlas W) s g x ↔ tests (cornerAtlas W) s u x := by
  have one {v w : s → X} (eq : v =ᶠ[𝓝 x] w) (h : tests (cornerAtlas W) s v x) :
      tests (cornerAtlas W) s w x := by
    refine ⟨h.1.congr eq,fun c hc hw => ?_⟩
    obtain ⟨U,o,m,F,cf,ef⟩ := h.2 c hc (eq.eq_of_nhds.symm ▸ hw)
    exact ⟨U,o,m,F,cf,ef.trans (eq.fun_comp _)⟩
  exact ⟨one e,one e.symm⟩

lemma initHalf {K : Set (Z k q)} (sub : K ⊆ {z | wall z ∧ ‖z.val.2‖ < 1})
    (good : ∀ z ∉ K, GoodAt W f z) (halves : ∀ b, wallHalfTests W f K {z | side b z}) :
    ∀ z, HalfAt W f z := by
  intro z m D g x e c b h
  by_cases hz : z ∈ K
  · let H := {z : Z k q | side b z}
    let u : D → H := fun y => if hy : side b (g y) then ⟨_,hy⟩ else ⟨_,h.self_of_nhds⟩
    have eq : Subtype.val ∘ u =ᶠ[𝓝 x] g := h.mono fun y hy => by simp [u,hy]
    have iz : innerZone (g x) := by
      rw [e]
      obtain ⟨h1,h2⟩ := sub hz
      unfold wall at h1
      exact ⟨by linarith,h2⟩
    rw [shellTest c iz]
    have t := halves b (u x) (show (u x).val ∈ K from
      (show (u x).val = z from eq.eq_of_nhds.trans e).symm ▸ hz) m D u x rfl
    exact (ambientEq (i := fun z : H => z.val.val) (g := u)
      (eq.fun_comp Subtype.val)).symm.trans (t.trans (testsEq (eq.fun_comp f)))
  exact good z hz m D g x e

def Param (W : CornerManifold (d+1) X) (f : Z k q → X) (B : E d → Z k q) (y : E d) :=
  ContinuousAt B y ∧ ∀ ⦃m⦄ ⦃s : Set (ModelData.Euclidean m)⦄ (g : s → E d) (x : s),
    g x = y → ContinuousAt g x → (Plot g x ↔ tests (cornerAtlas W) s (f ∘ B ∘ g) x)

lemma prepare (emb : IsEmbedding f) (halves : ∀ z, HalfAt W f z)
    (hp : p ∈ a.D) (hz : height p = 0) :
    ∃ B : E d → Z k q, (∃ U ∈ 𝓝 p, InjOn B U) ∧
      ∀ᶠ y in 𝓝 p, Param W f B y ∧ (height y = 0 → B y = a.draw y) ∧
        ∀ b, Side b y ↔ side b (B y) := by
  obtain ⟨c,hc,hx⟩ := W.maximal.1.1 (f (a.draw p))
  let G : E d → E d := fun y => (c.2 (f (a.draw y))).val
  have dom : ∀ᶠ y in 𝓝 p, y ∈ a.D ∧ f (a.draw y) ∈ c.2.source :=
    (a.op.eventually_mem hp).and ((emb.continuous.continuousAt.comp
      (a.cont hp)).eventually (c.2.open_source.eventually_mem hx))
  have cg : ∀ᶠ y in 𝓝 p, ContinuousAt G y := by
    filter_upwards [dom] with y hy
    have cp := emb.continuous.continuousAt.comp (a.cont hy.1)
    have cc := (c.2.continuousAt hy.2).comp (f := f ∘ a.draw) cp
    exact continuous_subtype_val.continuousAt.comp (f := c.2 ∘ f ∘ a.draw) cc
  have ig : ∃ U ∈ 𝓝 p, InjOn G U := by
    refine ⟨_,dom,fun y hy z hz' eq => ?_⟩
    have e := emb.injective (c.2.injOn hy.2 hz'.2 (Subtype.ext eq))
    exact (a.inv _ hy.1).symm.trans ((congrArg a.read e).trans (a.inv _ hz'.1))
  have test : ∀ b, Respects G p b := by
    intro b m s g x e ct hs
    subst p
    have cd := (a.cont hp).comp ct
    have h := halves _ (a.draw ∘ g) x rfl cd b (by
      filter_upwards [ct.eventually dom,hs] with t ht h'
      exact (a.sides _ ht.1 b).mp h')
    exact (a.plots g x hp ct).trans (h.trans (singleTest hc
      (emb.continuous.continuousAt.comp cd) hx))
  obtain ⟨J,A,ra,eq,cj,fj,sj⟩ := compareHalves hz cg ig test
  have tj : Tendsto J (𝓝 p) (𝓝 p) := by
    simpa only [fj.self_of_nhds hz] using cj.self_of_nhds.tendsto
  obtain ⟨i,hi,ei,_⟩ := ra.inverse
  refine ⟨a.draw ∘ J,?_,?_⟩
  · refine ⟨_,(i.open_source.eventually_mem hi).and eq,fun y hy z hz' e => i.injOn hy.1 hz'.1 ?_⟩
    rw [ei,← hy.2,← hz'.2]
    exact congrArg (fun u => (c.2 (f u)).val) e
  filter_upwards [tj.eventually dom,cj,fj,sj,ra.near,eventually_eventually_nhds.mpr eq]
    with y dy cy fy sy ry ey
  have cb := (a.cont dy.1).comp cy
  refine ⟨⟨cb,?_⟩,fun h => congrArg a.draw (fy h),fun b =>
    (sy b).trans (a.sides _ dy.1 b)⟩
  intro m s g x e ct
  subst y
  have ey : G ∘ J =ᶠ[𝓝 (g x)] A := ey
  exact (plotInvertible ct ry.1 ry.2).trans ((plotCongr (f := A ∘ g) (g := G ∘ J ∘ g) (ct.eventually ey.symm)).trans
    (singleTest hc (emb.continuous.continuousAt.comp (f := a.draw ∘ J ∘ g) (cb.comp ct)) dy.2).symm)

lemma Frame.zero (a : Frame k q d) (hy : p ∈ a.D) : height p = 0 ↔ wall (a.draw p) := by
  have u := (signSide true p).symm.trans (a.sides _ hy true)
  have v := (signSide false p).symm.trans (a.sides _ hy false)
  change height p ≤ 0 ↔ ‖(a.draw p).val.1‖ ≤ 1/2 at u
  change 0 ≤ height p ↔ 1/2 ≤ ‖(a.draw p).val.1‖ at v
  exact ⟨fun h => le_antisymm (u.mp h.le) (v.mp h.ge),
    fun h => le_antisymm (u.mpr (le_of_eq h)) (v.mpr (ge_of_eq h))⟩

structure Stage (W : CornerManifold (d+1) X) (f : Z k q → X)
    (e : Z k q ≃ₜ Z k q) : Prop where
  fixed : ∀ z, ¬ innerZone z → e z = z
  face : ∀ z, wall z → e z = z
  sides : ∀ z b, side b z ↔ side b (e z)
  half : ∀ z, HalfAt W (f ∘ e) z
  off : ∀ z, ¬ wall z → GoodAt W (f ∘ e) z

variable {e : Z k q ≃ₜ Z k q} {B : E d → Z k q}

lemma Stage.data (st : Stage W f e) (hp : p ∈ a.D) (hz : height p = 0)
    (inj : ∃ U ∈ 𝓝 p, InjOn B U)
    (near : ∀ᶠ y in 𝓝 p, Param W f B y ∧ (height y = 0 → B y = a.draw y) ∧
        ∀ b, Side b y ↔ side b (B y)) :
    let J := a.read ∘ e.symm ∘ B
    (∀ b, HalfData (conjugate b J) (reflect b d p)) ∧
    (GoodAt W (f ∘ e) (a.draw p) → Nice J p) ∧
    (e ∘ a.draw ∘ J =ᶠ[𝓝 p] B) := by
  intro J
  have fix : ∀ᶠ y in 𝓝 p, height y = 0 → J y = y := by
    filter_upwards [near,a.op.eventually_mem hp] with y hy dy h
    unfold J
    simp only [Function.comp_apply,hy.2.1 h,e.symm_apply_eq.mpr
      (st.face _ ((a.zero dy).mp h)).symm,a.inv _ dy]
  have t : Tendsto (e.symm ∘ B) (𝓝 p) (𝓝 (a.draw p)) := by
    have c := e.symm.continuous.continuousAt.comp near.self_of_nhds.1.1
    simpa only [Function.comp_apply,near.self_of_nhds.2.1 hz,
      e.symm_apply_eq.mpr (st.face _ ((a.zero hp).mp hz)).symm] using c.tendsto
  have loc := t.eventually (a.localInv hp).1
  have eq : e ∘ a.draw ∘ J =ᶠ[𝓝 p] B := loc.mono fun y hy =>
    (congrArg e hy.2).trans (e.apply_symm_apply _)
  have cj : ∀ᶠ y in 𝓝 p, ContinuousAt J y := by
    filter_upwards [loc,near] with y hy ny
    have c := (a.localInv hy.1).2
    rw [hy.2] at c
    exact c.comp (e.symm.continuous.continuousAt.comp ny.1.1)
  obtain ⟨U,hu,iu⟩ := inj
  have ij : ∃ U ∈ 𝓝 p, InjOn J U :=
    ⟨_,eq.and hu,fun y hy z hz' h => iu hy.2 hz'.2 (hy.1.symm.trans
      ((congrArg (e ∘ a.draw) h).trans hz'.1))⟩
  have sign : ∀ᶠ y in 𝓝 p, ∀ b, Side b y ↔ Side b (J y) := by
    filter_upwards [near,loc,eq] with y hy dy ey b
    exact (hy.2.2 b).trans ((show side b (B y) ↔ side b (a.draw (J y)) by rw [st.sides (a.draw (J y)),show e (a.draw (J y)) = B y from ey]).trans (a.sides _ dy.1 b).symm)
  have jp := fix.self_of_nhds hz
  have testsJ {m} {s : Set (ModelData.Euclidean m)} (g : s → E d) (x : s) (ex : g x = p)
      (c : ContinuousAt g x) (h : GoodAt W (f ∘ e) (a.draw p) ∨ ∃ b, ∀ᶠ y in 𝓝 x, Side b (g y)) :
      Plot g x ↔ Plot (J ∘ g) x := by
    subst p
    have cg := cj.self_of_nhds.comp c
    have dx : J (g x) ∈ a.D := jp.symm ▸ hp
    have cd := (a.cont dx).comp (f := J ∘ g) cg
    have fe : e ∘ a.draw ∘ J ∘ g =ᶠ[𝓝 x] B ∘ g := c.eventually eq
    refine (near.self_of_nhds.1.2 g x rfl c).trans ((testsEq
      (W := W) (fe.fun_comp f)).symm.trans (Iff.symm ?_))
    refine (a.plots (J ∘ g) x dx cg).trans ?_
    rcases h with good|⟨b,hs⟩
    · exact good m s _ x (congrArg a.draw jp)
    apply st.half _ _ x rfl cd b
    filter_upwards [c.eventually sign,c.eventually loc,hs] with y sy ly hy
    exact (a.sides _ ly.1 b).mp ((sy b).mp hy)
  exact ⟨fun b => halfDataOfTests hz cj ij fix sign b
    (fun _ _ g x ex c hs => testsJ g x ex c (.inr ⟨b,hs⟩)),
    fun good => niceOfPlot ((testsJ Subtype.val ⟨p,mem_univ _⟩ rfl
      continuous_subtype_val.continuousAt (.inl good)).mp (plotId _ _)),eq⟩

lemma Frame.lift (a : Frame k q d) {C : Set (E d)} (cc : IsCompact C)
    (sub : C ⊆ a.D) {H : E d ≃ₜ E d} (fix : EqOn H id (interior C)ᶜ) :
    ∃ L : Z k q ≃ₜ Z k q, (∀ z ∉ a.draw '' C, L z = z) ∧
      ∀ y ∈ a.D, L (a.draw y) = a.draw (H y) := by
  have incl := interior_subset.trans sub
  have rev : EqOn H.symm id (interior C)ᶜ := fun y hy => H.symm_apply_eq.mpr (fix hy).symm
  let T : a.D ≃ₜ a.D := {
    toFun := fun y => ⟨H y.val,Flat.invariant incl fix y.property⟩
    invFun := fun y => ⟨H.symm y.val,Flat.invariant incl rev y.property⟩
    left_inv := fun y => Subtype.ext (H.symm_apply_apply y.val)
    right_inv := fun y => Subtype.ext (H.apply_symm_apply y.val)
    continuous_toFun := (H.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (H.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have ck : IsCompact ((Subtype.val : a.D → E d) ⁻¹' C) := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [image_preimage_eq_of_subset (by rwa [Subtype.range_coe])]
    exact cc
  obtain ⟨L,e,out⟩ := alignOpen a.emb (a.emb.comp T.isOpenEmbedding) ck
    (fun y hy => congrArg a.draw (fix (fun h => hy (show y.val ∈ C from interior_subset h))))
    (T.surjective.range_comp _).symm
  refine ⟨L,fun z hz => out ?_,fun y hy => congrFun e ⟨y,hy⟩⟩
  rintro ⟨y,hy,ey⟩
  exact hz ⟨_,hy,ey⟩

variable {H : E d ≃ₜ E d} {β : E d → ℝ} {C : Set (E d)} {L : Z k q ≃ₜ Z k q}

lemma compareSide {J : E d → E d} (co : Correction J β (interior C) H)
    (b : Bool) (y : E d) : Side b y ↔ Side b (H y) := by
  refine ⟨co.side _ _,fun h => ?_⟩
  by_contra hn
  have z : height (H y) = 0 := by
    cases b
    · exact le_antisymm ((signSide true _).mp (co.side true y ((signSide true _).mpr
        (le_of_not_ge hn)))) h
    exact le_antisymm ((signSide true _).mp h) (co.side false y
      (le_of_not_ge (fun he => hn ((signSide true _).mpr he))))
  exact hn ((H.injective (co.zero _ z)) ▸ h)

lemma flatTest (st : Stage W f e) (dp : p ∈ a.D)
    (inj : ∃ U ∈ 𝓝 p, InjOn B U)
    (near : ∀ᶠ y in 𝓝 p, Param W f B y ∧ (height y = 0 → B y = a.draw y) ∧
        ∀ b, Side b y ↔ side b (B y))
    (bd : ∀ y, β y ∈ Icc (0:ℝ) 1) (cb : ContDiff ℝ ∞ β)
    (co : Correction (a.read ∘ e.symm ∘ B) β (interior C) H)
    {g : s → E d} (ex : g x = p) (cg : ContinuousAt g x) (dh : H p ∈ a.D)
    (cond : (∃ b, ∀ᶠ t in 𝓝 x, Side b (g t)) ∨
      GoodAt W (f ∘ e) (a.draw p) ∨ β =ᶠ[𝓝 p] 1) :
    Plot g x ↔ tests (cornerAtlas W) s (f ∘ e ∘ a.draw ∘ H ∘ g) x := by
  subst p
  have ch := H.continuous.continuousAt.comp cg
  have cd := (a.cont dh).comp (f := H ∘ g) ch
  by_cases hs : ∃ b, ∀ᶠ t in 𝓝 x, Side b (g t)
  · obtain ⟨b,hb⟩ := hs
    refine (co.plots s g x b hb).trans ((a.plots (H ∘ g) x dh ch).trans
      (st.half _ _ x rfl cd b ?_))
    filter_upwards [ch.eventually (a.op.eventually_mem dh),hb] with t dt ht
    exact (a.sides _ dt b).mp (co.side _ _ ht)
  have hz : height (g x) = 0 := by
    rcases lt_trichotomy (height (g x)) 0 with h|h|h
    · exact (hs ⟨true,((continuous_height.continuousAt.comp cg).eventually
        (gt_mem_nhds h)).mono fun _ h' => (signSide true _).mpr (le_of_lt h')⟩).elim
    · exact h
    exact (hs ⟨false,((continuous_height.continuousAt.comp cg).eventually
      (lt_mem_nhds h)).mono fun _ h' => le_of_lt h'⟩).elim
  obtain ⟨data,nice,eq⟩ := st.data dp hz inj near
  rcases cond.resolve_left hs with good|one
  · have hd : HalfData (a.read ∘ e.symm ∘ B) (g x) := data false
    exact (co.full cb bd cg hz hd (nice good)).trans ((a.plots (H ∘ g) x dh ch).trans
      (good m s _ x (congrArg a.draw (co.zero _ hz))))
  refine (near.self_of_nhds.1.2 g x rfl cg).trans (testsEq ?_)
  filter_upwards [cg.eventually one,cg.eventually (co.germ _ hz),cg.eventually eq]
    with t ht et jt
  have ht' : H (g t) = (a.read ∘ e.symm ∘ B) (g t) := by
    rw [et,blend,show β (g t) = 1 from ht,one_smul,add_sub_cancel]
  exact congrArg f (jt.symm.trans (congrArg (e ∘ a.draw) ht'.symm))

def Improves (W : CornerManifold (d+1) X) (f : Z k q → X) (V : Set (Z k q)) :=
  ∀ e, Stage W f e → ∃ e', Stage W f e' ∧
    ∀ z, GoodAt W (f ∘ e) z ∨ z ∈ V → GoodAt W (f ∘ e') z

lemma improve (emb : IsEmbedding f) (cc : IsCompact C) (sub : C ⊆ a.D)
    (inj : ∀ p ∈ C, ∃ U ∈ 𝓝 p, InjOn B U)
    (near : ∀ p ∈ C, ∀ᶠ y in 𝓝 p, Param W f B y ∧ (height y = 0 → B y = a.draw y) ∧
        ∀ b, Side b y ↔ side b (B y))
    (bd : ∀ y, β y ∈ Icc (0:ℝ) 1) (cb : ContDiff ℝ ∞ β)
    (supp : tsupport β ⊆ interior C) (compact : HasCompactSupport β) :
    Improves W f (a.draw '' {p ∈ C | β =ᶠ[𝓝 p] 1}) := by
  intro e st
  obtain ⟨H,co⟩ := correction (a.read ∘ e.symm ∘ B) β bd cb isOpen_interior supp compact
    (by
      intro b y hy hm
      have h : reflect b d y ∈ C := interior_subset (supp hm)
      have zero : height (reflect b d y) = 0 := by
        cases b; exact hy; exact neg_eq_zero.mpr hy
      have data := (st.data (sub h) zero (inj _ h) (near _ h)).1 b
      rwa [twice] at data)
  obtain ⟨L,out,act⟩ := a.lift cc sub co.out
  have hd := Flat.invariant (interior_subset.trans sub) co.out
  have iso := emb.comp (L.trans e).isEmbedding
  have check : ∀ ⦃m⦄ ⦃s : Set (ModelData.Euclidean m)⦄ (g : s → Z k q) (x : s),
      ContinuousAt g x →
      ((∃ b, ∀ᶠ y in 𝓝 x, side b (g y)) ∨ GoodAt W (f ∘ e) (g x) ∨
        g x ∈ a.draw '' {p ∈ C | β =ᶠ[𝓝 p] 1}) →
      (shellPlots k q s g x ↔ tests (cornerAtlas W) s (f ∘ L.trans e ∘ g) x) := by
    intro m s g x cg cond
    by_cases h : g x ∈ a.draw '' C
    · obtain ⟨p,hp,ex⟩ := h
      have dp := sub hp
      have ct : Tendsto g (𝓝 x) (𝓝 (a.draw p)) := by rw [ex]; exact cg
      let u := a.read ∘ g
      have ux : u x = p := (congrArg a.read ex.symm).trans (a.inv _ dp)
      have cu : ContinuousAt u x := by
        rw [ContinuousAt,ux]
        exact (a.localInv dp).2.comp ct
      have loc := ct.eventually (a.localInv dp).1
      have eu : a.draw ∘ u =ᶠ[𝓝 x] g := loc.mono fun _ h => h.2
      have ed : u x ∈ a.D := ux.symm ▸ dp
      have cg' := (a.cont ed).comp (f := u) cu
      have iz := a.zone _ ed
      have iz' : innerZone (g x) := ex ▸ a.zone _ dp
      have same : shellPlots k q s g x ↔ shellPlots k q s (a.draw ∘ u) x := by
        rw [shellTest cg iz',shellTest cg' iz]
        exact (ambientEq (i := Subtype.val) (g := a.draw ∘ u)
          (eu.fun_comp Subtype.val)).symm
      refine same.trans ((a.plots u x ed cu).symm.trans
        ((flatTest st dp (inj _ hp) (near _ hp) bd cb co ux cu (hd dp) ?_).trans (testsEq ?_)))
      · rcases cond with ⟨b,hb⟩|good|⟨v,⟨hv,hβ⟩,ev⟩
        · left
          refine ⟨b,?_⟩
          filter_upwards [loc,hb] with y hy by'
          exact (a.sides _ hy.1 b).mpr (hy.2.symm ▸ by')
        · exact .inr (.inl (ex.symm ▸ good))
        · have vp := (a.inv v (sub hv)).symm.trans ((congrArg a.read ev).trans ux)
          exact .inr (.inr (vp ▸ hβ))
      filter_upwards [loc] with y hy
      exact congrArg (f ∘ e) ((act _ hy.1).symm.trans (congrArg L hy.2))
    have cl := (cc.image_of_continuousOn (show ContinuousOn a.draw C from fun y hy =>
      (a.cont (sub hy)).continuousWithinAt)).isClosed
    have eq : L ∘ g =ᶠ[𝓝 x] g :=
      (cg.eventually (cl.isOpen_compl.eventually_mem h)).mono fun _ hy => out _ hy
    refine Iff.trans ?_ (testsEq (W := W) (eq.symm.fun_comp (f ∘ e)))
    rcases cond with ⟨b,hb⟩|good|⟨y,hy,ey⟩
    · exact st.half _ g x rfl cg b hb
    · exact good m s g x rfl
    exact (h ⟨y,hy.1,ey⟩).elim
  have imp : ∀ z, GoodAt W (f ∘ e) z ∨ z ∈ a.draw '' {p ∈ C | β =ᶠ[𝓝 p] 1} →
      GoodAt W (f ∘ L.trans e) z := by
    intro z h m s g x ex
    subst z
    by_cases c : ContinuousAt g x
    · exact check g x c (.inr h)
    exact iff_of_false (fun t => c t.1) (fun t => c (iso.isInducing.continuousAt_iff.mpr t.1))
  refine ⟨L.trans e,⟨?_,?_,?_,?_,fun z hz => imp z (.inl (st.off z hz))⟩,imp⟩
  · intro z hz
    have nn : z ∉ a.draw '' C := by
      rintro ⟨y,hy,rfl⟩
      exact hz (a.zone _ (sub hy))
    exact (congrArg e (out z nn)).trans (st.fixed z hz)
  · intro z hz
    suffices L z = z from (congrArg e this).trans (st.face z hz)
    by_cases h : z ∈ a.draw '' C
    · obtain ⟨y,hy,rfl⟩ := h
      exact (act y (sub hy)).trans (congrArg a.draw (co.zero _ ((a.zero (sub hy)).mpr hz)))
    exact out _ h
  · intro z b
    refine Iff.trans ?_ (st.sides (L z) b)
    by_cases h : z ∈ a.draw '' C
    · obtain ⟨y,hy,rfl⟩ := h
      rw [act _ (sub hy)]
      exact (a.sides _ (sub hy) b).symm.trans ((compareSide co b y).trans
        (a.sides _ (hd (sub hy)) b))
    rw [out z h]
  · intro z m s g x _ cg b hs
    exact check g x cg (.inl ⟨b,hs⟩)

lemma coverWall (dim : k+q=d+1) (emb : IsEmbedding f) (halves : ∀ z, HalfAt W f z)
    {K : Set (Z k q)} (ck : IsCompact K) (sub : K ⊆ {z | wall z ∧ ‖z.val.2‖ < 1}) :
    Improves W f K := by
  apply ck.induction_on (p := Improves W f)
  · exact fun e st => ⟨e,st,fun _ h => h.resolve_right id⟩
  · intro V U h hu e st
    obtain ⟨e',st',imp⟩ := hu e st
    exact ⟨e',st',fun z hz => imp z (hz.imp_right (@h z))⟩
  · intro V U hv hu e st
    obtain ⟨e',st',imp⟩ := hv e st
    obtain ⟨e'',st'',imp'⟩ := hu e' st'
    refine ⟨e'',st'',fun z hz => imp' z ?_⟩
    rcases hz with h|h|h
    · exact .inl (imp z (.inl h))
    · exact .inl (imp z (.inr h))
    exact .inr h
  intro z hz
  obtain ⟨a,p,dp,rfl,zp⟩ := frameExists dim z (sub hz).1 (sub hz).2
  obtain ⟨B,⟨U,hu,inj⟩,near⟩ := prepare emb halves dp zp
  obtain ⟨C,cc,pc,sc⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (inter_mem (a.op.mem_nhds dp) (inter_mem hu near)))
  obtain ⟨r,hr,sr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds pc)
  let β : ContDiffBump p := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have supp : tsupport β ⊆ interior C := by rw [β.tsupport_eq]; exact sr
  refine ⟨_,mem_nhdsWithin_of_mem_nhds ?_,improve emb cc (fun y hy =>
    (interior_subset (sc hy)).1) (B := B) (fun y hy => ⟨U,?_,inj⟩) (fun y hy => ?_)
    (fun y => ⟨β.nonneg,β.le_one⟩) β.contDiff supp β.hasCompactSupport⟩
  · filter_upwards [(a.localInv dp).1,(a.localInv dp).2.eventually
      (mem_interior_iff_mem_nhds.mp pc),(a.localInv dp).2.eventually
      (eventually_eventually_nhds.mpr β.eventuallyEq_one)] with y hy cy by'
    exact ⟨a.read y,⟨cy,by'⟩,hy.2⟩
  · exact mem_of_superset (mem_interior_iff_mem_nhds.mp (sc hy)) (fun _ h => h.2.1)
  · exact mem_of_superset (mem_interior_iff_mem_nhds.mp (sc hy)) (fun _ h => h.2.2)

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles.Wall

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles
open JointTopology HandleData Set Topology SmoothManifolds.CornerData
open IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles.Wall

theorem wall_smoothing : wall_smoothingSpec := by
  intro X _ _ d k q _ _ dim W f emb K ck sub good lo hi
  have half := initHalf (W := W) (f := f) (K := K) sub good (by
    intro b
    cases b
    · exact hi
    exact lo)
  have st : Stage W f (Homeomorph.refl _) :=
    ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => Iff.rfl,half,
      fun z hz => good z (fun h => hz (sub h).1)⟩
  obtain ⟨e,he,imp⟩ := coverWall dim emb half ck sub _ st
  refine ⟨e,fun z hz => he.fixed z (fun h => ?_),fun z => imp z ?_⟩
  · exact hz.elim h.1.not_ge h.2.not_ge
  · by_cases hz : z ∈ K
    · exact .inr hz
    exact .inl (good z hz)

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles
