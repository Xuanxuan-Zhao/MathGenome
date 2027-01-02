import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Rounding
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LowerBatchPair
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LowerFramedMeridians
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAbsorbLowerStrip
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SIsolateLower
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.AtlasComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PairedLowerLinks
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLayerRetract
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace IndexGeometry.TOP08.PairedLowerLinks
open Geometry JointTopology Set PairedLowerSpec
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open P202Specs.SpheresDisks

variable {d k q n : ℕ} {L N : HandleData.Closed.{0} d}
  {W Y : Body.{0} (d+1)} {F : Face W L} {G : Face Y N}

theorem injectiveExtension {H : Face W L} {K : Face Y L} {j}
    (ext : Extension H K j) : Function.Injective j := by
  cases ext with
  | skip => exact Function.injective_id
  | strip _ s _ _ => exact s.oldEmb.2.1

theorem orderExists (P : HandleLayer F G k q)
    (lo : Fin n ≃ {m // m ∈ P.marks}) : Nonempty (Order P lo) := by
  let push : Mark L P.cut k q → Mark L Y k q := fun m => (m.1,P.afterStrip ∘ m.2)
  have inj : Function.Injective P.afterStrip := injectiveExtension P.extension
  have hp : Function.Injective push := by
    intro x y h
    exact Prod.ext (congrArg (fun m : Mark L Y k q => m.1) h) (funext fun z => inj (congrFun (congrArg Prod.snd h) z))
  let lift : {m // m ∈ P.marks} → {m // m ∈ blocks P} :=
    fun m => ⟨push m.val,List.mem_map.mpr ⟨m.val,m.property,rfl⟩⟩
  have bij : Function.Bijective lift := by
    constructor
    · exact fun _ _ h => Subtype.ext (hp (congrArg Subtype.val h))
    · intro x
      obtain ⟨m,hm,e⟩ := List.mem_map.mp x.property
      exact ⟨⟨m,hm⟩,Subtype.ext e⟩
  let hi := lo.trans (Equiv.ofBijective lift bij)
  let l := P.marks.attach.map lo.symm
  have cut : l.map (fun i => (lo i).val) = P.marks := by
    simp [l,List.map_map,Function.comp_def]
    exact List.attach_map_subtype_val _
  refine ⟨⟨hi,fun i => rfl,l,cut,?_⟩⟩
  change l.map (push ∘ fun i => (lo i).val) = P.marks.map push
  rw [← List.map_map,cut]

theorem stripEquation (P : HandleLayer F G k q) (s : Strip P)
    (lo : Fin n ≃ {m // m ∈ P.marks}) (o : Order P lo)
    (b : Fin n → Framing N q k)
    (swap : ∀ i z, P.outgoing.map ((b i).a z) = (lo i).val.2 (free z)) (i z) :
    s.layer.strip ((b i).a z,0) = (o.hi i).val.2 (free z) := by
  rw [s.layer.bottom,s.foot,s.old,swap,o.push]
  rfl

namespace Polar
open scoped ContDiff Topology
open Filter

variable (s : V q ≃ₗᵢ[ℝ] WithLp 2 (ℝ × V (q-1)))

def split : V q ≃L[ℝ] (ℝ × V (q-1)) :=
  s.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (V (q-1)))

def polar (p : V k × V q) : V k × V (q-1) :=
  ((2 + (split s p.2).1) • p.1,(split s p.2).2)

def decode (p : V k × V (q-1)) : V k × V q :=
  (‖p.1‖⁻¹ • p.1,(split s).symm (‖p.1‖ - 2,p.2))

def region (k q : ℕ) : Set (V k × V (q-1)) := {p | p.1 ≠ 0}

theorem smooth : ContDiff ℝ ∞ (polar (k := k) s) := by
  have h := (split s).contDiff (n := ∞) |>.comp (contDiff_snd (E := V k))
  exact (contDiff_const.add h.fst).smul contDiff_fst |>.prodMk h.snd

theorem inverseSmooth : ContDiffOn ℝ ∞ (decode s) (region k q) := by
  have hn : ContDiffOn ℝ ∞ (fun p : V k × V (q-1) => ‖p.1‖) (region k q) :=
    contDiffOn_fst.norm ℝ (fun _ h => h)
  exact ((hn.inv fun _ h => norm_ne_zero_iff.mpr h).smul contDiffOn_fst).prodMk
    ((split s).symm.contDiff.comp_contDiffOn ((hn.sub contDiffOn_const).prodMk contDiffOn_snd))

def point (z : Wall k q) := (z.1.val,z.2.val)
theorem radius (z : Wall k q) : 0 < 2 + (split s z.2.val).1 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (s z.2.val)
  rw [s.norm_map,Real.norm_eq_abs,sq_abs] at h
  change ‖z.2.val‖ ^ 2 = (split s z.2.val).1 ^ 2 + ‖(split s z.2.val).2‖ ^ 2 at h
  nlinarith [z.2.property,norm_nonneg z.2.val,sq_nonneg ‖(split s z.2.val).2‖]

theorem radial (z : Wall k q) : ‖(polar s (point z)).1‖ = 2 + (split s z.2.val).1 := by
  simp only [polar,point,norm_smul,Real.norm_eq_abs,abs_of_pos (radius s z),z.1.property,mul_one]

theorem valid (z : Wall k q) : polar s (point z) ∈ region k q := by
  apply norm_pos_iff.mp
  rw [radial]
  exact radius s z

theorem inverse (z : Wall k q) : decode s (polar s (point z)) = point z := by
  unfold decode
  rw [radial]
  simp [polar,point,inv_smul_smul₀ (radius s z).ne']

theorem plots (z : Wall k q) :
    matchesAt (wallPlots k q) (ambient id) (polar s ∘ point) z := by
  intro m D f x _
  change Atlas.Plot (point ∘ f) x ↔ Atlas.Plot ((polar s ∘ point) ∘ f) x
  constructor
  · intro h
    exact h.comp isOpen_univ (mem_univ _) (smooth (k := k) s).contDiffOn Filter.EventuallyEq.rfl
  · intro h
    exact h.comp (isOpen_ne_fun continuous_fst continuous_const) (valid s (f x))
      (inverseSmooth s) (Filter.Eventually.of_forall fun y => inverse s (f y))

theorem embedding : Topology.IsEmbedding (polar (k := k) s ∘ point) := by
  let : CompactSpace (HandleData.Sphere k) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0 : V k) 1
  let : CompactSpace (HandleData.Disk q) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.closedBall] using! isCompact_closedBall (0 : V q) 1
  have cp : Continuous (point (k := k) (q := q)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  apply Topology.IsClosedEmbedding.isEmbedding
  apply ((smooth (k := k) s).continuous.comp cp).isClosedEmbedding
  intro x y e
  have eq := (inverse s x).symm.trans ((congrArg (decode s) e).trans (inverse s y))
  exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))

def framing (h : k + q = d + 1) (c : V k × V (q-1) → L.X)
    (hc : openProduct (ambient id) (charts L.smooth) c) : Framing L k q where
  dim := h
  a := c ∘ polar s ∘ point
  emb := hc.1.isEmbedding.comp (embedding s)
  smooth z := by
    intro m D f x hx
    exact (plots s z _ _ _ _ hx).trans (hc.2 _ _ _ ((polar s ∘ point) ∘ f) _ rfl)

theorem round (hq : 1 ≤ q) (h : 2 + q = d + 1) (c : V 2 × V (q-1) → L.X)
    (hc : openProduct (ambient id) (charts L.smooth) c) :
    ∃ (a : Framing L 2 q) (r : HandleData.Sphere q) (e : C(disk 2,L.X))
      (R : RoundFoot a r e), R.chart = c := by
  let E := WithLp 2 (ℝ × V (q-1))
  have dim : Module.finrank ℝ E = q := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × V (q-1))).finrank_eq]
    simp [V]
    omega
  let S := ((stdOrthonormalBasis ℝ E).reindex (finCongr dim)).repr.symm
  let u : E := WithLp.toLp 2 (-1,0)
  have unit : ‖S.symm u‖ = 1 := by
    rw [S.symm.norm_map]
    have hh := WithLp.prod_norm_sq_eq_of_L2 u
    change ‖u‖ ^ 2 = ‖(-1 : ℝ)‖ ^ 2 + ‖(0 : V (q-1))‖ ^ 2 at hh
    rw [norm_neg,norm_one,norm_zero] at hh
    nlinarith [norm_nonneg u]
  let e : C(disk 2,L.X) := ⟨fun x => c (x.val,0),
    hc.1.continuous.comp (continuous_subtype_val.prodMk continuous_const)⟩
  refine ⟨framing S h c hc,⟨_,unit⟩,e,⟨S,?_,c,hc,fun _ => rfl,fun _ => rfl⟩,rfl⟩
  change (S (S.symm u)).ofLp = _
  rw [S.apply_symm_apply]
end Polar

namespace Charts
open scoped Topology ContDiff Manifold
open Filter SmoothManifolds GEO12.Atlas GEO12.Support.AtlasComparison

def base (B : IncomingManifold) : HandleData.Closed.{0} B.M.dim where
  X := B.M
  kind := B.M.kind
  smooth := B.M.presentation
  closed := ⟨B.closed.1,(Atlas.boundary B.M).symm.trans B.closed.2⟩

variable {M : Space}
abbrev coord (p : M) := extChartAt M.model p

theorem atChart (p : M) {m : ℕ} {s : Set (ModelData.Euclidean m)} {x : s}
    (g : s → M) (hg : g x ∈ (coord p).source) (hc : ContinuousAt g x) :
    charts M.presentation s g x ↔ Atlas.Plot (coord p ∘ g) x := by
  have hs : g x ∈ (chart M p).source := by simpa only [coord,extChartAt_source] using hg
  constructor
  · intro h
    unfold Atlas.Plot coord
    simp only [Function.comp_def,extValue]
    exact h.2 (chart M p) (M.compatible (chart_mem_atlas _ p)) hs
  intro h
  refine ⟨hc,?_⟩
  intro c hmem hsrc
  have hi := (maps M M id).mp contMDiff_id
  obtain ⟨U,ho,hu,H,hd,he⟩ := (hi (g x)).2 (chart M p) (M.compatible (chart_mem_atlas _ p))
    c hmem hs hsrc
  change (chart M p (g x)).val ∈ U at hu
  rw [← extValue] at hu
  apply h.comp ho hu hd
  filter_upwards [hc.eventually he] with y hy
  simpa only [coord,Function.comp_apply,extValue,id_eq] using hy

theorem invOpen (p : M) {s : Set (ModelData.Euclidean M.dim)} (hs : IsOpen s)
    (sub : s ⊆ (coord p).target) : IsOpen ((coord p).symm '' s) := by
  have eq : (coord p).symm '' s = (coord p).source ∩ (coord p) ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(coord p).map_target (sub hy),by
        rw [mem_preimage,(coord p).right_inv (sub hy)]
        exact hy⟩
    · rintro ⟨hx,h⟩
      exact ⟨_,h,(coord p).left_inv hx⟩
  rw [eq]
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,h⟩
  exact inter_mem (by
    unfold coord at *
    rw [extChartAt_source] at hx ⊢
    exact (chart M p).open_source.mem_nhds hx)
    ((continuousAt_extChartAt' hx).preimage_mem_nhds (hs.mem_nhds h))

theorem ballChart (p : M) (a : V M.dim ≃L[ℝ] ModelData.Euclidean M.dim)
    (c : V M.dim) (r : ℝ) (hr : 0 < r)
    (sub : Metric.ball c r ⊆ a ⁻¹' (coord p).target)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] V M.dim) :
    openProduct (ambient id) (charts M.presentation)
      ((coord p).symm ∘ a ∘ OpenPartialHomeomorph.univBall c r ∘ e) := by
  let b := OpenPartialHomeomorph.univBall c r
  have hb : ∀ x, x ∈ b.source := by simp [b,OpenPartialHomeomorph.univBall_source]
  have mem (x) : b x ∈ Metric.ball c r := by
    rw [← OpenPartialHomeomorph.univBall_target c hr]
    exact b.map_source (hb _)
  have ho := a.toHomeomorph.isOpenEmbedding.comp ((b.isOpenEmbedding (OpenPartialHomeomorph.univBall_source ..)).comp
    e.toHomeomorph.isOpenEmbedding)
  have hcont : Continuous ((coord p).symm ∘ a ∘ b ∘ e) := continuous_iff_continuousAt.mpr
    fun x => (continuousAt_extChartAt_symm'' (sub (mem (e x)))).comp (f := a ∘ b ∘ e) ho.continuous.continuousAt
  constructor
  · refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      hcont (fun x y h => ho.injective ((coord p).symm.injOn (sub (mem (e x))) (sub (mem (e y))) h)) ?_
    intro s hs
    rw [Set.image_comp]
    apply invOpen p (ho.isOpenMap _ hs)
    rintro _ ⟨x,_,rfl⟩
    exact sub (mem (e x))
  intro z m s g x _
  let f := (coord p).symm ∘ a ∘ b ∘ e
  have eq (y) : coord p (f (g y)) = a (b (e (g y))) := (coord p).right_inv (sub (mem (e (g y))))
  change Atlas.Plot g x ↔ charts M.presentation s (f ∘ g) x
  constructor
  · intro h
    apply (atChart p (x := x) (f ∘ g) ((coord p).map_target (sub (mem (e (g x)))))
      (hcont.continuousAt.comp h.cont)).mpr
    exact h.comp isOpen_univ (mem_univ _)
      (show ContDiff ℝ ∞ (a ∘ b ∘ e) from a.contDiff.comp
        ((OpenPartialHomeomorph.contDiff_univBall (c := c) (r := r)).comp e.contDiff)).contDiffOn
      (Eventually.of_forall fun y => (eq y).symm)
  · intro h
    have ht := (atChart p (x := x) (f ∘ g) ((coord p).map_target (sub (mem (e (g x))))) h.1).mp h
    have ht' : Atlas.Plot (b ∘ e ∘ g) x := by
      apply ht.comp isOpen_univ (mem_univ _) a.symm.contDiff.contDiffOn
      apply Eventually.of_forall
      intro y
      change a.symm (coord p (f (g y))) = b (e (g y))
      rw [eq,a.symm_apply_apply]
    apply ht'.comp Metric.isOpen_ball (mem (e (g x)))
      (e.symm.contDiff.comp_contDiffOn
        (OpenPartialHomeomorph.contDiffOn_univBall_symm (c := c) (r := r)))
    exact Eventually.of_forall fun y =>
      (congrArg e.symm (b.left_inv (hb (e (g y))))).trans (e.symm_apply_apply _)

theorem balls (hd : 0 < d) (n : ℕ) {U : Set (V d)} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ (c : Fin n → V d) (r : Fin n → ℝ), (∀ i, 0 < r i) ∧
      (∀ i, Metric.ball (c i) (r i) ⊆ U) ∧
      Pairwise fun i j => Disjoint (Metric.ball (c i) (r i)) (Metric.ball (c j) (r j)) := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨δ,hδ,sub⟩ := Metric.isOpen_iff.mp ho x hx
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let φ := OpenPartialHomeomorph.univBall x δ
  have emb := φ.isOpenEmbedding (OpenPartialHomeomorph.univBall_source ..)
  let c (i : Fin n) := φ (Infinite.natEmbedding (V d) i.val)
  have inj : Function.Injective c :=
    emb.injective.comp ((Infinite.natEmbedding (V d)).injective.comp Fin.val_injective)
  have mem (i) : c i ∈ U := by
    apply sub
    rw [← OpenPartialHomeomorph.univBall_target x hδ]
    exact φ.map_source (by simp [φ,OpenPartialHomeomorph.univBall_source])
  obtain ⟨D,hD,pair⟩ := (Set.finite_range c).t2_separation
  choose r hr h using fun i => Metric.isOpen_iff.mp (ho.inter (hD (c i)).2)
    (c i) ⟨mem i,(hD _).1⟩
  refine ⟨c,r,hr,fun i => (h i).trans inter_subset_left,?_⟩
  intro i j hij
  exact (pair (mem_range_self i) (mem_range_self j) (inj.ne hij)).mono
    ((h i).trans inter_subset_right) ((h j).trans inter_subset_right)

theorem family (M : Space) (p : M) (hd : 5 ≤ M.dim) (n : ℕ) :
    ∃ c : Fin n → V 2 × V (M.dim+1-2-1) → M,
      (∀ i, openProduct (ambient id) (charts M.presentation) (c i)) ∧
      Pairwise fun i j => Disjoint (range (c i)) (range (c j)) := by
  let a : V M.dim ≃L[ℝ] ModelData.Euclidean M.dim :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [V,ModelData.Euclidean])
  let e : (V 2 × V (M.dim+1-2-1)) ≃L[ℝ] V M.dim :=
    ContinuousLinearEquiv.ofFinrankEq (show Module.finrank ℝ (V 2 × V (M.dim+1-2-1)) = Module.finrank ℝ (V M.dim) by simp [V,Module.finrank_prod]; omega)
  let U := a ⁻¹' interior (coord p).target
  have hu : IsOpen U := isOpen_interior.preimage a.continuous
  have ne : U.Nonempty := by
    obtain ⟨x,hx⟩ := interior_extChartAt_target_nonempty M.model p
    exact ⟨a.symm x,by unfold U; rw [mem_preimage,a.apply_symm_apply]; exact hx⟩
  obtain ⟨c,r,hr,sub,dis⟩ := balls (by omega : 0 < M.dim) n hu ne
  have sub' (i) : Metric.ball (c i) (r i) ⊆ a ⁻¹' (coord p).target :=
    fun x h => show a x ∈ (coord p).target from interior_subset (sub i h)
  let b i := OpenPartialHomeomorph.univBall (c i) (r i)
  have mem (i x) : b i x ∈ Metric.ball (c i) (r i) := by
    rw [← OpenPartialHomeomorph.univBall_target (c i) (hr i)]
    exact (b i).map_source (by simp [b,OpenPartialHomeomorph.univBall_source])
  refine ⟨fun i => (coord p).symm ∘ a ∘ b i ∘ e,
    fun i => ballChart p a (c i) (r i) (hr i) (sub' i) e,?_⟩
  intro i j hij
  rw [Set.disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,eq⟩
  have eq' := a.injective ((coord p).symm.injOn
    (sub' j (mem j (e y))) (sub' i (mem i (e x))) eq)
  exact Set.disjoint_left.mp (dis hij) (mem i (e x)) (eq' ▸ mem j (e y))

theorem feet (B : IncomingManifold) (hd : 5 ≤ B.M.dim) (n : ℕ) :
    ∃ (a : Fin n → Framing (base B) 2 (B.M.dim+1-2))
      (r : Fin n → HandleData.Sphere (B.M.dim+1-2))
      (e : Fin n → C(disk 2,(base B).X))
      (R : ∀ i, RoundFoot (a i) (r i) (e i)),
      Pairwise fun i j => Disjoint (range (R i).chart) (range (R j).chart) := by
  let := B.connected
  obtain ⟨p⟩ := (inferInstance : Nonempty B.M)
  obtain ⟨c,hc,sep⟩ := family B.M p hd n
  choose a r e R eq using fun i => Polar.round (L := base B) (q := B.M.dim+1-2)
    (by omega) (by omega) (c i) (hc i)
  refine ⟨a,r,e,R,?_⟩
  intro i j hij
  rw [eq,eq]
  exact sep hij

end Charts

namespace Stages
open JointTopology.ReorderData.Lower

/-- Glue a parametrized cylinder to the outgoing end. The old body and the
whole cylinder are smooth up to their common boundary. -/
theorem extend (C : Cobordism L N) :
    ∃ (D : Cobordism L N) (s : Layer C.W D.W N),
      (∀ x, (s.foot x).val = C.outgoing.map x) ∧
      (∀ x, s.strip (x,1) = D.outgoing.map x) ∧
      s.old ∘ C.incoming.map = D.incoming.map := by
  obtain ⟨I,c,top⟩ := LowerBatchPair.initial N
  obtain ⟨l,_,_⟩ := DCollar.disjoint C.outgoing C.incoming C.separate.symm
  obtain ⟨r,_,_⟩ := cylinderCollar c
  obtain ⟨D,J,_,_⟩ := LowerBatchPair.joinAt C I l r
  have bot (x) : J.j (c.j (x,0)) = J.i (C.outgoing.map x) :=
    ((J.meet _ _).mpr ⟨x,rfl,(c.base x).symm⟩).symm
  have meet (z) : J.j (c.j z) ∈ range J.i ↔ z.2 = 0 := by
    rcases z with ⟨x,t⟩
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨a,_,e⟩ := (J.meet _ _).mp hy
      exact congrArg Prod.snd (c.product.1.1.injective (e.symm.trans (c.base a).symm))
    · rintro (h : t = 0)
      subst t
      exact ⟨_,(bot x).symm⟩
  have whole : range (J.j ∘ c.j) ∪ range J.i = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨y,rfl⟩ := J.sur x
    cases y with
    | inl y => exact Or.inr ⟨y,rfl⟩
    | inr y =>
      obtain ⟨p,rfl⟩ := c.product.2 y
      exact Or.inl ⟨p,rfl⟩
  have last (z) : J.j (c.j z) ∈ JointTopology.boundary D.W.smooth ↔ z.2 = 1 := by
    have off : J.j (c.j z) ∉ range D.incoming.map := by
      rw [J.bot]
      rintro ⟨x,h⟩
      obtain ⟨u,hu,_⟩ := (J.meet _ _).mp h
      exact separateEnds C x ⟨u,hu⟩
    have bd : JointTopology.boundary D.W.smooth \ range D.incoming.map =
        range D.outgoing.map := C3_1.unused (C3_1.swap D)
    have h := Set.ext_iff.mp bd (J.j (c.j z))
    rw [mem_sdiff, and_iff_left off, J.top, range_comp, J.emb.injective.mem_set_image, ← c.top] at h
    rw [h]
    constructor
    · rintro ⟨x,hx⟩
      exact (congrArg Prod.snd (c.product.1.1.injective hx)).symm
    · exact fun ht => ⟨z.1,congrArg c.j (Prod.ext rfl ht.symm)⟩
  let := N.closed.1
  let s : Layer C.W D.W N := {
    old := J.i
    foot := C.outgoing.incl
    clopen := C.outgoing.components
    footEmb := (C3_1.faceParam C.outgoing).embedding
    oldEmb := J.left
    strip := J.j ∘ c.j
    stripEmb := J.emb.comp c.product.1.1.isEmbedding
    product := fun _ _ _ g x _ => (c.product.1.2 _ _ _ g x rfl).trans
      (J.jp _ _ _ (c.j ∘ g) x rfl)
    bottom := bot
    meet := meet
    cover := whole
    top := last }
  exact ⟨D,s,fun _ => rfl,fun x => (congrArg J.j (top x)).trans (congrFun J.top x).symm,
    J.bot.symm⟩

/-- A proper inclusion excludes the identity case of an extension. -/
theorem stripOfProper {A : Face W N} {B : Face Y N} {f : W.X → Y.X}
    (e : Extension A B f) (proper : ¬ Function.Surjective f) :
    ∃ s : Layer W Y N, s.old = f ∧ (∀ x, (s.foot x).val = A.map x) ∧
      ∀ x, s.strip (x,1) = B.map x := by
  cases e with
  | skip => exact (proper Function.surjective_id).elim
  | strip _ s foot top => exact ⟨s,rfl,foot,top⟩

/-- Absorb the new cylinder relative to the incoming marking and bring the
product back by the inverse diffeomorphism. A point on its far face witnesses
that the transported extension still contains an entire strip. -/
theorem padding (C : Cobordism L N) (y : N.X) :
    ∃ s : Layer C.W C.W N, (∀ x, (s.foot x).val = C.outgoing.map x) ∧
      (∀ x, s.strip (x,1) = C.outgoing.map x) ∧
      s.old ∘ C.incoming.map = C.incoming.map := by
  obtain ⟨D,s,foot,top,base⟩ := extend C
  let := C.compact
  have ex : Extension C.outgoing D.outgoing s.old := .strip _ s foot top
  obtain ⟨g,⟨cg,h,ch,l,r⟩,out,fix⟩ :=
    JointTopology.Surgery.Strip.absorb JointTopology.Surgery.Strip.signedExistence ex
  have dh : IsDiffeomorphism D.W.smooth C.W.smooth h := ⟨ch,g,cg,r,l⟩
  have endEq : h ∘ D.outgoing.map = C.outgoing.map :=
    funext fun x => (congrArg h (congrFun out x).symm).trans (l _)
  obtain ⟨back⟩ := retargetStrip (I := C.outgoing) (G := D.outgoing) (J := C.outgoing)
    s foot top dh endEq
  have proper : ¬ Function.Surjective (h ∘ s.old) := by
    intro sur
    obtain ⟨x,hx⟩ := sur (h (s.strip (y,1)))
    exact one_ne_zero ((s.meet (y,1)).mp ⟨x,r.injective hx⟩)
  obtain ⟨v,old,b,t⟩ := stripOfProper back proper
  refine ⟨v,b,t,?_⟩
  rw [old]
  funext x
  have bd : s.old (C.incoming.map x) ∈ JointTopology.boundary D.W.smooth := by
    rw [show s.old (C.incoming.map x) = D.incoming.map x from congrFun base x]
    exact (D.incoming.incl x).property
  exact (congrArg h (fix _ bd).symm).trans (l _)

/-- Close a marked batch by adding a product on its last level.
The marks at the cut are definitionally the input list. -/
def withStrip {C D : Cobordism L N} {A : HandleData.Closed.{0} d}
    {I : Cobordism L A} {j ms} (h : k + q = d+1)
    (b : Batch I.outgoing k q C.outgoing j ms) (s : Layer C.W D.W N)
    (foot : ∀ x, (s.foot x).val = C.outgoing.map x)
    (top : ∀ x, s.strip (x,1) = D.outgoing.map x) :
    HandleLayer I.outgoing D.outgoing k q :=
  ⟨h,C.W,C.outgoing,j,ms,b,s.old,.strip _ s foot top⟩

end Stages

namespace Ends
open JointTopology.ReorderData.Lower

variable {A : HandleData.Closed.{0} d} {I : Cobordism L A} {C : Cobordism L N}

/-- A collar at the start of a presentation, clear of the opposite strip
and the extended blocks, with the original time coordinate. -/
structure Clean (c : Cylinder I) (P : HandleLayer I.outgoing C.outgoing k q)
    (s : Strip P) where
  collar : HandleData.Collar L.smooth C.W C.incoming.map
  strip : Disjoint (range collar.j) (range s.layer.strip)
  blocksAway : ∀ m ∈ blocks P, Disjoint (range collar.j) (range m.2)
  motion : ∀ a (t : unitInterval) (v : Ico (0 : ℝ) collar.width),
    v.val = t.val → P.old (c.j (a,t)) = collar.j (a,v)

theorem clean (c : Cylinder I) (P : HandleLayer I.outgoing C.outgoing k q)
    (s : Strip P) (h : P.old ∘ I.incoming.map = C.incoming.map)
    {U : Set C.W.X} (ho : IsOpen U) (hu : range C.incoming.map ⊆ U) :
    ∃ K : Clean c P s, range K.collar.j ⊆ U := by
  let := N.closed.1
  let := L.closed.1
  let := C.W.smooth.topologicalManifold.hausdorff
  obtain ⟨b,w,ej⟩ := cylinderCollar c
  obtain ⟨l,le,el⟩ := carryCollar b P.old h (regularLayer P)
  have away : range C.incoming.map ⊆ U ∩ (range s.layer.strip)ᶜ := by
    refine subset_inter hu ?_
    rintro _ ⟨x,rfl⟩ ⟨⟨y,t⟩,eq⟩
    have bd : s.layer.strip (y,t) ∈ JointTopology.boundary C.W.smooth :=
      eq.symm ▸ (C.incoming.incl x).property
    have ht : t = 1 := (s.layer.top _).mp bd
    subst t
    exact separateEnds C x ⟨y,(s.top y).symm.trans eq⟩
  obtain ⟨r,hr,shorten⟩ := DCollar.shorten (X := L.toBody) l
    (ho.inter (isCompact_range s.layer.stripEmb.continuous).isClosed.isOpen_compl) away
  obtain ⟨J,_,inside,agree⟩ := shorten r hr le_rfl
  have runs (a) (v : Ico (0 : ℝ) J.width) :
      ∃ t : unitInterval, v.val = t.val ∧ t.val < 1 ∧ P.old (c.j (a,t)) = J.j (a,v) := by
    obtain ⟨z,hz,eq⟩ := agree (a,v)
    let u : Ico (0 : ℝ) b.width := ⟨z.val,z.property.1,z.property.2.trans_le le⟩
    have small : u.val < 1 := u.property.2.trans_eq w
    let t : unitInterval := ⟨u.val,u.property.1,small.le⟩
    exact ⟨t,hz.symm,small,(congrArg P.old (ej a u t rfl).symm).trans
      ((el a u z rfl).trans eq.symm)⟩
  refine ⟨⟨J,Set.disjoint_left.mpr (fun _ hx => (inside hx).2),?_,?_⟩,
    inside.trans inter_subset_left⟩
  · intro m hm
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨a,v⟩,rfl⟩ ⟨p,hp⟩
    obtain ⟨t,_,ht,eq⟩ := runs a v
    obtain ⟨z,hz,_⟩ := (((LayerRetract.layerMotion P (.inl I.compact)).1.2.1 m hm).2 _ _).mp
      (eq.trans hp.symm)
    have hit : c.j (a,t) ∈ range I.outgoing.map := ⟨_,hz⟩
    rw [← c.top] at hit
    obtain ⟨u,hu⟩ := hit
    exact ht.ne (congrArg (fun z : L.X × unitInterval => z.2.val) (c.product.1.1.injective hu)).symm
  · intro a t v htv
    obtain ⟨u,hu,_,eq⟩ := runs a v
    exact (show t = u from Subtype.ext (htv.symm.trans hu)) ▸ eq

theorem Clean.germ {c : Cylinder I} {P : HandleLayer I.outgoing C.outgoing k q}
    {s : Strip P} (K : Clean c P s) :
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧ r * δ < K.collar.width ∧
      ∀ a (t : unitInterval) (v : Ico (0 : ℝ) K.collar.width), t.val ≤ δ →
        v.val = r * t.val → P.old (c.j (a,t)) = K.collar.j (a,v) := by
  refine ⟨1,min 1 (K.collar.width/2),one_pos,lt_min one_pos (half_pos K.collar.pos),
    min_le_left ..,?_,fun a t v _ e => K.motion a t v (by simpa using e)⟩
  rw [one_mul]
  exact lt_of_le_of_lt (min_le_right ..) (half_lt_self K.collar.pos)

theorem both {J : Cobordism N N} (c : Cylinder I) (P : HandleLayer I.outgoing C.outgoing k q)
    (s : Strip P) (h : P.old ∘ I.incoming.map = C.incoming.map)
    (u : Cylinder J) (R : HandleLayer J.outgoing C.incoming q k)
    (v : Strip R) (e : R.old ∘ J.incoming.map = C.outgoing.map) :
    ∃ (K : Clean c P s) (H : Clean (C := DualData.turn C) u R v),
      Disjoint (range K.collar.j) (range H.collar.j) := by
  let := L.closed.1
  let := N.closed.1
  let := C.W.smooth.topologicalManifold.hausdorff
  have dis : Disjoint (range C.incoming.map) (range C.outgoing.map) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩
    exact separateEnds C x
  obtain ⟨U,V,ho,hv,hi,hj,sep⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_range (LowerFramedMeridians.faceEmbedding C.incoming).continuous)
    (isCompact_range (LowerFramedMeridians.faceEmbedding C.outgoing).continuous) dis
  obtain ⟨K,hK⟩ := clean c P s h ho hi
  obtain ⟨H,hH⟩ := clean (C := DualData.turn C) u R v e hv hj
  exact ⟨K,H,sep.mono hK hH⟩
end Ends
end IndexGeometry.TOP08.PairedLowerLinks

namespace IndexGeometry.TOP08.PairedLowerLinks.Foot
open Geometry JointTopology Set Filter Topology SmoothManifolds.ModelData
open JointTopology.HandleData JointTopology.SurgeryData
open scoped Manifold ContDiff Topology
variable {M : Space} {p q : ℕ}

abbrev closedModel (M : Space) (h : ClosedSpace M) : HandleData.Closed.{0} M.dim where
  X := M
  kind := M.kind
  smooth := M.presentation
  closed := ⟨h.1,(Atlas.boundary M).symm.trans h.2⟩

theorem interiorPoint (h : ClosedSpace M) (x : M) : M.model.IsInteriorPoint x := by
  apply (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
  change x ∉ M.model.boundary M
  rw [h.2]
  exact notMem_empty _

/-- Realize the smoothness encoded by a plot on an open test set. -/
theorem unplot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {U : Set (Euclidean m)} {x : U} {f : Euclidean m → E}
    (hu : U ∈ 𝓝 x.val) (h : Atlas.Plot (f ∘ Subtype.val) x) :
    ContDiffAt ℝ ∞ f x.val := by
  obtain ⟨V,hV,hx,g,hg,he⟩ := h
  apply (hg.contDiffAt (hV.mem_nhds hx)).congr_of_eventuallyEq
  rw [nhds_subtype] at he
  obtain ⟨W,hW,eq⟩ := he
  filter_upwards [hu,hW] with y hy hw
  exact (eq (a := (⟨y,hy⟩ : U)) hw).symm

theorem unchart (cl : ClosedSpace M)
    {m : ℕ} {U : Set (Euclidean m)} {x : U} {f : Euclidean m → M}
    (hu : U ∈ 𝓝 x.val) (h : charts M.presentation U (f ∘ Subtype.val) x) :
    ContMDiffAt 𝓘(ℝ,Euclidean m) M.model ∞ f x.val := by
  let e := extChartAt M.model (f x.val)
  have hd : ContDiffAt ℝ ∞ (e ∘ f) x.val := unplot hu (Atlas.plotChart (M := M) h)
  have ht : e.target ∈ 𝓝 (e (f x.val)) :=
    mem_interior_iff_mem_nhds.mp (M.model.isInteriorPoint_iff.mp (interiorPoint cl _))
  have hc : ContinuousAt f x.val := by
    exact ((continuousWithinAt_iff_continuousAt_domRestrict f x.property).mpr h.1).continuousAt hu
  apply (((contMDiffOn_extChartAt_symm (I := M.model) (f x.val)).contMDiffAt ht).comp
    x.val hd.contMDiffAt).congr_of_eventuallyEq
  filter_upwards [hc.preimage_mem_nhds (extChartAt_source_mem_nhds (I := M.model) (f x.val))]
    with y hy using (e.left_inv hy).symm


open IndexGeometry.TOP08.Surgery
open IndexGeometry.TOP08.Rounding (domain inc ambientSpace normalizeFirst inc_ne normalize_inc
  smooth_normalize smooth_inc cut_unique)
variable {cl : ClosedSpace M}

def unit (x : S p) : HandleData.Sphere (p+1) :=
  ⟨x.val,mem_sphere_zero_iff_norm.mp x.property⟩

def wallPoint (x : domain p q) : Wall (p+1) (q+1) :=
  (unit x.1,if h : ‖x.2‖ ≤ 1 then ⟨x.2,h⟩ else Surgery.center q)

theorem wallPoint_eq {x : domain p q} (h : ‖x.2‖ ≤ 1) :
    Polar.point (wallPoint x) = inc x := by
  simp only [wallPoint,h,dite_true]
  rfl

/-- Test the forward map on an open subset of an ambient vector space.
Normalization gives a smooth retraction to the sphere part. -/
theorem forward (a : Framing (closedModel M cl) (p+1) (q+1))
    (x : domain p q) (hx : ‖x.2‖ < 1) :
    ContMDiffAt (model p q) M.model ∞ (a.a ∘ wallPoint) x := by
  let m := Module.finrank ℝ (ambientSpace p q)
  let E : Euclidean m ≃L[ℝ] ambientSpace p q :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean,m])
  let U := {z : Euclidean m | (E z).1 ≠ 0 ∧ ‖(E z).2‖ < 1}
  have ho : IsOpen U := (isOpen_ne_fun E.continuous.fst continuous_const).inter
    (isOpen_lt E.continuous.snd.norm continuous_const)
  let y : U := ⟨E.symm (inc x),by
    change (E (E.symm _)).1 ≠ 0 ∧ ‖(E (E.symm _)).2‖ < 1
    rw [E.apply_symm_apply]
    exact ⟨inc_ne x,hx⟩⟩
  let v := normalizeFirst x.1 ∘ E
  let f := wallPoint ∘ v
  have hp : wallPlots (p+1) (q+1) U (f ∘ Subtype.val) y := by
    refine ⟨U,ho,y.property,inc ∘ v,?_,?_⟩
    · intro z hz
      have sm : ContMDiffAt 𝓘(ℝ,Euclidean m) (model p q) ∞ v z :=
        (smooth_normalize x.1 (show (E z).1 ≠ 0 from hz.1)).comp z (E.contDiff.contMDiff z)
      exact (((smooth_inc p q) _).comp z sm).contDiffAt.contDiffWithinAt
    · exact Eventually.of_forall fun z => (wallPoint_eq (x := v z.val) z.property.2.le).symm
  have test := (a.smooth _ m U (f ∘ Subtype.val) y rfl).mp hp
  have sm : ContMDiffAt 𝓘(ℝ,Euclidean m) M.model ∞ (a.a ∘ f) y.val :=
    unchart (f := a.a ∘ f) cl (ho.mem_nhds y.property) test
  apply (sm.comp (f := E.symm ∘ inc) x ((E.symm.contDiff.contMDiff _).comp x (smooth_inc p q x))).congr_of_eventuallyEq
  exact Eventually.of_forall fun z => by simp [f,v,normalize_inc]

/-- The inverse plot test reads off both ambient coordinates in a
neighborhood of an interior point of the footprint. -/
theorem backward (a : Framing (closedModel M cl) (p+1) (q+1))
    (x : domain p q) (hx : ‖x.2‖ < 1) :
    ∃ g : M → domain p q, ContMDiffAt M.model (model p q) ∞ g (a.a (wallPoint x)) ∧
      g ∘ (a.a ∘ wallPoint) =ᶠ[𝓝 x] id := by
  let := (show Nonempty (Wall (p+1) (q+1)) from ⟨wallPoint x⟩)
  let b : M → Wall (p+1) (q+1) := Function.invFun a.a
  have left : Function.LeftInverse b a.a := Function.leftInverse_invFun a.emb.injective
  let m : M := a.a (wallPoint x)
  let e := extChartAt M.model m
  let V : Set M := a.a '' {z | ‖z.2.val‖ < 1}
  have op : IsOpen V := JointTopology.Surgery.open_foot a
  have hit : m ∈ V := by
    refine ⟨wallPoint x,?_,rfl⟩
    change ‖(wallPoint x).2.val‖ < 1
    simp only [wallPoint,dite_eq_left hx.le]
    exact hx
  have ht : e.target ∈ 𝓝 (e m) :=
    mem_interior_iff_mem_nhds.mp (M.model.isInteriorPoint_iff.mp (interiorPoint cl m))
  let U := e.target ∩ e.symm ⁻¹' V
  have hc : ContinuousAt e.symm (e m) := continuousAt_extChartAt_symm m
  have eq : e.symm (e m) = m := e.left_inv (mem_extChartAt_source _)
  have hu : U ∈ 𝓝 (e m) := inter_mem ht (hc.preimage_mem_nhds (op.mem_nhds (eq.symm ▸ hit)))
  let z : U := ⟨_,mem_of_mem_nhds hu⟩
  let j : U → M := e.symm ∘ Subtype.val
  have ce : charts M.presentation U j z := by
    apply Atlas.chartPlot (hc.comp (x := z) continuous_subtype_val.continuousAt)
    change Atlas.Plot (extChartAt M.model (j z) ∘ j) z
    rw [show j z = m from eq]
    exact ⟨univ,isOpen_univ,trivial,id,contDiff_id.contDiffOn,
      Eventually.of_forall fun t => (e.right_inv t.property.1).symm⟩
  have test : wallPlots (p+1) (q+1) U (b ∘ j) z := by
    apply (a.smooth _ _ _ (b ∘ j) z rfl).mpr
    have eq' : a.a ∘ b ∘ j = j := by
      funext t
      obtain ⟨u,_,he⟩ := t.property.2
      exact Function.invFun_eq ⟨u,he⟩
    rwa [eq']
  let k : M → ambientSpace p q := Polar.point ∘ b
  have ds : ContDiffAt ℝ ∞ (k ∘ e.symm) (e m) := unplot (x := z) hu test
  have dk : ContMDiffAt M.model 𝓘(ℝ,ambientSpace p q) ∞ k m := by
    apply (ds.contMDiffAt.comp m (contMDiffAt_extChartAt (I := M.model) (n := ∞))).congr_of_eventuallyEq
    filter_upwards [extChartAt_source_mem_nhds (I := M.model) m] with y hy using
      congrArg k (e.left_inv hy).symm
  have near : k ∘ (a.a ∘ wallPoint) =ᶠ[𝓝 x] inc := by
    filter_upwards [continuous_snd.continuousAt.norm.eventually (gt_mem_nhds hx)] with y hy
    change Polar.point (b (a.a (wallPoint y))) = _
    rw [left _]
    exact wallPoint_eq (le_of_lt hy)
  have nk : (k m).1 ≠ 0 := by
    rw [show k m = inc x from near.eq_of_nhds]
    exact inc_ne x
  refine ⟨normalizeFirst x.1 ∘ k,(smooth_normalize x.1 nk).comp m dk,?_⟩
  exact near.mono fun y hy => (congrArg (normalizeFirst x.1) hy).trans (normalize_inc _ y)


theorem regular (a : Framing (closedModel M cl) (p+1) (q+1))
    (x : domain p q) (hx : ‖x.2‖ < 1) :
    Function.Bijective (mfderiv (model p q) M.model (a.a ∘ wallPoint) x) := by
  obtain ⟨g,hg,eq⟩ := backward a x hx
  have e := eq.mfderiv_eq (I := model p q) (I' := model p q)
  rw [mfderiv_comp x (hg.mdifferentiableAt (by simp))
    ((forward a x hx).mdifferentiableAt (by simp)),mfderiv_id] at e
  have hin : Function.Injective (mfderiv (model p q) M.model (a.a ∘ wallPoint) x) := by
    intro u v h
    have hh := congrArg (mfderiv M.model (model p q) g (a.a (wallPoint x))) h
    exact (tangentSpaceCast (model p q) _ _).injective
      ((DFunLike.congr_fun e u).symm.trans (hh.trans (DFunLike.congr_fun e v)))
  refine ⟨hin,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv (model p q) M.model (a.a ∘ wallPoint) x).toLinearMap) ?_).mp hin⟩
  change Module.finrank ℝ (V p × V (q+1)) = Module.finrank ℝ (Euclidean M.dim)
  have h := a.dim
  simp [Module.finrank_prod,V,Euclidean]
  omega

def half (p q : ℕ) : Diffeomorph (model p q) (model p q) (domain p q) (domain p q) ∞ where
  toFun z := (z.1,(2 : ℝ)⁻¹ • z.2)
  invFun z := (z.1,(2 : ℝ) • z.2)
  left_inv z := Prod.ext rfl (smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0) _)
  right_inv z := Prod.ext rfl (inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0) _)
  contMDiff_toFun := contMDiff_fst.prodMk ((contMDiff_const (I' := 𝓘(ℝ,ℝ)) (c := (2 : ℝ)⁻¹)).smul contMDiff_snd)
  contMDiff_invFun := contMDiff_fst.prodMk ((contMDiff_const (I' := 𝓘(ℝ,ℝ)) (c := (2 : ℝ))).smul contMDiff_snd)

theorem small (z : domain p q) (hz : z ∈ cut p q) : ‖(half p q z).2‖ < 1 := by
  change ‖(2 : ℝ)⁻¹ • z.2‖ < 1
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  change ‖z.2‖ ≤ 1 at hz
  linarith

def narrow (z : Surgery.Foot p q) : Wall (p+1) (q+1) :=
  (unit z.1,⟨(2 : ℝ)⁻¹ • z.2.val,(small (z.1,z.2.val) z.2.property).le⟩)

theorem narrowEmbedding : IsEmbedding (narrow (p := p) (q := q)) := by
  let : CompactSpace (D q) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.closedBall] using! isCompact_closedBall (0 : V (q+1)) 1
  have c : Continuous (narrow (p := p) (q := q)) := by
    unfold narrow unit
    fun_prop
  apply IsClosedEmbedding.isEmbedding
  apply c.isClosedEmbedding
  intro x y h
  exact Prod.ext (Subtype.ext (congrArg (fun z => z.1.val) h))
    (Subtype.ext (smul_right_injective _ (by norm_num : (2:ℝ)⁻¹ ≠ 0)
      (congrArg (fun z => z.2.val) h)))

def ofFraming (a : Framing (closedModel M cl) (p+1) (q+1)) : Datum M p q := by
  let f := (a.a ∘ wallPoint) ∘ half p q
  have eq : EqOn (Surgery.extend (M := M) (a.a ∘ narrow)) f (cut p q) := by
    intro x hx
    unfold Surgery.extend f
    simp only [Function.comp_apply,dite_eq_left (show ‖x.2‖ ≤ 1 from hx),wallPoint,
      dite_eq_left (small x hx).le]
    rfl
  have hf (x) (hx : x ∈ cut p q) : ContMDiffAt (model p q) M.model ∞ f x :=
    (forward a _ (small x hx)).comp x ((half p q).contMDiff x)
  refine ⟨by have h := a.dim; omega,a.a ∘ narrow,fun _ _ => interiorPoint cl _,
    a.emb.comp narrowEmbedding,?_,?_⟩
  · exact (show ContMDiffOn (model p q) M.model ∞ f (cut p q) from
      fun x hx => (hf x hx).contMDiffWithinAt).congr eq
  intro z hz
  unfold differential
  rw [mfderivWithin_congr_of_mem eq hz,mfderivWithin_eq_mfderiv (cut_unique p q z hz)
    ((hf z hz).mdifferentiableAt (by simp))]
  unfold f
  rw [mfderiv_comp z ((forward a _ (small z hz)).mdifferentiableAt (by simp))
    (((half p q).contMDiff z).mdifferentiableAt (by simp))]
  exact (tangentSpaceCast M.model _ _).bijective.comp
    ((regular a _ (small z hz)).comp ((half p q).mfderivToContinuousLinearEquiv (by simp) z).bijective)


variable {n : ℕ}

theorem core_eq (a : Framing (closedModel M cl) (p+1) (q+1)) (u : S p) :
    Surgery.core (ofFraming a) u = a.a (unit u,Surgery.center q) := by
  change a.a (narrow (u,Surgery.center q)) = _
  apply congrArg
  exact Prod.ext rfl (Subtype.ext (smul_zero _))

/-- Place disjoint round null spheres inside an arbitrary open patch. -/
theorem nullFamily (cl : ClosedSpace M) (hd : 5 ≤ M.dim) (n : ℕ) {U : Set M}
    (ho : IsOpen U) (ne : U.Nonempty) :
    ∃ A : Fin n → Datum M 2 (M.dim-3),
      (∀ i, range (A i).a ⊆ U) ∧
      (Pairwise fun i j => Disjoint (range (A i).a) (range (A j).a)) ∧
      ∀ i, ∃ (b : M) (H : C(unitInterval × S 2,M)),
        (∀ u, H (0,u) = b) ∧ ∀ u, H (1,u) = Surgery.core (A i) u := by
  obtain ⟨x,hx⟩ := ne
  let e := extChartAt M.model x
  let a : V M.dim ≃L[ℝ] Euclidean M.dim :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [V,Euclidean])
  let l : (V 3 × V (M.dim-3+1-1)) ≃L[ℝ] V M.dim :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [V,Module.finrank_prod]; omega)
  let W := a ⁻¹' interior (e.target ∩ e.symm ⁻¹' U)
  have hw : IsOpen W := isOpen_interior.preimage a.continuous
  have hne : W.Nonempty := by
    refine ⟨a.symm (e x),?_⟩
    unfold W; rw [mem_preimage,a.apply_symm_apply,mem_interior_iff_mem_nhds]
    apply inter_mem (mem_interior_iff_mem_nhds.mp
      (M.model.isInteriorPoint_iff.mp (interiorPoint cl x)))
    apply (continuousAt_extChartAt_symm (I := M.model) x).preimage_mem_nhds
    exact ho.mem_nhds (by change e.symm (e x) ∈ U; rw [e.left_inv (mem_extChartAt_source _)]; exact hx)
  obtain ⟨c,r,hr,sub,dis⟩ := Charts.balls (by omega : 0 < M.dim) n hw hne
  let b i := OpenPartialHomeomorph.univBall (c i) (r i)
  have mem (i y) : b i y ∈ Metric.ball (c i) (r i) := by
    rw [← OpenPartialHomeomorph.univBall_target (c i) (hr i)]
    exact (b i).map_source (by simp [b,OpenPartialHomeomorph.univBall_source])
  let j i := e.symm ∘ a ∘ b i ∘ l
  have sub' (i y) (h : y ∈ Metric.ball (c i) (r i)) : a y ∈ e.target ∩ e.symm ⁻¹' U :=
    interior_subset (sub i h)
  have hj (i) : openProduct (ambient id) (charts M.presentation) (j i) :=
    Charts.ballChart x a (c i) (r i) (hr i) (fun y h => (sub' i y h).1) l
  let q := M.dim-3
  let E := WithLp 2 (ℝ × V (q+1-1))
  have dim : Module.finrank ℝ E = q+1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × V (q+1-1))).finrank_eq]
    simp [V,add_comm]
  let s := ((stdOrthonormalBasis ℝ E).reindex (finCongr dim)).repr.symm
  let R (i) := Polar.framing (L := closedModel M cl) (k := 3) (q := q+1)
    s (by unfold q; omega) (j i) (hj i)
  let A i := ofFraming (p := 2) (q := q) (R i)
  have ha (i) : range (A i).a ⊆ range (j i) := by
    rintro _ ⟨z,rfl⟩
    exact ⟨Polar.polar s (Polar.point (narrow z)),rfl⟩
  refine ⟨A,fun i => (ha i).trans ?_,?_,?_⟩
  · rintro _ ⟨y,rfl⟩
    exact (sub' i _ (mem i (l y))).2
  · intro i k h
    refine Disjoint.mono (ha i) (ha k) ?_
    rw [Set.disjoint_left]
    rintro _ ⟨y,rfl⟩ ⟨z,eq⟩
    have eq' := a.injective (e.symm.injOn (sub' k _ (mem k (l z))).1
      (sub' i _ (mem i (l y))).1 eq)
    exact Set.disjoint_left.mp (dis h) (mem i (l y)) (eq' ▸ mem k (l z))
  intro i
  let f := fun z : unitInterval × S 2 => j i ((2*z.1.val) • z.2.val,0)
  have cf : Continuous f := (hj i).1.continuous.comp
    (((continuous_const.mul continuous_fst.subtype_val).smul continuous_snd.subtype_val).prodMk
      continuous_const)
  refine ⟨j i (0,0),⟨f,cf⟩,fun u => ?_,fun u => ?_⟩
  · change j i ((2*(0 : unitInterval).val) • u.val,0) = _
    simp
  · rw [show A i = ofFraming (R i) from rfl,core_eq]
    change j i ((2*(1 : unitInterval).val) • u.val,0) =
      j i ((2 + (Polar.split s 0).1) • u.val,(Polar.split s 0).2)
    rw [map_zero]; simp

theorem completeFamily (cl : ClosedSpace M) (hd : 5 ≤ M.dim) (hn : 0 < n)
    (a : Fin n → Framing (closedModel M cl) 3 (M.dim-3+1))
    (dis : Pairwise fun i j => Disjoint (range (a i).a) (range (a j).a)) :
    ∃ T A : Fin n → Datum M 2 (M.dim-3),
      (Pairwise fun i j => Disjoint (range (Sum.elim T A i).a) (range (Sum.elim T A j).a)) ∧
      (∀ i u, Surgery.core (T i) u = (a i).a (unit u,Surgery.center _)) ∧
      ∀ i, ∃ (b : M) (H : C(unitInterval × S 2,M)),
        (∀ u, H (0,u) = b) ∧ ∀ u, H (1,u) = Surgery.core (A i) u := by
  let q := M.dim-3
  let T i := ofFraming (p := 2) (q := q) (a i)
  have sub (i) : range (T i).a ⊆ range (a i).a := by
    rintro _ ⟨x,rfl⟩
    exact ⟨narrow x,rfl⟩
  let U := (⋃ i, range (T i).a)ᶜ
  have ho : IsOpen U := by
    let : CompactSpace (D q) := by
      apply isCompact_iff_compactSpace.mp
      simpa [Metric.closedBall] using! isCompact_closedBall (0 : V (q+1)) 1
    refine isOpen_compl_iff.mpr ?_
    apply isClosed_iUnion_of_finite
    intro i
    exact (isCompact_range ((a i).emb.continuous.comp narrowEmbedding.continuous)).isClosed
  have ne : U.Nonempty := by
    let i : Fin n := ⟨0,hn⟩
    let r : HandleData.Sphere 3 := ⟨EuclideanSpace.single 0 1,by simp⟩
    let w : V (q+1) := EuclideanSpace.single 0 1
    have hw : ‖w‖ = 1 := by simp [w]
    let x : Wall 3 (q+1) := (r,⟨w,hw.le⟩)
    refine ⟨(a i).a x,?_⟩
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    by_cases e : i = j
    · subst j
      obtain ⟨z,hz⟩ := hj
      have eq : narrow z = x := (a i).emb.injective hz
      have lt : ‖(narrow z).2.val‖ < 1 := small (p := 2) (q := q) (z.1,z.2.val) z.2.property
      rw [eq] at lt
      exact (ne_of_lt lt) hw
    exact Set.disjoint_left.mp (dis e) ⟨x,rfl⟩ (sub j hj)
  obtain ⟨A,inside,sep,null⟩ := nullFamily cl hd n ho ne
  have cross (i j) : Disjoint (range (T i).a) (range (A j).a) :=
    Set.disjoint_left.mpr fun _ hx hy => inside j hy (mem_iUnion.mpr ⟨i,hx⟩)
  refine ⟨T,A,?_,fun i => core_eq (a i),null⟩
  rintro (i|i) (j|j) h
  · exact Disjoint.mono (sub i) (sub j) (dis (fun e => h (congrArg Sum.inl e)))
  · exact cross i j
  · exact (cross j i).symm
  · exact sep (fun e => h (congrArg Sum.inr e))

end IndexGeometry.TOP08.PairedLowerLinks.Foot

namespace IndexGeometry.TOP08.PairedLowerLinks.Models
open Geometry JointTopology Set
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData
open JointTopology.HandleData IndexGeometry.TOP05.Collars
open scoped Manifold ContDiff

def model : (k : ModelKind) → (d : ℕ) → 0 < d →
    ModelWithCorners ℝ (Euclidean d) (ModelSpace d k)
  | .euclidean,d,_ => Rounding.euclideanModel d
  | .halfSpace,n+1,_ => lastModel n

theorem model_val (k : ModelKind) (d : ℕ) (hd : 0 < d) (x : ModelSpace d k) :
    model k d hd x = x.val := by
  cases k with
  | euclidean => rfl
  | halfSpace =>
    cases d with
    | zero => omega
    | succ n => exact lastModel_val n x

variable {d : ℕ}

/-- Use the given maximal atlas for the preferred charts, retaining the
original smooth presentation on the nose. -/
def space (W : Body.{0} d) (hd : 0 < d) : Space :=
  letI := W.smooth.topologicalManifold.hausdorff
  letI := W.smooth.topologicalManifold.secondCountable
  let S := W.smooth.smoothStructure.val
  let hs := W.smooth.smoothStructure.property.1
  { dim := d
    kind := W.kind
    carrier := W.X
    presentation := W.smooth
    model := model W.kind d hd
    inclusion := model_val W.kind d hd
    charts := gluedCharts S hs
    compatible := Subset.rfl
    regular := by
      refine @isManifold_of_contDiffOn ℝ _ _ _ _ _ _ (model W.kind d hd) ∞ W.X _
        (gluedCharts S hs) ?_
      intro e e' he he'
      exact transition_smooth (model_val W.kind d hd) (hs.2 e he e' he').1 }

theorem closed (L : HandleData.Closed.{0} d) (hd : 0 < d) :
    ClosedSpace (space L.toBody hd) :=
  ⟨L.closed.1,(Atlas.boundary _).trans L.closed.2⟩

variable {M : Space} {W : Body.{0} (M.dim+1)} {cl : ClosedSpace M}

def mark (F : Face W (Foot.closedModel M cl)) :
    BoundaryMarking M (space W (Nat.succ_pos _)) where
  dim := rfl
  noBoundary := cl.2
  incl := F.map
  embedding := by
    let : CompactSpace M := cl.1
    exact (Atlas.embeddings _ _ _).mpr (C3_1.faceParam F).embedding
  face := by
    rw [Atlas.boundary]
    obtain ⟨U,hU,e⟩ := isOpen_induced_iff.mp F.components.2
    refine ⟨U,hU,?_⟩
    change range (Subtype.val ∘ F.incl) = U ∩ JointTopology.boundary W.smooth
    rw [range_comp,← e,image_preimage_eq_inter_range,Subtype.range_coe]

variable {N : HandleData.Closed.{0} M.dim}
  (C : Cobordism (Foot.closedModel M cl) N)

theorem separate : Disjoint (range C.incoming.map) (range C.outgoing.map) := by
  rw [disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  exact disjoint_left.mp C.separate (mem_range_self x) ⟨y,Subtype.ext hy⟩

theorem cover : (space C.W (Nat.succ_pos _)).model.boundary (space C.W (Nat.succ_pos _)) =
    range C.incoming.map ∪ range C.outgoing.map := by
  rw [Atlas.boundary]
  change JointTopology.boundary C.W.smooth =
    range (Subtype.val ∘ C.incoming.incl) ∪ range (Subtype.val ∘ C.outgoing.incl)
  rw [range_comp,range_comp,← image_union,C.cover,image_univ,Subtype.range_coe]

end IndexGeometry.TOP08.PairedLowerLinks.Models

namespace IndexGeometry.TOP08.PairedLowerLinks
open Geometry JointTopology Set PairedLowerSpec Models
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open P202Specs.SpheresDisks JointTopology.ReorderData.Lower

variable {B : IncomingManifold} {n : ℕ} {N : HandleData.Closed.{0} B.M.dim}
  {C : Cobordism (Charts.base B) N}
  {I : Cobordism (Charts.base B) (Charts.base B)} {K : Cobordism N N}

abbrev leftMark (C : Cobordism (Charts.base B) N) :=
  Models.mark (M := B.M) (cl := B.closed) C.incoming

abbrev rightMark (C : Cobordism (Charts.base B) N) (h : 0 < B.M.dim) :=
  Models.mark (M := space N.toBody h) (cl := Models.closed N h) C.outgoing

end IndexGeometry.TOP08.PairedLowerLinks

namespace IndexGeometry.TOP08.PairedLowerLinks.Signs
open Geometry Surgery.Rounding Surgery.Rounding.BoundarySigns
open SmoothManifolds.OrientationCoverData SmoothManifolds.OrientationCover
open IndexGeometry.TOP08.Atlas
open private basisRay from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RoundingBoundarySigns
variable {M N W : Geometry.Space}

def opposite (o : GEO12.Orientation M) : GEO12.Orientation M where
  sign x b := -o.sign x b
  unit x b := (abs_neg _).trans (o.unit x b)
  change x a b := by rw [o.change x a b,mul_neg]
  continuous U h b hb := (o.continuous U h b hb).neg

def Extends (j : BoundaryMarking M W) : Prop :=
  ∀ u : M → CoverSpace W, Continuous u →
    (∀ x, projection W.presentation (u x) = j.incl x) →
    ∃ v : W → CoverSpace W, Continuous v ∧ (∀ x, projection W.presentation (v x) = x) ∧
      ∀ x, v (j.incl x) = u x

lemma inBoundary (j : BoundaryMarking M W) (x : M) : j.incl x ∈ W.model.boundary W := by
  obtain ⟨U,_,e⟩ := j.face
  exact (e ▸ (Set.mem_range_self x : j.incl x ∈ Set.range j.incl) :
    j.incl x ∈ U ∩ W.model.boundary W).2

theorem orientations (j : BoundaryMarking M W) (k : BoundaryMarking N W)
    (o : GEO12.Orientation M) (lift : Extends j) :
    ∃ (w : GEO12.Orientation W) (n : GEO12.Orientation N),
      BoundaryOrientation j w o ∧ ∃ induced : GEO12.Orientation N,
        BoundaryOrientation k w induced ∧ ∀ x b, induced.sign x b = -n.sign x b := by
  obtain ⟨s,cs,hs⟩ := incoming M W j.incl j.dim j.embedding (inBoundary j) o
  obtain ⟨v,cv,pv,hv⟩ := lift (fun x => ⟨j.incl x,s x⟩) cs (fun _ => rfl)
  have sec (x : W) : ∃ r : SmoothManifolds.OrientationData.DeterminantRay W.presentation x,
      (⟨x,r⟩ : CoverSpace W) = v x := by
    have h := pv x
    generalize v x = y at h ⊢
    obtain ⟨y,r⟩ := y
    change y = x at h
    subst y
    exact ⟨r,rfl⟩
  choose f hf using sec
  let w : Intrinsic W := ⟨f,rayField_continuous_of_section f (by rw [funext hf]; exact cv)⟩
  let a := opposite (fromIntrinsic w)
  obtain ⟨n,hn⟩ := outgoing N W k.incl k.dim k.embedding (inBoundary k) a
  refine ⟨a,opposite n,?_,n,?_,fun x b => (neg_neg _).symm⟩
  · intro x b v' hv'
    obtain ⟨p,hp,hq,test⟩ := hs x b v' hv'
    refine ⟨p,hp,hq,?_⟩
    have eq : w.val (j.incl x) = s x :=
      eq_of_heq (Sigma.mk.inj ((hf _).trans (hv x))).2
    have he : w.val (j.incl x) = basisRay _ p ↔ o.sign x b = -1 := by
      rw [eq,← test]
      exact ⟨fun e => ⟨wedge_ne _ p,e.symm⟩,fun ⟨_,e⟩ => e.symm⟩
    change -raySign w _ p = _
    unfold raySign
    classical
    rw [if_congr he rfl rfl]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (o.unit x b) with h|h <;> norm_num [h]
  · intro x b v' hv'
    obtain ⟨p,hp,hq,eq⟩ := hn x b v' hv'
    exact ⟨p,hp,hq,eq.trans (one_mul _)⟩

end IndexGeometry.TOP08.PairedLowerLinks.Signs

namespace IndexGeometry.TOP08.PairedLowerLinks.Signs
open Geometry Surgery.Rounding.BoundarySigns JointTopology HandleData SurgeryData Set Topology
open SmoothManifolds.OrientationCoverData SmoothManifolds.OrientationCover
open private liftRays RaysContinuous from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceOrient
open private segmentDisk from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RoundingOrientation
open private JointTopology.LayerRetract.paste from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLayerRetract

variable {W : Geometry.Space} {q d : ℕ}

def Over {X : Type} [TopologicalSpace X] (j : X → W) (u : X → CoverSpace W) :=
  Continuous u ∧ ∀ x, projection W.presentation (u x) = j x

def Extend {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (j : Y → W) (u : X → CoverSpace W) :=
  ∃ v : Y → CoverSpace W, Over j v ∧ ∀ x, v (f x) = u x

theorem block (j : Handle 2 q → W) (cj : Continuous j) (u : Wall 2 q → CoverSpace W)
    (hu : Over (j ∘ wall) u) : Extend wall j u := by
  let z : Wall 2 q := (⟨EuclideanSpace.single 0 1,by simp⟩,⟨0,by simp⟩)
  let a := wall z
  let H := fun y : unitInterval × Handle 2 q =>
    j (segmentDisk (n := 1) a.1 y.1 y.2.1,⟨(y.1.val) • y.2.2.val,by
      rw [norm_smul,Real.norm_of_nonneg y.1.property.1]
      exact (mul_le_of_le_one_right y.1.property.1 y.2.2.property).trans y.1.property.2⟩)
  have hc : Continuous H := by unfold H segmentDisk; fun_prop
  have h0 (x) : H (0,x) = projection W.presentation (u z) := by
    rw [hu.2]
    apply congrArg j
    exact Prod.ext (Subtype.ext (by simp [segmentDisk,a])) (Subtype.ext (by simp [wall,z]))
  have h1 (x) : H (1,x) = j x := by
    apply congrArg j
    exact Prod.ext (Subtype.ext (by simp [segmentDisk])) (Subtype.ext (by simp))
  obtain ⟨r,cr,er⟩ := liftRays (S := W.presentation) j H hc (fun _ => u z)
    continuous_const h0 h1
  let R := fun x => (⟨j x,r x⟩ : CoverSpace W)
  have e : R (wall z) = u z := by
    apply er
    intro t
    apply congrArg j
    exact Prod.ext (Subtype.ext (by simp [segmentDisk,a,sub_smul]))
      (Subtype.ext (by simp [wall,z]))
  have : PreconnectedSpace (HandleData.Sphere 2) := by
    apply isPreconnected_iff_preconnectedSpace.mp
    simpa [Metric.sphere] using! isPreconnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp [V] : 1 < Module.finrank ℝ (V 2)))
      (0 : V 2) 1
  have : PreconnectedSpace (HandleData.Disk q) := by
    apply isPreconnected_iff_preconnectedSpace.mp
    simpa [Metric.closedBall] using! (convex_closedBall (0 : V q) 1).isPreconnected
  have cw : Continuous (@wall 2 q) := by unfold wall; fun_prop
  have cR : Continuous R := cr
  refine ⟨R,⟨cR,fun _ => rfl⟩,?_⟩
  exact congrFun ((isCovering_projection (S := W.presentation)).eq_of_comp_eq
    (cR.comp cw) hu.1 (funext fun x => (hu.2 x).symm) z e)

variable {L N : HandleData.Closed.{0} d} {X Y : Body.{0} (d+1)}
    {F : Face X L} {G : Face Y N}

theorem batch {f ms} (B : Batch F 2 q G f ms)
    (j : Y.X → W) (cj : Continuous j) (u : X.X → CoverSpace W)
    (hu : Over (j ∘ f) u) : Extend f j u := by
  induction B with
  | start G f hf _ =>
    obtain ⟨_,g,hg,l,r⟩ := hf
    have cg := continuous_iff_continuousAt.mpr fun x => (hg x).1
    refine ⟨u ∘ g,⟨hu.1.comp cg,fun y => (hu.2 (g y)).trans (congrArg j (r y))⟩,
      fun x => congrArg u (l x)⟩
  | @add Z A H f ms prev Y N G a b step tr apart loc ih =>
    let P := step.glue.toPushout
    obtain ⟨l,hl,el⟩ := ih (j ∘ P.old) (cj.comp P.oldEmb.continuous) hu
    have matchWall (z) : P.old (H.map (b.a z)) = P.block (wall z) :=
      (P.meet _ _).mpr ⟨z,rfl,rfl⟩
    obtain ⟨r,hr,er⟩ := block (j ∘ P.block) (cj.comp P.blockEmb.continuous)
      (l ∘ H.map ∘ b.a) ⟨hl.1.comp ((LowerFramedMeridians.faceEmbedding H).continuous.comp b.emb.continuous),
        fun z => (hl.2 _).trans (congrArg j (matchWall z))⟩
    obtain ⟨v,cv,vl,vr⟩ := JointTopology.LayerRetract.paste P.oldEmb.injective
      P.blockEmb.injective P.quotientMap (hl.1.comp continuous_snd) (hr.1.comp continuous_snd)
      (by
        intro t x y eq
        obtain ⟨z,rfl,rfl⟩ := (P.meet _ _).mp eq
        exact (er z).symm)
    refine ⟨fun y => v (0,y),⟨cv.comp (continuous_const.prodMk continuous_id),?_⟩,
      fun x => (vl 0 (f x)).trans (el x)⟩
    intro y
    obtain ⟨x,rfl⟩ := P.quotientMap.surjective y
    cases x with
    | inl x => exact (congrArg (projection W.presentation) (vl 0 x)).trans (hl.2 x)
    | inr x => exact (congrArg (projection W.presentation) (vr 0 x)).trans (hr.2 x)


theorem retract {X : Type} [TopologicalSpace X] (i : X → W) (hi : IsEmbedding i)
    {H : unitInterval × W → W} (strong : CoreData.Strong (range i) H)
    (u : X → CoverSpace W) (hu : Over i u) : Extend i id u := by
  let r := fun x : W => hi.toHomeomorph.symm ⟨H (1,x),strong.2.2.1 x⟩
  have cr : Continuous r := hi.toHomeomorph.symm.continuous.comp
    ((strong.1.comp (continuous_const.prodMk continuous_id)).subtype_mk _)
  have er (x) : i (r x) = H (1,x) :=
    congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply _)
  let K := fun z : unitInterval × W => H (unitInterval.symm z.1,z.2)
  have ck : Continuous K := strong.1.comp (by fun_prop :
    Continuous (fun z : unitInterval × W => (unitInterval.symm z.1,z.2)))
  obtain ⟨s,cs,es⟩ := liftRays (S := W.presentation) id K ck (u ∘ r) (hu.1.comp cr)
    (fun x => by simp only [K,unitInterval.symm_zero,Function.comp_apply,hu.2,er])
    (fun x => by simp only [K,unitInterval.symm_one,strong.2.1,id_eq])
  refine ⟨fun x => ⟨x,s x⟩,⟨cs,fun _ => rfl⟩,fun x => ?_⟩
  have stay (t) := strong.2.2.2 t (i x) (mem_range_self x)
  exact (es (i x) fun t => stay _).trans (congrArg u (hi.injective ((er _).trans (stay 1))))

theorem cylinder {A : HandleData.Closed.{0} d} {I : Cobordism A L}
    (c : Cylinder I) (j : I.W.X → W) (cj : Continuous j)
    (u : A.X → CoverSpace W) (hu : Over (j ∘ I.incoming.map) u) :
    Extend I.incoming.map j u := by
  have hj := c.product.1.1
  let e := IsHomeomorph.homeomorph c.j
    ⟨hj.continuous,hj.isOpenMap,hj.injective,c.product.2⟩
  let K := fun z : unitInterval × (A.X × unitInterval) => j (c.j (z.2.1,z.1*z.2.2))
  have ck : Continuous K := cj.comp (hj.continuous.comp
    (continuous_snd.fst.prodMk (continuous_fst.mul continuous_snd.snd)))
  obtain ⟨s,cs,es⟩ := liftRays (S := W.presentation) (j ∘ c.j) K ck (u ∘ Prod.fst)
    (hu.1.comp continuous_fst) (by intro y; simp [K,c.base,hu.2]) (by intro y; simp [K])
  let v := fun x => (⟨j (c.j x),s x⟩ : CoverSpace W)
  have cv : Continuous v := cs
  refine ⟨v ∘ e.symm,⟨cv.comp e.symm.continuous,fun y => congrArg j (e.apply_symm_apply y)⟩,?_⟩
  intro x
  rw [← c.base]
  change v (e.symm (e (x,0))) = _
  rw [e.symm_apply_apply]
  exact es (x,0) (by intro t; simp [K])

theorem layers {A : HandleData.Closed.{0} d} {I : Cobordism A L}
    (c : Cylinder I) (P : HandleLayer I.outgoing G 2 q)
    (strip : PairedLowerSpec.Strip P) (j : Y.X ≃ₜ W)
    (u : A.X → CoverSpace W) (hu : Over ((j ∘ P.old) ∘ I.incoming.map) u) :
    Extend ((j ∘ P.old) ∘ I.incoming.map) id u := by
  obtain ⟨hm,⟨H,hH⟩,_⟩ := LayerRetract.layerMotion P (Or.inl I.compact)
  have emb : IsEmbedding P.afterStrip := by
    rw [← strip.old]
    obtain ⟨i,hi⟩ := strip.layer.oldEmb.2.2.2
    rw [show strip.layer.old = Subtype.val ∘ i from funext fun z => (hi z).symm]
    exact IsEmbedding.subtypeVal.comp i.isEmbedding
  obtain ⟨l,hl,el⟩ := cylinder c (j ∘ P.old) (j.continuous.comp hm.1.continuous) u hu
  obtain ⟨r,hr,er⟩ := batch P.handles (j ∘ P.afterStrip)
    (j.continuous.comp emb.continuous) l hl
  let K := fun z : unitInterval × W => j (H (z.1,j.symm z.2))
  have hk : CoreData.Strong (range (j ∘ P.afterStrip)) K := by
    refine ⟨j.continuous.comp (hH.1.comp
      (continuous_fst.prodMk (j.symm.continuous.comp continuous_snd))),?_,?_,?_⟩
    · intro x; simp [K,hH.2.1]
    · intro x
      obtain ⟨a,ha⟩ := hH.2.2.1 (j.symm x)
      exact ⟨a,congrArg j ha⟩
    · rintro t _ ⟨x,rfl⟩
      simp only [K,Function.comp_apply,j.symm_apply_apply,hH.2.2.2 t _ (mem_range_self x)]
  obtain ⟨v,hv,ev⟩ := retract _ (j.isEmbedding.comp emb) hk r hr
  exact ⟨v,hv,fun x => (ev _).trans ((er _).trans (el x))⟩

theorem leftExtends {B : IncomingManifold} {N : HandleData.Closed.{0} B.M.dim}
    {C : Cobordism (Charts.base B) N} {I : Cobordism (Charts.base B) (Charts.base B)}
    (c : Cylinder I) (P : HandleLayer I.outgoing C.outgoing 2 q)
    (strip : PairedLowerSpec.Strip P) (h : P.old ∘ I.incoming.map = C.incoming.map) :
    Extends (leftMark C) := by
  intro u cu pu
  let W := Models.space C.W (Nat.succ_pos _)
  let j : C.W.X ≃ₜ W := Homeomorph.refl _
  have eq : (j ∘ P.old) ∘ I.incoming.map = (leftMark C).incl := h
  obtain ⟨v,⟨cv,pv⟩,ev⟩ := layers (W := W) c P strip j u
    ⟨cu,by rw [eq]; exact pu⟩
  rw [eq] at ev
  exact ⟨v,cv,pv,ev⟩

end IndexGeometry.TOP08.PairedLowerLinks.Signs

namespace IndexGeometry.TOP08.PairedLowerLinks.Collars
open Geometry JointTopology HandleData Set Filter Topology
open scoped Manifold ContDiff Topology

variable {B : Space} {Y : Body.{0} (B.dim+1)}
variable {i : BoundaryMarking B (Models.space Y (Nat.succ_pos B.dim))} (c : HandleData.Collar B.presentation Y i.incl)

def patch : TopologicalSpace.Opens (Models.space Y (Nat.succ_pos B.dim)) := ⟨range c.j,c.product.1.isOpen_range⟩
def param : (B × Ico (0:ℝ) c.width) ≃ₜ patch (i := i) c :=
  c.product.1.isEmbedding.toHomeomorph

def coord (y : patch (i := i) c) : B × ℝ :=
  (((param (i := i) c).symm y).1,((param (i := i) c).symm y).2.val)

lemma inverse : ContMDiff (Models.space Y (Nat.succ_pos B.dim)).model (B.model.prod 𝓘(ℝ)) ∞ (coord (i := i) c) := by
  intro y
  let e := extChartAt (Models.space Y (Nat.succ_pos B.dim)).model y.val
  let U := e.target ∩ e.symm ⁻¹' range c.j
  have mem : y.val ∈ e.source := mem_extChartAt_source _
  have ey := e.left_inv mem
  let x : U := ⟨e y.val,e.map_source mem,by rw [mem_preimage,ey]; exact y.property⟩
  let g := fun z : U => (⟨e.symm z.val,z.property.2⟩ : patch (i := i) c)
  have gx : g x = y := Subtype.ext ey
  let f := (param (i := i) c).symm ∘ g
  have test : charts (Models.space Y (Nat.succ_pos B.dim)).presentation U (c.j ∘ f) x := by
    have eq : c.j ∘ f = e.symm ∘ Subtype.val := funext fun z =>
      congrArg Subtype.val ((param (i := i) c).apply_symm_apply (g z))
    rw [eq]
    have hc : ContinuousAt e.symm x.val := continuousAt_extChartAt_symm _
    apply Atlas.chartPlot (hc.comp continuous_subtype_val.continuousAt)
    rw [show (e.symm ∘ Subtype.val) x = y.val from ey]
    exact ⟨univ,isOpen_univ,trivial,id,contDiff_id.contDiffOn,
      Eventually.of_forall fun z => (e.right_inv z.property.1).symm⟩
  have hf := (c.product.2 _ _ U f x rfl).mpr test
  let I := B.model.prod 𝓘(ℝ)
  let k := coord (i := i) c
  have hp : Atlas.Plot (extChartAt I (k y) ∘ k ∘ g) x := by
    rw [← gx]
    unfold I
    rw [extChartAt_prod]
    exact (Atlas.plotChart (M := B) (g := Prod.fst ∘ f) hf.1).pair
      (show Atlas.Plot (fun z => (f z).2.val) x from hf.2)
  apply contMDiffAt_iff_target.mpr
  refine ⟨((param (i := i) c).symm.continuous.fst.prodMk
    (param (i := i) c).symm.continuous.snd.subtype_val).continuousAt,?_⟩
  obtain ⟨A,ho,hx,F,hF,he⟩ := hp
  let b := fun z : patch (i := i) c => e z.val
  have hb : ContMDiffAt (Models.space Y (Nat.succ_pos B.dim)).model 𝓘(ℝ,SmoothManifolds.ModelData.Euclidean (Models.space Y (Nat.succ_pos B.dim)).dim) ∞ b y :=
    contMDiffAt_extChartAt.comp y (contMDiff_subtype_val y)
  apply ((hF.contDiffAt (ho.mem_nhds hx)).contMDiffAt.comp (f := b) y hb).congr_of_eventuallyEq
  rw [nhds_subtype] at he
  obtain ⟨V,hV,eq⟩ := he
  filter_upwards [hb.continuousAt.preimage_mem_nhds hV,
    continuous_subtype_val.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds
      (I := (Models.space Y (Nat.succ_pos B.dim)).model) y.val)] with z hz hm
  let v : U := ⟨e z.val,e.map_source hm,by rw [mem_preimage,e.left_inv hm]; exact z.property⟩
  have eg : g v = z := Subtype.ext (e.left_inv hm)
  have h : F (b z) = extChartAt I (k y) (k (g v)) := eq (a := v) hz
  rw [eg] at h
  exact h.symm

def time (t : ℝ) : Ico (0:ℝ) c.width :=
  if h : t ∈ Ico (0:ℝ) c.width then ⟨t,h⟩ else ⟨0,le_rfl,c.pos⟩

lemma time_eq {t : ℝ} (h : t ∈ Ico (0:ℝ) c.width) : (time (i := i) c t).val = t := by
  simp [time,h]

def enter (z : B × ℝ) : (Models.space Y (Nat.succ_pos B.dim)) := c.j (z.1,time (i := i) c z.2)

lemma forward : ContMDiffOn (B.model.prod 𝓘(ℝ)) (Models.space Y (Nat.succ_pos B.dim)).model ∞ (enter (i := i) c)
    {z | z.2 ∈ Ico (0:ℝ) c.width} := by
  intro y hy
  let T := {z : B × ℝ | z.2 ∈ Ico (0:ℝ) c.width}
  let k := enter (i := i) c
  have hc : ContinuousWithinAt k T y := by
    apply c.product.1.continuous.continuousAt.comp_continuousWithinAt
      (f := fun z : B × ℝ => (z.1,time (i := i) c z.2))
    apply continuous_fst.continuousWithinAt.prodMk
    apply tendsto_subtype_rng.mpr
    rw [time_eq (i := i) c hy]
    exact (continuous_snd.continuousWithinAt.tendsto).congr'
      (eventually_of_mem self_mem_nhdsWithin fun _ h => (time_eq (i := i) c h).symm)
  apply contMDiffWithinAt_iff_target.mpr
  refine ⟨hc,?_⟩
  let e := extChartAt B.model y.1
  let J := Atlas.splitLast B.dim
  let U := {v | (J v).1 ∈ e.target ∧ (J v).2 ∈ Ico (0:ℝ) c.width}
  let b := fun z : B × ℝ => J.symm (e z.1,z.2)
  have hb : ContMDiffAt (B.model.prod 𝓘(ℝ))
      𝓘(ℝ,SmoothManifolds.ModelData.Euclidean (B.dim+1)) ∞ b y :=
    J.symm.contDiff.contDiffAt.contMDiffAt.comp y
      ((contMDiffAt_extChartAt.comp y contMDiffAt_fst).prodMk_space contMDiffAt_snd)
  have mem (z : B × ℝ) (hz : z.1 ∈ e.source) (ht : z ∈ T) : b z ∈ U := by
    change (J (J.symm _)).1 ∈ e.target ∧ (J (J.symm _)).2 ∈ _
    rw [J.apply_symm_apply]
    exact ⟨e.map_source hz,ht⟩
  let x : U := ⟨b y,mem y (mem_extChartAt_source _) hy⟩
  let f := fun v : U => (e.symm (J v.val).1,(⟨(J v.val).2,v.property.2⟩ : Ico (0:ℝ) c.width))
  have fb (z : B × ℝ) (hz : z.1 ∈ e.source) (ht : z ∈ T) :
      f ⟨b z,mem z hz ht⟩ = (z.1,time (i := i) c z.2) := by
    apply Prod.ext
    · change e.symm (J (J.symm _)).1 = _
      rw [J.apply_symm_apply]
      exact e.left_inv hz
    · apply Subtype.ext
      change (J (J.symm _)).2 = (time (i := i) c z.2).val
      rw [J.apply_symm_apply,time_eq (i := i) c ht]
  have fx : f x = (y.1,time (i := i) c y.2) := fb y (mem_extChartAt_source _) hy
  have plot : charts B.presentation U (Prod.fst ∘ f) x := by
    have hs : ContinuousAt e.symm (J x.val).1 := by
      change ContinuousAt e.symm (J (J.symm _)).1
      rw [J.apply_symm_apply]
      exact continuousAt_extChartAt_symm _
    apply Atlas.chartPlot (g := Prod.fst ∘ f) (hs.comp (x := x) (f := fun v : U => (J v.val).1) (J.continuous.comp continuous_subtype_val).fst.continuousAt)
    rw [show (Prod.fst ∘ f) x = y.1 from congrArg Prod.fst fx]
    exact ⟨univ,isOpen_univ,trivial,fun v => (J v).1,J.contDiff.fst.contDiffOn,
      Eventually.of_forall fun z => (e.right_inv z.property.1).symm⟩
  have test := (c.product.2 _ _ U f x rfl).mp
    ⟨plot,univ,isOpen_univ,trivial,fun v => (J v).2,J.contDiff.snd.contDiffOn,EventuallyEq.rfl⟩
  have hp := Atlas.plotChart (M := (Models.space Y (Nat.succ_pos B.dim))) (g := c.j ∘ f) test
  rw [show (c.j ∘ f) x = k y from congrArg c.j fx] at hp
  obtain ⟨A,ho,hx,F,hF,he⟩ := hp
  apply ((hF.contDiffAt (ho.mem_nhds hx)).contMDiffAt.comp (f := b) y hb).contMDiffWithinAt.congr_of_eventuallyEq_of_mem _ hy
  rw [nhds_subtype] at he
  obtain ⟨V,hV,eq⟩ := he
  filter_upwards [hb.continuousAt.continuousWithinAt.preimage_mem_nhdsWithin hV,
    continuous_fst.continuousWithinAt.preimage_mem_nhdsWithin
      (extChartAt_source_mem_nhds (I := B.model) y.1),self_mem_nhdsWithin] with z hz hm ht
  let v : U := ⟨b z,mem z hm ht⟩
  have h : F (b z) = extChartAt (Models.space Y (Nat.succ_pos B.dim)).model (k y) (c.j (f v)) := eq (a := v) hz
  rw [show f v = _ from fb z hm ht] at h
  exact h.symm

def chart : CollarChart i where
  width := c.width
  positive := c.pos
  enter := enter (i := i) c
  zero x := by
    unfold enter
    rw [show time (i := i) c 0 = ⟨0,le_rfl,c.pos⟩ from
      Subtype.ext (time_eq (i := i) c ⟨le_rfl,c.pos⟩)]
    exact c.base x
  smooth := forward c
  patch := patch (i := i) c
  into z _ := mem_range_self _
  inside z hz := by
    apply ((Models.space Y (Nat.succ_pos B.dim)).model.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
    change enter (i := i) c z ∉ (Models.space Y (Nat.succ_pos B.dim)).model.boundary (Models.space Y (Nat.succ_pos B.dim))
    rw [Atlas.boundary]
    intro h
    have e := (c.inward (z.1,time (i := i) c z.2)).mp h
    rw [time_eq (i := i) c ⟨hz.1.le,hz.2⟩] at e
    exact hz.1.ne e.symm
  coord := coord (i := i) c
  inverseSmooth := inverse c
  bounds y := ((param (i := i) c).symm y).2.property
  left z hz := by
    let p := (z.1,time (i := i) c z.2)
    change coord (i := i) c (param (i := i) c p) = z
    unfold coord
    rw [Homeomorph.symm_apply_apply]
    exact Prod.ext rfl (time_eq (i := i) c hz)
  right y := by
    let p := (param (i := i) c).symm y
    have eq : time (i := i) c p.2.val = p.2 := Subtype.ext (time_eq (i := i) c p.2.property)
    change c.j (p.1,time (i := i) c p.2.val) = y.val
    rw [eq]
    exact congrArg Subtype.val ((param (i := i) c).apply_symm_apply y)

end IndexGeometry.TOP08.PairedLowerLinks.Collars

namespace IndexGeometry.TOP08.PairedLowerLinks
open Geometry JointTopology Set PairedLowerSpec Models
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open P202Specs.SpheresDisks JointTopology.ReorderData.Lower

variable {B : IncomingManifold} {n : ℕ} {N : HandleData.Closed.{0} B.M.dim}
  {C : Cobordism (Charts.base B) N}
  {I : Cobordism (Charts.base B) (Charts.base B)} {K : Cobordism N N}

theorem assemble (hd : 5 ≤ B.M.dim) (hn : 0 < n)
    (c : Cylinder I) (P : HandleLayer I.outgoing C.outgoing 2 (B.M.dim+1-2))
    (s : Strip P) (h : P.old ∘ I.incoming.map = C.incoming.map)
    (u : Cylinder K) (ut : ∀ x, u.j (x,1) = K.outgoing.map x)
    (R : HandleLayer K.outgoing C.incoming (B.M.dim+1-2) 2)
    (v : Strip R) (e : R.old ∘ K.incoming.map = C.outgoing.map)
    (lo : Fin n ≃ {m // m ∈ P.marks}) (back : Fin n ≃ {m // m ∈ R.marks})
    (swap : ∀ i z, P.outgoing.map ((back i).val.1.a z) = (lo i).val.2 (free z))
    (r : Fin n → HandleData.Sphere (B.M.dim+1-2))
    (ext : Fin n → C(disk 2,(Charts.base B).X))
    (round : ∀ i, RoundFoot (lo i).val.1 (r i) (ext i))
    (apart : Pairwise fun i j => Disjoint (range (round i).chart) (range (round j).chart))
    (J : Fin n → PairedLowerSpec.Double) (t : Fin n → C(Surface 2,N.X))
    (old : ∀ i x, P.outgoing.map (t i ((J i).outside x)) =
      P.beforeStrip (I.outgoing.map (ext i x)))
    (face : ∀ i x, P.outgoing.map (t i ((J i).inside x)) =
      (lo i).val.2 (OneLayer.coord 2 x,SHemisphere.edge (r i)))
    (a : Fin n → Framing N 3 (B.M.dim-3+1))
    (dis : Pairwise fun i j => Disjoint (range (a i).a) (range (a j).a))
    (motion : ∀ i, ∃ H : C(unitInterval × Surgery.S 2,N.X),
      (∀ x : Surface 2, H (0,P202.SpheresDisks.diskBoundaryHomeomorph 3 x) = t i x) ∧
      ∀ z, H (1,z) = (a i).a (Foot.unit z,Surgery.center _))
    : Nonempty (LowerData B n) := by
  have hp : 0 < B.M.dim := by omega
  obtain ⟨leftEnd,rightEnd,sep⟩ := Ends.both c P s h u R v e
  obtain ⟨w,o,left,right⟩ := Signs.orientations (leftMark C) (rightMark C hp)
    B.orientation (Signs.leftExtends c P s h)
  let lc := Collars.chart (B := B.M) (Y := C.W) (i := leftMark C) leftEnd.collar
  let rc := Collars.chart (B := space N.toBody hp) (Y := C.W)
    (i := rightMark C hp) rightEnd.collar
  let l : Geometry.Collar (leftMark C) := ⟨_,mem_range_self lc⟩
  let b : Geometry.Collar (rightMark C hp) := ⟨_,mem_range_self rc⟩
  let D : MarkedCobordism B :=
    ⟨space C.W (Nat.succ_pos _),C.compact,w,space N.toBody hp,Models.closed N hp,o,
      leftMark C,rightMark C hp,Models.separate (cl := B.closed) C,
      Models.cover (cl := B.closed) C,l,b,left,right⟩
  obtain ⟨fwd⟩ := orderExists P lo
  obtain ⟨rev⟩ := orderExists R back
  obtain ⟨T,A,allDis,eq,null⟩ := Foot.completeFamily (M := space N.toBody hp)
    (Models.closed N hp) hd hn a dis
  refine ⟨⟨D,rfl,Charts.base B,N,C,Homeomorph.refl _,Homeomorph.refl _,Homeomorph.refl _,
    identityDiffeo (Charts.base B).toBody,identityDiffeo N.toBody,identityDiffeo C.W,rfl,rfl,
    ⟨leftEnd.collar,rightEnd.collar⟩,Charts.base B,I,c,P,h,s,K,u,ut,R,e,v,sep,
    leftEnd.germ,rightEnd.germ,leftEnd.strip,rightEnd.strip,lo,back,fwd,rev,?_,swap,
    stripEquation P s lo fwd (fun i => (back i).val.1) swap,r,ext,round,apart,
    fun i => LowerFramedMeridians.boundary (round i),J,t,old,face,T,A,allDis,?_,null⟩⟩
  · intro i
    exact ⟨leftEnd.blocksAway _ (fwd.hi i).property,rightEnd.blocksAway _ (rev.hi i).property⟩
  · intro i
    obtain ⟨H,h0,h1⟩ := motion i
    exact ⟨H,h0,fun z => (h1 z).trans (eq i z).symm⟩

/-- The same marked body carries both presentations. Each compression fixes
the starting end of its own cylinder, and the two lists at the cuts keep
their original block maps. Thus the free-face equality supplied by the
paired batch is also the one used to construct the framed meridians. -/
theorem construct : PairedLowerSpec.statement := by
  intro B hd n hn
  obtain ⟨a,r,ext,round,apart⟩ := Charts.feet B hd n
  obtain ⟨N,C,I,K,c,u,j,g,ms,bs,front,rev,lo,back,ut,hin,hout,feet,swap⟩ :=
    LowerBatchPair.construct hd hn (Charts.base B) B.connected a r ext round apart
  have eq : (fun i => (lo i).val.1) = a := funext feet
  subst a
  let i : Fin n := ⟨0,hn⟩
  obtain ⟨s,sb,st,sfix⟩ := Stages.padding C ((back i).val.1.a (r i,⟨0,by simp⟩))
  obtain ⟨v,vb,vt,vfix⟩ := Stages.padding (DualData.turn C) ((round i).chart (0,0))
  let P := Stages.withStrip (I := I) (C := C) (D := C) (by omega) front s sb st
  let Q := Stages.withStrip (I := K) (C := DualData.turn C) (D := DualData.turn C)
    (by omega) rev v vb vt
  have base : P.old ∘ I.incoming.map = C.incoming.map := by
    change s.old ∘ (j ∘ I.incoming.map) = _
    rw [hin,sfix]
  have reverseBase : Q.old ∘ K.incoming.map = C.outgoing.map := by
    change v.old ∘ (g ∘ K.incoming.map) = _
    rw [hout]
    exact vfix
  obtain ⟨J,t,old,face,A,dis,motion⟩ := LowerFramedMeridians.construct hd hn
    (I := I) (C := C) P lo (fun i => (back i).val.1) swap r ext round apart
  exact assemble (B := B) (C := C) (I := I) (K := K) hd hn
    c P ⟨s,rfl,sb,st⟩ base u ut Q ⟨v,rfl,vb,vt⟩ reverseBase
    lo back swap r ext round apart J t old face A dis motion

end IndexGeometry.TOP08.PairedLowerLinks
