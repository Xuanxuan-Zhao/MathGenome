import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedArc
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedTubeData

noncomputable section
namespace IndexGeometry.TOP08.FramedBinary
open FramedSumSpec IndexGeometry.TOP08.Geometry GEO12 IntersectionSpec
open JointTopology.Homotopy.HCover.Spec P202Specs.Topology
open scoped Manifold ContDiff Classical Topology
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{0}} {A : NormalSpec.Oriented X}
  {m : ℕ} {R : NormalMapSpec.Representative m A} {b : R.M}
  {P : Space} {S : FramedSumSpec.Sphere P} {h : P.dim + P.dim = R.M.dim}
  {n q k : ℕ}
open Set Filter FramedBinarySpec FramedArcSpec
variable {ι : Type} {l r : Sheet S R b h} {o : ι → Sheet S R b h} {c : ℝ}

theorem latitude_bounds (S : FramedSumSpec.Sphere P) (x : P) :
    -1 ≤ S.radial x 0 ∧ S.radial x 0 ≤ 1 := by
  have h : S.radial x ∈ Set.range S.radial := Set.mem_range_self x
  rw [S.onto] at h
  have e : ∑ i, (S.radial x i)^2 = 1 := h
  have b := Finset.single_le_sum (f := fun i => (S.radial x i)^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ (0 : Fin (P.dim+1)))
  constructor <;> nlinarith

theorem smooth_of_radial {Y : Type} [TopologicalSpace Y] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Z : Type} [TopologicalSpace Z] {I : ModelWithCorners ℝ V Z} [ChartedSpace Z Y] (S : FramedSumSpec.Sphere P) (r : C(Y,P))
    (sm : ContMDiff I 𝓘(ℝ,E (P.dim+1)) ∞ (S.radial ∘ r)) :
    ContMDiff I P.model ∞ r := by
  intro x
  let y := r x
  let a := extChartAt P.model y
  let F := S.radial ∘ a.symm
  have hi : P.model.IsInteriorPoint y := by
    apply (P.model.isInteriorPoint_iff_not_isBoundaryPoint y).mpr
    change y ∉ P.model.boundary P
    simp [S.closed.2]
  have nh := range_mem_nhds_isInteriorPoint hi
  have cf : ContDiffAt ℝ ∞ F (a y) := by
    apply ContMDiffAt.contDiffAt
    exact (S.smooth _).comp _ ((contMDiffWithinAt_extChartAt_symm_range_self y).contMDiffAt nh)
  have inj : Function.Injective (fderiv ℝ F (a y)) := by
    have eq := ((S.smooth y).mdifferentiableAt (by simp)).mfderiv_abuse
    rw [fderivWithin_of_mem_nhds nh] at eq
    simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
      Function.id_comp] at eq
    change Function.Injective (fderiv ℝ (S.radial ∘ (extChartAt P.model y).symm)
      (extChartAt P.model y y))
    rw [← eq]
    exact S.regular y
  let A := fderiv ℝ F (a y)
  obtain ⟨L,hL⟩ := A.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let B := L.toContinuousLinearMap
  have eq : B.comp A = (ContinuousLinearEquiv.refl ℝ (E P.dim) : E P.dim →L[ℝ] E P.dim) := by
    apply ContinuousLinearMap.ext; intro u
    exact DFunLike.congr_fun hL u
  have d := B.hasFDerivAt.comp (a y) (cf.differentiableAt (by simp)).hasFDerivAt
  change HasFDerivAt (B ∘ F) (B.comp A) (a y) at d
  rw [eq] at d
  have c := B.contDiff.contDiffAt.comp (a y) cf
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := c.toOpenPartialHomeomorph _ d hn
  have src : a y ∈ e.source := c.mem_toOpenPartialHomeomorph_source d hn
  have inv : ContDiffAt ℝ ∞ e.symm (B (S.radial (r x))) := by
    have cl : ContDiffAt ℝ ∞ e.symm (B (F (a y))) := c.to_localInverse d hn
    rwa [show F (a y) = S.radial (r x) by
      unfold F; rw [Function.comp_apply,a.left_inv (mem_extChartAt_source y)]] at cl
  have comp := inv.contMDiffAt.comp x (B.contDiff.contMDiff.contMDiffAt.comp x (sm x))
  have invx : e.symm (B (S.radial (r x))) = a y := by
    convert e.left_inv src using 2
    change B (S.radial (r x)) = B (F (a y))
    rw [show F (a y) = S.radial (r x) by
      unfold F; rw [Function.comp_apply,a.left_inv (mem_extChartAt_source y)]]
  have ca : ContMDiffAt 𝓘(ℝ,E P.dim) P.model ∞ a.symm (e.symm (B (S.radial (r x)))) := by
    rw [invx]
    exact (contMDiffWithinAt_extChartAt_symm_range_self y).contMDiffAt nh
  apply (ca.comp x comp).congr_of_eventuallyEq
  have h1 : ∀ᶠ z in 𝓝 x, r z ∈ a.source :=
    r.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source y).mem_nhds (mem_extChartAt_source y))
  have h2 : ∀ᶠ z in 𝓝 x, a (r z) ∈ e.source :=
    ((continuousAt_extChartAt (I:=P.model) y).comp (f:=r) r.continuous.continuousAt).preimage_mem_nhds (e.open_source.mem_nhds src)
  filter_upwards [h1,h2] with z hz he
  change r z = a.symm (e.symm (B (S.radial (r z))))
  have h : B (S.radial (r z)) = e (a (r z)) := by
    change _ = B (S.radial (a.symm (a (r z))))
    rw [a.left_inv hz]
  rw [h,e.left_inv he,a.left_inv hz]


theorem pole (S : FramedSumSpec.Sphere P) (s : ℝ) (hs : s ^ 2 = 1) :
    ∃! x, S.radial x 0 = s := by
  let v : E (P.dim+1) := fun i => if i = 0 then s else 0
  have mem : v ∈ range S.radial := by
    rw [S.onto]
    change ∑ i, (v i)^2 = 1
    simp [v,ite_pow,hs]
  obtain ⟨x,hx⟩ := mem
  refine ⟨x,by simp [hx,v],?_⟩
  intro y hy
  have e : S.radial y ∈ range S.radial := mem_range_self _
  rw [S.onto] at e
  change ∑ i, (S.radial y i)^2 = 1 at e
  rw [Fin.sum_univ_succ,hy,hs,add_eq_left] at e
  apply S.emb.injective
  rw [hx]
  funext i
  refine Fin.cases (by simpa [v] using hy) ?_ i
  intro j
  have le := Finset.single_le_sum (f := fun i : Fin P.dim => (S.radial y i.succ)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  simp [v]
  nlinarith

theorem Clear.unique (hc : Clear l r o c) {i : Option (Option ι)}
    (hi : i = none ∨ i = some none) {x : P} (hx : c ≤ |S.radial x 0|) :
    ∀ k y, baseMap (family l r o k).lift y = baseMap (family l r o i).lift x → (k,y) = (i,x) := by
  intro k y e
  exact by_contra fun ne => hx.not_gt (hc i k x y hi (Ne.symm ne) e.symm)

theorem normal_germ (p : Sheet S R b h) (x : P) (t : ℝ) (i : Fin P.dim) :
    ∃ g : ℝ → R.M, Germ p x t g ∧
      @id (E R.M.dim) (mfderiv 𝓘(ℝ,ℝ) R.M.model g t (1 : ℝ)) = p.N i x := by
  obtain ⟨g,e,sm,d⟩ := FramedArc.realizeVelocity (baseMap p.lift x)
    (p.inside ⟨x,rfl⟩) t (p.N i x)
  refine ⟨g,⟨e,sm,?_⟩,d⟩
  rw [d]
  rintro ⟨w,hw⟩
  have pair : (w,(0 : E P.dim)) = ((0 : E P.dim), Pi.single i (1 : ℝ)) := by
    apply (p.framed.2 x).1
    simp [Pi.single_apply,ite_smul,hw]
  have bad := congrArg (fun z : E P.dim × E P.dim => z.2 i) pair
  simp at bad

theorem pole_arc [ConnectedSpace R.M] [Finite ι] (hc : Clear l r o c)
    (hc' : c < 1) {x y : P} (hx : S.radial x 0 = 1) (hy : S.radial y 0 = -1)
    (g k : ℝ → R.M) (hg : Germ l x 0 g) (hk : Germ r y 1 k) :
    ∃ γ : ℝ → Total b, Continuous γ ∧ range γ ⊆ interiorLift b ∧
      γ 0 = l.lift x ∧ γ 1 = r.lift y ∧
      let f := fun t => down (γ t)
      InjOn f (Icc 0 1) ∧
      (∀ᶠ t in 𝓝ˢ (Icc (0 : ℝ) 1), ContMDiffAt 𝓘(ℝ,ℝ) R.M.model ∞ f t ∧
        mfderiv 𝓘(ℝ,ℝ) R.M.model f t (1 : ℝ) ≠ 0) ∧
      (∀ t ∈ Ioo 0 1, ∀ i z, f t ≠ baseMap (family l r o i).lift z) ∧
      f =ᶠ[𝓝 0] g ∧ f =ᶠ[𝓝 1] k := by
  obtain ⟨γ,ct,ins,start,finish,inj,reg,avoid,left,right⟩ :=
    FramedArc.connect R b P S h (family l r o) none (some none) x y (by simp)
      (hc.unique (.inl rfl) (by simpa [hx] using hc'.le))
      (hc.unique (.inr rfl) (by simpa [hy] using hc'.le))
      (some g) (some k) (by simpa [family] using hg) (by simpa [family] using hk)
  exact ⟨γ,ct,ins,start,finish,inj,reg,avoid,left g rfl,right k rfl⟩

namespace Meridian
open Cuts

theorem tail_apply (x : E (k+1)) (i : Fin k) : tail k x i = x i.succ := rfl

theorem tail_sq {x : E (k+1)} (hx : ∑ i, x i ^ 2 = 1) :
    ∑ i, (tail k x i)^2 = 1-(x 0)^2 := by
  rw [Fin.sum_univ_succ] at hx
  simp only [tail_apply]
  linarith

theorem unit (S : FramedSumSpec.Sphere P) (x : P) : ∑ i, (S.radial x i)^2 = 1 := by
  have m : S.radial x ∈ range S.radial := mem_range_self _
  rw [S.onto] at m
  exact m

theorem tail_unique (S : FramedSumSpec.Sphere P) {x y : P}
    (e : tail P.dim (S.radial x) = tail P.dim (S.radial y))
    (sg : 0 ≤ S.radial x 0 * S.radial y 0) : x = y := by
  have a := tail_sq (unit S x)
  rw [e,tail_sq (unit S y)] at a
  apply S.emb.injective
  funext i
  have z : S.radial x 0 = S.radial y 0 := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp (show S.radial x 0 ^ 2 = S.radial y 0 ^ 2 by linarith)) with h|h
    · exact h
    · rw [h] at sg ⊢; nlinarith
  exact Fin.cases z (fun j => congrFun e j) i

theorem compact_line (k : ℕ) : IsCompact (line k) := isCompact_Icc.prod isCompact_singleton

theorem uniform_radius {s : Set (TubePoint k)} (hs : s ∈ 𝓝ˢ (line k)) :
    ∃ ε : ℝ, 0 < ε ∧ Cylinder k ε ⊆ s := by
  rw [line,isCompact_Icc.nhdsSet_prod_eq isCompact_singleton,nhdsSet_singleton] at hs
  obtain ⟨u,hu,v,hv,h⟩ := Filter.mem_prod_iff.mp hs
  obtain ⟨ε,hε,e⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨ε,hε,fun p hp => h ⟨subset_of_mem_nhdsSet hu hp.1,e ?_⟩⟩
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
  exact max_lt hp.2.1 hp.2.2

theorem tail_cont (S : FramedSumSpec.Sphere P) :
    Continuous (fun x => tail P.dim (S.radial x)) :=
  (tail P.dim).continuous.comp S.smooth.continuous

theorem tail_zero {x : P} (hx : S.radial x 0 ^ 2 = 1) : tail P.dim (S.radial x) = 0 := by
  funext i
  have le := Finset.single_le_sum (f:=fun j => (tail P.dim (S.radial x) j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [tail_sq (unit S x),hx] at le
  change tail P.dim (S.radial x) i = 0
  nlinarith

/-- Disks close to the zero section on the specified hemisphere lie in
any given neighborhood of the corresponding pole. -/
theorem pole_neighborhood {n s : ℝ} (hn : n^2 = 1) {x : P} (hx : S.radial x 0 = n)
    {U : Set P} (hu : U ∈ 𝓝 x) :
    ∀ᶠ z in 𝓝ˢ (line P.dim), ∀ y, 0 < n*S.radial y 0 → z = atEnd s (S.radial y) → y ∈ U := by
  have : CompactSpace P := S.closed.1
  let K := {y | 0 ≤ n*S.radial y 0} ∩ (interior U)ᶜ
  have cl : IsClosed K := (isClosed_le continuous_const
    (continuous_const.mul ((continuous_apply _).comp S.smooth.continuous))).inter
      isOpen_interior.isClosed_compl
  let D := (fun y => tail P.dim (S.radial y)) '' K
  have cd : IsClosed D := (cl.isCompact.image (tail_cont S)).isClosed
  have hz : (0 : E P.dim) ∉ D := by
    rintro ⟨y,⟨hp,hq⟩,e⟩
    have xy := tail_unique S (x:=x) (y:=y) ((tail_zero (hx ▸ hn : S.radial x 0 ^ 2 = 1)).trans e.symm)
      (by rw [hx]; exact hp)
    exact hq (xy ▸ mem_interior_iff_mem_nhds.mpr hu)
  rw [eventually_nhdsSet_iff_forall]
  rintro ⟨a,v⟩ ⟨_,hv⟩
  change v = 0 at hv
  subst v
  have h : ∀ᶠ z : TubePoint P.dim in 𝓝 (a,0), z.2.1 ∉ D :=
    (continuous_snd.fst.continuousAt (x := ((a,0) : TubePoint P.dim))).eventually (cd.isOpen_compl.eventually_mem hz)
  filter_upwards [h] with z h' y hp eq
  by_contra hny
  exact h' ⟨y,⟨hp.le,fun hy => hny (interior_subset hy)⟩,by rw [eq]; rfl⟩

/-- If the axis can meet a sheet only inside U, the same holds on some
open tube. This permits shrinking before choosing any cut levels. -/
theorem avoid_outside {M : Space} {g : TubePoint k → M} {a : P → M}
    [CompactSpace P] (cg : ∀ z ∈ line k, ContinuousAt g z) (ca : Continuous a)
    {U : Set P} (eq : ∀ z ∈ line k, ∀ x, g z = a x → U ∈ 𝓝 x) :
    ∀ᶠ z in 𝓝ˢ (line k), ∀ x, g z = a x → x ∈ U := by
  have cl := (isOpen_interior.isClosed_compl.isCompact.image ca (s:=(interior U)ᶜ)).isClosed
  rw [eventually_nhdsSet_iff_forall]
  intro z hz
  have nm : g z ∉ a '' (interior U)ᶜ := by
    rintro ⟨x,hx,h⟩
    exact hx (mem_interior_iff_mem_nhds.mpr (eq z hz x h.symm))
  filter_upwards [(cg z hz).eventually (cl.isOpen_compl.eventually_mem nm)] with w hw x e
  by_contra hn
  exact hw ⟨x,fun h => hn (interior_subset h),e.symm⟩

theorem thin_end [ConnectedSpace R.M] {G : TubePoint P.dim → Total b}
    {J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1)} {s n : ℝ} (hn : n^2 = 1)
    (hs : s ∈ Icc (0:ℝ) 1) {a : Sheet S R b h} {x : P} (hx : S.radial x 0 = n)
    (ct : ∀ᶠ y in 𝓝 x, Contact a s n J G y)
    (cg : ∀ z ∈ line P.dim, ContinuousAt (down ∘ G) z)
    (clean : ∀ z ∈ line P.dim, ∀ y, down (G z) = baseMap a.lift y → y = x)
    {V : Set (TubePoint P.dim)} (hv : V ∈ 𝓝ˢ (line P.dim)) (inj : InjOn (down ∘ G) V) :
    ∀ᶠ z in 𝓝ˢ (line P.dim),
      (∀ y, down (G z) = baseMap a.lift y → z = atEnd s (S.radial y) ∧ 0 < n*S.radial y 0) ∧
      (∀ y, 0 < n*S.radial y 0 → z = atEnd s (S.radial y) → Contact a s n J G y) := by
  have : CompactSpace P := S.closed.1
  have hh : atEnd s (S.radial x) ∈ line P.dim :=
    ⟨hs,show (tail P.dim (S.radial x),(0 : E (P.dim-1))) = 0 by
      rw [tail_zero (by rw [hx,hn] : S.radial x 0 ^ 2 = 1)]; rfl⟩
  let U := {y | Contact a s n J G y ∧ atEnd s (S.radial y) ∈ V ∧ 0 < n*S.radial y 0}
  have hu : U ∈ 𝓝 x := by
    have ca : Continuous (fun y => atEnd s (S.radial y)) :=
      continuous_const.prodMk ((tail_cont S).prodMk continuous_const)
    have cp : Continuous (fun y => n*S.radial y 0) :=
      continuous_const.mul ((continuous_apply _).comp S.smooth.continuous)
    exact ct.and (Filter.Eventually.and (ca.continuousAt.preimage_mem_nhds (mem_nhdsSet_iff_forall.mp hv _ hh) :
      ∀ᶠ y in 𝓝 x, atEnd s (S.radial y) ∈ V)
      (cp.continuousAt.eventually (lt_mem_nhds (by dsimp; rw [hx,← pow_two,hn]; norm_num))))
  have h := avoid_outside cg a.immersed.1.continuous (U:=U) (by
    intro z hz y e
    rw [clean z hz y e]; exact hu)
  filter_upwards [h,hv,pole_neighborhood (s:=s) hn hx hu] with z hz zv e
  refine ⟨fun y ey => ?_,fun y hy eq => (e y hy eq).1⟩
  obtain ⟨c,v,p⟩ := hz y ey
  exact ⟨inj zv v (ey.trans (congrArg down c.1.symm)),p⟩

open private FramedArc.localInj from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedArc in
theorem local_inj {M : Space} {F : TubePoint k → M} {x : TubePoint k}
    (h : ContMDiffAt 𝓘(ℝ,TubePoint k) M.model ∞ F x)
    (hi : Function.Injective (mfderiv 𝓘(ℝ,TubePoint k) M.model F x)) :
    ∃ U ∈ 𝓝 x, InjOn F U := by
  let G := extChartAt M.model (F x) ∘ F
  have c : ContDiffAt ℝ 1 G x := by
    have hc := (contMDiffAt_iff.mp (h.of_le (m:=1) (by simp))).2
    simp only [extChartAt_model_space_eq_id,modelWithCornersSelf_coe,
      range_id,contDiffWithinAt_univ,PartialEquiv.refl_symm,PartialEquiv.refl_coe,
      Function.comp_id] at hc
    exact hc
  have md := (h.mdifferentiableAt (by simp)).mfderiv_abuse
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,modelWithCornersSelf_coe,
    range_id,fderivWithin_univ,PartialEquiv.refl_symm,PartialEquiv.refl_coe,Function.comp_id] at md
  have ie : Function.Injective (fderiv ℝ G x) := by
    intro a b e
    apply hi
    exact (DFunLike.congr_fun md a).trans (e.trans (DFunLike.congr_fun md b).symm)
  obtain ⟨U,m,i⟩ := FramedArc.localInj (c.hasStrictFDerivAt one_ne_zero) ie
  exact ⟨U,m,fun _ ha _ hb eq => i ha hb (congrArg (extChartAt M.model (F x)) eq)⟩

theorem shrink [ConnectedSpace R.M] [Finite ι] {c : ℝ} (hc : Clear l r o c) (hi : c < 1)
    {x y : P} (hx : S.radial x 0 = 1) (hy : S.radial y 0 = -1)
    {G : TubePoint P.dim → Total b} {J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1)}
    (rg : ∀ᶠ z in 𝓝ˢ (line P.dim), RegularAt (R:=R) (P:=P) G z)
    (inj : InjOn (fun t => down (G (t,0))) (Icc (0:ℝ) 1))
    (avoid : ∀ t ∈ Ioo (0:ℝ) 1, ∀ i z, down (G (t,0)) ≠ baseMap (family l r o i).lift z)
    (ctL : ∀ᶠ z in 𝓝 x, Contact l 0 1 J G z)
    (ctR : ∀ᶠ z in 𝓝 y, Contact r 1 (-1) J G z) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ B : Tube l r o ε, B.G = G ∧ B.J = J := by
  have : CompactSpace P := S.closed.1
  have atLine (z) (hz : z ∈ line P.dim) := subset_of_mem_nhdsSet rg hz
  have cg (z) (hz : z ∈ line P.dim) : ContinuousAt (down ∘ G) z :=
    (atLine z hz).smooth.continuousAt
  have il : InjOn (down ∘ G) (line P.dim) := by
    rintro ⟨a,u⟩ ⟨ha,hu⟩ ⟨t,v⟩ ⟨ht,hv⟩ e
    change u = 0 at hu
    change v = 0 at hv
    subst u v
    exact Prod.ext (inj ha ht e) rfl
  obtain ⟨V,hv,iv⟩ := il.exists_mem_nhdsSet (compact_line _) cg (fun z hz =>
    local_inj (atLine z hz).smooth (atLine z hz).regular)
  have L0 : G (0,0) = l.lift x := by
    have e := ctL.self_of_nhds.1
    rwa [atEnd,tail_zero (by rw [hx,one_pow] : S.radial x 0 ^ 2 = 1)] at e
  have R1 : G (1,0) = r.lift y := by
    have e := ctR.self_of_nhds.1
    rwa [atEnd,tail_zero (by rw [hy]; norm_num : S.radial y 0 ^ 2 = 1)] at e
  have hits : ∀ z ∈ line P.dim, ∀ i v, down (G z) = baseMap (family l r o i).lift v →
      (i,v) = (none,x) ∨ (i,v) = (some none,y) := by
    rintro ⟨t,u⟩ ⟨ht,hu⟩ i v eq
    change u = 0 at hu
    subst u
    rcases (show 0 ≤ t from ht.1).eq_or_lt with h|a
    · subst t; rw [L0] at eq
      exact .inl (hc.unique (.inl rfl) (by simpa [hx] using hi.le) i v eq.symm)
    rcases (show t ≤ 1 from ht.2).eq_or_lt with h|a'
    · subst t; rw [R1] at eq
      exact .inr (hc.unique (.inr rfl) (by simpa [hy] using hi.le) i v eq.symm)
    exact (avoid t ⟨a,a'⟩ i v eq).elim
  have left := thin_end (by norm_num) (by constructor <;> norm_num) hx ctL cg (by
    intro z hz v e
    simpa using hits z hz none v e) hv iv
  have right := thin_end (by norm_num) (by constructor <;> norm_num) hy ctR cg (by
    intro z hz v e
    simpa using hits z hz (some none) v e) hv iv
  have no : ∀ᶠ z in 𝓝ˢ (line P.dim), ∀ i v, down (G z) ≠ baseMap (o i).lift v := by
    apply eventually_all.mpr
    intro i
    have so := avoid_outside cg (o i).immersed.1.continuous (U:=∅) (by
      intro z hz v e
      simpa using hits z hz (some (some i)) v e)
    exact so.mono fun z h v e => h v e
  obtain ⟨ε,hε,q⟩ := uniform_radius (inter_mem hv (rg.and (left.and (right.and no))))
  refine ⟨ε,hε,⟨J,G,fun z hz => (q hz).2.1.cont,fun z hz => (q hz).2.1.inside,
    fun z hz => (q hz).2.1.smooth,fun z hz => (q hz).2.1.regular,
    iv.mono (fun _ hz => (q hz).1),?_,?_,?_,?_,fun z hz => (q hz).2.2.2.2⟩,rfl,rfl⟩
  · exact fun z h hz => (q hz).2.2.1.2 z h rfl
  · exact fun z h hz => (q hz).2.2.2.1.2 z h rfl
  · intro z hz v e
    simpa using (q hz).2.2.1.1 v e
  · intro z hz v e
    simpa using (q hz).2.2.2.1.1 v e

def capScale (v : E k) := Real.smoothTransition (2-2*(∑ i, v i ^ 2) - 1/2)
def capTail (v : E k) := capScale v • v

theorem capTail_bound (v : E k) : (∑ i, capTail v i ^ 2) < 1 := by
  by_cases h : 3/4 ≤ ∑ i, v i ^ 2
  · have z : capScale v = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [capTail,z]
  have a : 0 ≤ capScale v := Real.smoothTransition.nonneg _
  have b : capScale v ≤ 1 := Real.smoothTransition.le_one _
  simp only [capTail,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  exact (mul_le_of_le_one_left (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (show capScale v ^ 2 ≤ 1 by nlinarith)).trans_lt (by linarith)

def capVec (n : ℝ) (v : E k) : E (k+1) :=
  Fin.cons (α:=fun _ => ℝ) (n * Real.sqrt (1 - ∑ i, capTail v i ^ 2)) (capTail v)

theorem capVec_unit {n : ℝ} (hn : n^2 = 1) (v : E k) :
    ∑ i, capVec n v i ^ 2 = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [capVec,Fin.cons_zero,Fin.cons_succ,mul_pow,hn,one_mul,
    Real.sq_sqrt (sub_nonneg.mpr (capTail_bound v).le)]
  ring

theorem capVec_smooth (n : ℝ) : ContDiff ℝ ∞ (capVec (k:=k) n) := by
  have s : ContDiff ℝ ∞ (capScale (k:=k)) := by
    unfold capScale
    exact Real.smoothTransition.contDiff.comp (by fun_prop :
      ContDiff ℝ ∞ (fun v : E k => 2-2*(∑ i, v i ^ 2) - 1/2))
  have c : ContDiff ℝ ∞ (capTail (k:=k)) := s.smul contDiff_id
  apply contDiff_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [capVec,Fin.cons_zero]
    apply contDiff_const.mul
    apply ContDiff.sqrt
    · fun_prop
    · exact fun v => (sub_pos.mpr (capTail_bound v)).ne'
  · simp only [capVec,Fin.cons_succ]
    exact contDiff_pi.mp c j

theorem cap_section (S : FramedSumSpec.Sphere P) {n : ℝ} (hn : n^2 = 1) {x : P}
    (hx : S.radial x 0 = n) :
    ∃ H : C(E P.dim,P), ContMDiff 𝓘(ℝ,E P.dim) P.model ∞ H ∧ H 0 = x ∧
      ∀ᶠ y in 𝓝 x, H (tail P.dim (S.radial y)) = y := by
  have mem (v : E P.dim) : capVec n v ∈ range S.radial := by
    rw [S.onto]; exact capVec_unit hn v
  choose H e using mem
  have sm := capVec_smooth (k:=P.dim) n
  have he : S.radial ∘ H = capVec n := funext e
  have c : Continuous H := S.emb.continuous_iff.mpr (he.symm ▸ sm.continuous)
  have inv : ∀ᶠ y in 𝓝 x, H (tail P.dim (S.radial y)) = y := by
    have ct := (continuous_apply (0 : Fin (P.dim+1))).comp S.smooth.continuous
    have a : 0 < n*S.radial x 0 := by rw [hx,← pow_two,hn]; norm_num
    have b : 3/4 < S.radial x 0 ^ 2 := by rw [hx,hn]; norm_num
    filter_upwards [(continuous_const.mul ct).continuousAt.eventually (lt_mem_nhds a),
      (ct.pow 2).continuousAt.eventually (lt_mem_nhds b)] with y hy hy'
    change 0 < n*S.radial y 0 at hy
    change 3/4 < S.radial y 0 ^ 2 at hy'
    apply tail_unique S
    · rw [e]
      have cs : capScale (tail P.dim (S.radial y)) = 1 :=
        Real.smoothTransition.one_of_one_le (by rw [tail_sq (unit S y)]; linarith)
      ext i
      simp [tail_apply,capVec,capTail,cs]
    · rw [e,capVec,Fin.cons_zero,mul_right_comm]
      exact mul_nonneg hy.le (Real.sqrt_nonneg _)
  refine ⟨⟨H,c⟩,smooth_of_radial S _ ?_,?_,inv⟩
  · rw [ContinuousMap.coe_mk,he]
    exact sm.contMDiff
  · have h := inv.self_of_nhds
    rw [tail_zero (by rw [hx,hn] : S.radial x 0 ^ 2 = 1)] at h
    exact h

variable {a : Sheet S R b h} {n s : ℝ}

def inChart (a : Sheet S R b h) (m : R.M) (i : Fin P.dim) (y : P) : E R.M.dim :=
  mfderiv R.M.model 𝓘(ℝ,E R.M.dim) (extChartAt R.M.model m) (baseMap a.lift y) (a.N i y)

theorem inChart_smooth {m : R.M} {y : P}
    (h : baseMap a.lift y ∈ (extChartAt R.M.model m).source) (i : Fin P.dim) :
    ContMDiffAt P.model 𝓘(ℝ,E R.M.dim) ∞ (inChart a m i) y := by
  let F := fun z => (⟨baseMap a.lift z,a.N i z⟩ : TangentBundle R.M.model R.M)
  have sm : ContMDiffAt R.M.model 𝓘(ℝ,E R.M.dim) ∞ (extChartAt R.M.model m)
      (baseMap a.lift y) := contMDiffAt_extChartAt' (by
        simpa only [extChartAt_source] using h)
  have step := (sm.contMDiffAt_tangentMap (X:=F y) (m:=∞) (by simp)).comp y ((a.framed.1 i) y)
  exact (contMDiff_snd_tangentBundle_modelSpace _ 𝓘(ℝ,E R.M.dim) (n:=∞)).contMDiffAt.comp y step

def pad (a : Sheet S R b h) (m : R.M) (s n : ℝ) (H : C(E P.dim,P))
    (J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1)) (z : TubePoint P.dim) : E R.M.dim :=
  let y := H z.2.1
  let p := J.symm (n*(z.1-s),z.2.2)
  extChartAt R.M.model m (baseMap a.lift y) + ∑ i, p i • inChart a m i y

theorem pad_smooth {m : R.M} {H : C(E P.dim,P)}
    (sh : ContMDiff 𝓘(ℝ,E P.dim) P.model ∞ H)
    {z : TubePoint P.dim} (hz : baseMap a.lift (H z.2.1) ∈ (extChartAt R.M.model m).source)
    (s n : ℝ) (J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1)) :
    ContDiffAt ℝ ∞ (pad a m s n H J) z := by
  have sm : ContMDiffAt R.M.model 𝓘(ℝ,E R.M.dim) ∞ (extChartAt R.M.model m)
      (baseMap a.lift (H z.2.1)) := contMDiffAt_extChartAt' (by
        simpa only [extChartAt_source] using hz)
  have hq : ContMDiff 𝓘(ℝ,TubePoint P.dim) P.model ∞ (fun z : TubePoint P.dim => H z.2.1) :=
    sh.comp ((contDiff_fst.comp contDiff_snd).contMDiff)
  have sq := (sm.comp _ (a.immersed.1 _)).comp z (hq z)
  have cn (i : Fin P.dim) : ContDiffAt ℝ ∞ (fun z : TubePoint P.dim => inChart a m i (H z.2.1)) z :=
    ((inChart_smooth hz i).comp (f:=fun z : TubePoint P.dim => H z.2.1) z (hq z)).contDiffAt
  have hJ : ContDiff ℝ ∞ J.symm := J.symm.toContinuousLinearEquiv.contDiff
  unfold pad
  apply sq.contDiffAt.add
  apply ContDiffAt.sum
  intro i _
  have co : ContDiffAt ℝ ∞ (fun x : TubePoint P.dim => J.symm (n * (x.1 - s), x.2.2) i) z := by fun_prop
  exact co.smul (cn i)

theorem pad_axis {m : R.M} {H : C(E P.dim,P)}
    {J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1)} {y : P} (hy : H (tail P.dim (S.radial y)) = y)
    (s n : ℝ) : pad a m s n H J (atEnd s (S.radial y)) = extChartAt R.M.model m (baseMap a.lift y) := by
  simp [pad,atEnd,hy,show J.symm (0,0) = 0 from map_zero J.symm]

theorem pad_linear {m : R.M} {H : C(E P.dim,P)} {s n : ℝ} (hn : n^2 = 1)
    {J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1)} {y : P} (hy : H (tail P.dim (S.radial y)) = y)
    (i : Fin P.dim) (t : ℝ) :
    pad a m s n H J (atEnd s (S.radial y) + t • firstColumn n (J (Pi.single i 1))) =
      extChartAt R.M.model m (baseMap a.lift y) + t • inChart a m i y := by
  let v := J (Pi.single i 1)
  have pair : (n*(s+t*(n*v.1)-s),t • v.2) = t • v := by
    refine Prod.ext ?_ rfl
    change n*(s+t*(n*v.1)-s) = t * v.1
    linear_combination t*v.1*hn
  simp only [pad,atEnd,firstColumn,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_zero,add_zero,zero_add,hy,smul_eq_mul]
  rw [pair,map_smul,show J.symm v = _ from J.symm_apply_apply _]
  simp [Pi.single_apply,ite_smul]

theorem pad_deriv {m : R.M} {H : C(E P.dim,P)} {s n : ℝ} (hn : n^2 = 1)
    {J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1)} {y : P} (hy : H (tail P.dim (S.radial y)) = y)
    (hp : ContDiffAt ℝ ∞ (pad a m s n H J) (atEnd s (S.radial y))) (i : Fin P.dim) :
    fderiv ℝ (pad a m s n H J) (atEnd s (S.radial y)) (firstColumn n (J (Pi.single i 1))) =
      inChart a m i y := by
  let v := firstColumn n (J (Pi.single i 1))
  let q := atEnd s (S.radial y)
  have dg : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add q
  have D := (hp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 dg (by simp [q])
  have e : pad a m s n H J ∘ (fun t : ℝ => q + t • v) =
      fun t => extChartAt R.M.model m (baseMap a.lift y) + t • inChart a m i y :=
    funext (pad_linear hn hy i)
  rw [e] at D
  apply D.unique
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (inChart a m i y)).const_add
    (extChartAt R.M.model m (baseMap a.lift y))

theorem end_coordinates (a : Sheet S R b h) (s : ℝ) (hn : n^2 = 1) {x : P}
    (hx : S.radial x 0 = n) (J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1)) :
    ∃ g : TubePoint P.dim → R.M,
      (∀ᶠ z in 𝓝 (s,0), ContMDiffAt 𝓘(ℝ,TubePoint P.dim) R.M.model ∞ g z) ∧
      ∀ᶠ y in 𝓝 x, g (atEnd s (S.radial y)) = baseMap a.lift y ∧ ∀ i,
        (mfderiv 𝓘(ℝ,TubePoint P.dim) R.M.model g (atEnd s (S.radial y))
          (firstColumn n (J (Pi.single i 1))) : E R.M.dim) = a.N i y := by
  obtain ⟨H,sh,h0,inv⟩ := cap_section S hn hx
  let m := baseMap a.lift x
  let e := extChartAt R.M.model m
  let p := pad a m s n H J
  let q : TubePoint P.dim := (s,0)
  have hq : atEnd s (S.radial x) = q := by
    rw [atEnd,tail_zero (by rw [hx,hn] : S.radial x 0 ^ 2 = 1)]; rfl
  have ep : p q = e m := by rw [← hq]; exact pad_axis inv.self_of_nhds s n
  have em : e.source ∈ 𝓝 m := (isOpen_extChartAt_source m).mem_nhds (mem_extChartAt_source m)
  have src := (a.immersed.1.continuous.continuousAt (x:=x)).eventually (eventually_mem_set.mpr em)
  have hp : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ p z := by
    have ch : ContinuousAt (fun z : TubePoint P.dim => H z.2.1) q := by fun_prop
    have th : Tendsto (fun z : TubePoint P.dim => H z.2.1) (𝓝 q) (𝓝 x) := by
      rw [← h0]; exact ch
    filter_upwards [th.eventually src] with z hz using pad_smooth sh hz s n J
  have ht : p q ∈ interior e.target := by
    rw [ep]; exact R.M.model.isInteriorPoint_iff.mp (a.inside ⟨x,rfl⟩)
  have et := hp.self_of_nhds.continuousAt.eventually (isOpen_interior.eventually_mem ht)
  have ce (z : E R.M.dim) (hz : z ∈ interior e.target) :
      ContMDiffAt 𝓘(ℝ,E R.M.dim) R.M.model ∞ e.symm z :=
    (contMDiffOn_extChartAt_symm m _ (interior_subset hz)).contMDiffAt
      (mem_interior_iff_mem_nhds.mp hz)
  refine ⟨e.symm ∘ p,?_,?_⟩
  · filter_upwards [hp,et] with z hz he using (ce _ he).comp z hz.contMDiffAt
  have cq : Tendsto (fun y => atEnd s (S.radial y)) (𝓝 x) (𝓝 q) := by
    rw [← hq]
    exact (continuous_const.prodMk ((tail_cont S).prodMk continuous_const)).continuousAt
  filter_upwards [inv,src,cq.eventually hp,cq.eventually et] with y hy hs hd he
  have eq : p (atEnd s (S.radial y)) = e (baseMap a.lift y) := pad_axis hy s n
  refine ⟨by rw [Function.comp_apply,eq]; exact e.left_inv hs,?_⟩
  intro i
  have de := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hs
  have hr : range R.M.model ∈ 𝓝 (e (baseMap a.lift y)) := by
    rw [← eq]
    exact mem_of_superset (mem_interior_iff_mem_nhds.mp he) (extChartAt_target_subset_range m)
  rw [mfderivWithin_of_mem_nhds hr] at de
  rw [mfderiv_comp _ ((ce _ he).mdifferentiableAt (by simp))
    (hd.contMDiffAt.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  change (mfderiv 𝓘(ℝ,E R.M.dim) R.M.model e.symm (p (atEnd s (S.radial y)))
    (fderiv ℝ p (atEnd s (S.radial y)) (firstColumn n (J (Pi.single i 1)))) : E R.M.dim) = _
  rw [show fderiv ℝ p (atEnd s (S.radial y)) (firstColumn n (J (Pi.single i 1))) =
    inChart a m i y from pad_deriv hn hy hd i,eq]
  exact DFunLike.congr_fun de (a.N i y)

theorem end_regular (a : Sheet S R b h) (s n : ℝ) {x : P}
    (J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1)) (g : TubePoint P.dim → R.M)
    (hg : ContMDiffAt 𝓘(ℝ,TubePoint P.dim) R.M.model ∞ g (atEnd s (S.radial x)))
    (he : ∀ᶠ y in 𝓝 x, g (atEnd s (S.radial y)) = baseMap a.lift y ∧ ∀ i,
        (mfderiv 𝓘(ℝ,TubePoint P.dim) R.M.model g (atEnd s (S.radial y))
          (firstColumn n (J (Pi.single i 1))) : E R.M.dim) = a.N i y) :
    Function.Bijective (mfderiv 𝓘(ℝ,TubePoint P.dim) R.M.model g (atEnd s (S.radial x))) := by
  let q := fun y => atEnd s (S.radial y)
  let D : TubePoint P.dim →L[ℝ] E R.M.dim :=
    mfderiv 𝓘(ℝ,TubePoint P.dim) R.M.model g (q x)
  let U : E P.dim →L[ℝ] TubePoint P.dim := mfderiv P.model 𝓘(ℝ,TubePoint P.dim) q x
  have sq : ContMDiff P.model 𝓘(ℝ,TubePoint P.dim) ∞ q :=
    (show ContDiff ℝ ∞ (atEnd (k:=P.dim) s) by unfold atEnd; fun_prop).contMDiff.comp S.smooth
  have eq : baseMap a.lift =ᶠ[𝓝 x] g ∘ q := he.mono fun _ h => h.1.symm
  have de : derivative a.lift x = D.comp U :=
    eq.mfderiv_eq.trans (mfderiv_comp x (hg.mdifferentiableAt (by simp))
      ((sq x).mdifferentiableAt (by simp)))
  have dn (i) : D (firstColumn n (J (Pi.single i 1))) = a.N i x := he.self_of_nhds.2 i
  have sur : Function.Surjective D := by
    intro v
    obtain ⟨z,hz⟩ := (a.framed.2 x).2 v
    refine ⟨U z.1 + ∑ i, z.2 i • firstColumn n (J (Pi.single i 1)),?_⟩
    simp only [map_add,map_sum,map_smul,dn]
    rw [← ContinuousLinearMap.comp_apply,← de]
    exact hz
  have dim : Module.finrank ℝ (TubePoint P.dim) = Module.finrank ℝ (E R.M.dim) := by
    have ji := J.finrank_eq
    simp [Module.finrank_prod,E,TubePoint] at ji ⊢
    omega
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) dim).mpr sur,sur⟩
end Meridian
end IndexGeometry.TOP08.FramedBinary
