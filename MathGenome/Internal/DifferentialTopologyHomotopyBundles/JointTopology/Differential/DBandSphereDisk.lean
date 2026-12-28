import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim
import Mathlib.Geometry.Manifold.Instances.Sphere
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandSphereDisk
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bands
open HandleData GlueData Cap SmoothManifolds ModelData Set Filter Topology DGlue
open private recoverPlot from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
universe u

namespace SphereDisk

variable {I : Input.{u} 1} (N : Joined I)

theorem meetLeft (h : Full I) (x : I.M.X) :
    N.space.i x ∈ range N.space.j ↔ x ∈ boundary I.M.smooth := by
  rw [← h.1]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨a,ha,_⟩ := (N.space.meet x y).mp hy.symm
    exact ⟨a,ha⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_, ((N.space.meet _ _).mpr ⟨a,rfl,rfl⟩).symm⟩

theorem meetRight (h : Full I) (y : I.N.X) :
    N.space.j y ∈ range N.space.i ↔ y ∈ boundary I.N.smooth := by
  rw [← h.2]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨a,_,ha⟩ := (N.space.meet x y).mp hx
    exact ⟨_,ha⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨g,_,_,hg⟩ := I.diffeo.2
    exact ⟨_, (N.space.meet _ _).mpr ⟨g b,rfl,congrArg I.G.map (hg b)⟩⟩

theorem cover (z : N.space.Y) : z ∈ range N.space.i ∨ z ∈ range N.space.j := by
  obtain ⟨x|y,rfl⟩ := N.space.quotient.surjective z
  · exact Or.inl ⟨x,rfl⟩
  · exact Or.inr ⟨y,rfl⟩

/-- A disk in the joined space with the left image and the correct seam
pulls back to a disk on the original body, including at the boundary. -/
theorem pullDisk (h : Full I) (f : Disk 2 → N.space.Y) (hf : IsEmbedding f)
    (plots : ∀ p, matchesAt (ambient Subtype.val) (charts N.smooth) f p)
    (im : range f = range N.space.i)
    (rim : ∀ p, f p ∈ range N.space.j ↔ ‖p.val‖ = 1) : Disks I.M 1 := by
  have ex (p : Disk 2) : ∃ x, N.space.i x = f p := by
    change f p ∈ range N.space.i
    rw [← im]
    exact ⟨p,rfl⟩
  choose g hg using ex
  have cg : Continuous g := N.space.left.isInducing.continuous_iff.mpr
    (show Continuous (N.space.i ∘ g) by rw [show N.space.i ∘ g = f from funext hg]; exact hf.continuous)
  have bij : Function.Bijective g := by
    constructor
    · intro p q e
      apply hf.injective
      rw [← hg, ← hg, e]
    · intro x
      obtain ⟨p,hp⟩ := (show N.space.i x ∈ range f by rw [im]; exact ⟨x,rfl⟩)
      exact ⟨p,N.space.left.injective ((hg p).trans hp)⟩
  let e : (Fin 1 × Disk 2) ≃ I.M.X :=
    ⟨fun z => g z.2, fun x => (0,(Equiv.ofBijective g bij).symm x),
      fun z => Prod.ext (Subsingleton.elim _ _) ((Equiv.ofBijective g bij).symm_apply_apply _),
      fun x => (Equiv.ofBijective g bij).apply_symm_apply x⟩
  have : CompactSpace (Disk 2) := isCompact_iff_compactSpace.mp
    (by
      have k := isCompact_closedBall (0 : V 2) 1
      simp only [Metric.closedBall,dist_zero_right] at k
      exact k)
  have : T2Space N.space.Y := N.space.hausdorff
  have : T2Space I.M.X := N.space.left.t2Space
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := e) (cg.comp continuous_snd),?_,?_⟩
  · intro i p d s a x hx
    change ambient Subtype.val s a x ↔ charts I.M.smooth s (g ∘ a) x
    refine (plots p d s a x hx).trans ?_
    rw [show f ∘ a = N.space.i ∘ (g ∘ a) from
      funext fun y => (hg (a y)).symm]
    exact ⟨recoverPlot N.space.left N.left,smoothPlots N.left.1⟩
  · intro i p
    change g p ∈ boundary I.M.smooth ↔ _
    rw [← meetLeft N h, hg, rim]

def Regular (f : Disk 2 → HandleData.Sphere 3) : Prop :=
  IsEmbedding f ∧ ∀ p, matchesAt (ambient Subtype.val) (ambient Subtype.val) f p

/-- The geometric problem independent of the manifold presentation. -/
def Complement : Prop :=
  ∀ f : Disk 2 → HandleData.Sphere 3, Regular f →
    ∃ g : Disk 2 → HandleData.Sphere 3, Regular g ∧
      (∀ z, z ∈ range f ∨ z ∈ range g) ∧
      (∀ p, f p ∈ range g ↔ ‖p.val‖ = 1) ∧
      (∀ p, g p ∈ range f ↔ ‖p.val‖ = 1)

theorem ofComplement (solve : Complement) : sphereComplementType.{u} := by
  intro I N h d S
  obtain ⟨a,pa,ba⟩ := d
  obtain ⟨e,pe⟩ := S
  change HandleData.Sphere 3 ≃ₜ N.space.Y at e
  let b : Disk 2 → I.N.X := fun p => a (0,p)
  have bs : Function.Surjective b := by
    intro y
    obtain ⟨⟨i,p⟩,rfl⟩ := a.surjective y
    exact ⟨p,congrArg a (Prod.ext (Subsingleton.elim _ _) rfl)⟩
  let f := e.symm ∘ N.space.j ∘ b
  have ef (p) : e (f p) = N.space.j (b p) := e.apply_symm_apply _
  have rf : Regular f := by
    refine ⟨e.symm.isEmbedding.comp (N.space.right.comp
      (a.isEmbedding.comp (isEmbedding_prodMkRight 0))),?_⟩
    intro p d s k x hx
    refine Iff.trans ?_ (pe _ d s (f ∘ k) x rfl).symm
    change ambient Subtype.val s k x ↔ charts N.smooth s (e ∘ f ∘ k) x
    rw [show e ∘ f ∘ k = N.space.j ∘ (b ∘ k) from funext fun y => ef (k y)]
    exact (pa 0 p d s k x hx).trans
      ⟨smoothPlots N.right.1,recoverPlot N.space.right N.right⟩
  obtain ⟨g,rg,cov,fg,gf⟩ := solve f rf
  apply pullDisk N h (e ∘ g) (e.isEmbedding.comp rg.1)
  · intro p d s k x hx
    exact (rg.2 p d s k x hx).trans (pe _ d s (g ∘ k) x rfl)
  · ext z
    constructor
    · rintro ⟨p,rfl⟩
      rcases cover N (e (g p)) with a' | ⟨y,hy⟩
      · exact a'
      obtain ⟨q,rfl⟩ := bs y
      have eq := e.injective ((ef q).trans hy)
      rw [Function.comp_apply, ← hy, meetRight N h]
      exact (ba 0 q).mpr ((fg q).mp ⟨p,eq.symm⟩)
    · intro hz
      rcases cov (e.symm z) with ⟨p,hp⟩ | ⟨p,hp⟩
      · have eq : N.space.j (b p) = z := by rw [← ef,hp,e.apply_symm_apply]
        have bd := (meetRight N h _).mp (eq.symm ▸ hz : N.space.j (b p) ∈ range N.space.i)
        obtain ⟨q,hq⟩ := (fg p).mpr ((ba 0 p).mp bd)
        exact ⟨q,by simp only [Function.comp_apply,hq,hp,Homeomorph.apply_symm_apply]⟩
      · exact ⟨p,by simp only [Function.comp_apply,hp,Homeomorph.apply_symm_apply]⟩
  · intro p
    rw [← gf]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨q,rfl⟩ := bs y
      exact ⟨q,e.injective ((ef q).trans hy)⟩
    · rintro ⟨q,hq⟩
      exact ⟨b q, (ef q).symm.trans (congrArg e hq)⟩

open scoped RealInnerProductSpace ContDiff
open Module

abbrev S2 := HandleData.Sphere 3

variable (v : S2) (L : V 2 ≃ₗᵢ[ℝ] (ℝ ∙ v.val)ᗮ)

def param (x : V 2) : S2 :=
  ⟨stereoInvFun v.property (L x), mem_sphere_zero_iff_norm.mp
    (stereoInvFun v.property (L x)).property⟩

def read (z : V 3) := L.symm (stereoToFun v.val z)

lemma read_param (x : V 2) : read v L (param v L x).val = x := by
  unfold read param
  rw [stereo_right_inv, L.symm_apply_apply]

lemma param_read (z : S2) (hz : z.val ≠ v.val) :
    param v L (read v L z.val) = z := by
  let w : Metric.sphere (0 : V 3) 1 := ⟨z.val, mem_sphere_zero_iff_norm.mpr z.property⟩
  apply Subtype.ext
  change (stereoInvFun v.property (L (L.symm (stereoToFun v.val z.val)))).val = z.val
  rw [L.apply_symm_apply]
  exact congrArg Subtype.val (stereo_left_inv v.property (x := w) hz)

lemma height (x : V 2) : ⟪v.val,(param v L x).val⟫ =
    (‖x‖ ^ 2 + 4)⁻¹ * (‖x‖ ^ 2 - 4) := by
  have hw : ⟪v.val, (L x).val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (L x).property
  simp [param, stereoInvFun_apply, inner_add_right, inner_smul_right, hw,
    v.property]

lemma param_smooth : ContDiff ℝ ∞ (fun x => (param v L x).val) :=
  contDiff_stereoInvFunAux.comp
    ((ℝ ∙ v.val)ᗮ.subtypeL.contDiff.comp L.toContinuousLinearEquiv.contDiff)

def half (p : Disk 2) := param v L ((2 : ℝ) • p.val)

lemma half_read (p : Disk 2) :
    (2 : ℝ)⁻¹ • read v L (half v L p).val = p.val := by
  rw [half, read_param, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

lemma half_height (p : Disk 2) :
    ⟪v.val,(half v L p).val⟫ ≤ 0 ∧
    (⟪v.val,(half v L p).val⟫ = 0 ↔ ‖p.val‖ = 1) := by
  rw [half, height, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hp : 0 < ((2 * ‖p.val‖)^2 + 4)⁻¹ := by positivity
  rw [mul_eq_zero, or_iff_right hp.ne']
  have hx := p.property
  have hn := norm_nonneg p.val
  constructor
  · exact mul_nonpos_of_nonneg_of_nonpos hp.le (by nlinarith)
  constructor <;> intro h <;> nlinarith

lemma half_range (z : S2) : z ∈ range (half v L) ↔ ⟪v.val,z.val⟫ ≤ 0 := by
  constructor
  · rintro ⟨p,rfl⟩
    exact (half_height v L p).1
  intro hz
  have ne : z.val ≠ v.val := by
    intro he
    rw [he, real_inner_self_eq_norm_mul_norm, v.property] at hz
    norm_num at hz
  let x := read v L z.val
  have hx : param v L x = z := param_read v L z ne
  rw [← hx, height] at hz
  have hp : 0 < (‖x‖ ^ 2 + 4)⁻¹ := by positivity
  have b : ‖x‖ ^ 2 - 4 ≤ 0 := le_of_not_gt fun hb => (mul_pos hp hb).not_ge hz
  refine ⟨⟨(2 : ℝ)⁻¹ • x,?_⟩,?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
    nlinarith
  · change param v L ((2 : ℝ) • (2 : ℝ)⁻¹ • x) = z
    rw [smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0),hx]

lemma half_regular : Regular (half v L) := by
  have sm : ContDiff ℝ ∞ (fun x : V 2 => (param v L ((2 : ℝ) • x)).val) :=
    (param_smooth v L).comp (f := fun x : V 2 => (2 : ℝ) • x) (by fun_prop)
  constructor
  · have : CompactSpace (Disk 2) := isCompact_iff_compactSpace.mp (by
      have k := isCompact_closedBall (0 : V 2) 1
      simp only [Metric.closedBall,dist_zero_right] at k
      exact k)
    have c : Continuous (half v L) :=
      continuous_induced_rng.mpr (sm.continuous.comp continuous_subtype_val)
    refine (c.isClosedEmbedding ?_).isEmbedding
    intro p q eq
    apply Subtype.ext
    exact (half_read v L p).symm.trans ((congrArg
      (fun z : S2 => (2 : ℝ)⁻¹ • read v L z.val) eq).trans (half_read v L q))
  intro p d s k x hx
  change ambient Subtype.val s k x ↔ ambient (fun q => (half v L q).val) s k x
  constructor
  · intro h
    exact DiskAtlas.post h isOpen_univ (mem_univ _) sm.contDiffOn (Eventually.of_forall fun _ => rfl)
  intro h
  let U := {z : V 3 | innerSL ℝ v.val z ≠ (1 : ℝ)}
  have o : IsOpen U := isOpen_ne_fun (innerSL ℝ v.val).continuous continuous_const
  have m : (half v L (k x)).val ∈ U :=
    ne_of_lt (lt_of_le_of_lt (half_height v L _).1 zero_lt_one)
  have t : ContDiffOn ℝ ∞ (fun z => (2 : ℝ)⁻¹ • read v L z) U :=
    ContDiffOn.fun_smul (contDiffOn_const (c := (2:ℝ)⁻¹)) (L.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      contDiffOn_stereoToFun)
  exact DiskAtlas.post h o m t (Eventually.of_forall fun y => half_read v L (k y))

def Straightening : Prop :=
  ∀ f : Disk 2 → S2, Regular f → ∃ (v : S2) (T : S2 ≃ₜ S2),
    (∀ z, matchesAt (ambient Subtype.val) (ambient Subtype.val) T z) ∧
    (∀ z, T z ∈ range f ↔ 0 ≤ ⟪v.val,z.val⟫) ∧
    (∀ p, ⟪v.val,(T.symm (f p)).val⟫ = 0 ↔ ‖p.val‖ = 1)

theorem complement_of_straightening (H : Straightening) : Complement := by
  intro f hf
  obtain ⟨v,T,hT,im,rim⟩ := H f hf
  have hv : v.val ≠ 0 := norm_ne_zero_iff.mp (by rw [v.property]; norm_num)
  have : Fact (finrank ℝ (V 3) = 2 + 1) := ⟨by simp [V]⟩
  let L := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 hv).repr.symm
  let g := T ∘ half v L
  have gm (z : S2) : z ∈ range g ↔ ⟪v.val,(T.symm z).val⟫ ≤ 0 := by
    rw [← half_range v L]
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨p,(T.symm_apply_apply _).symm⟩
    · rintro ⟨p,hp⟩
      exact ⟨p,(congrArg T hp).trans (T.apply_symm_apply _)⟩
  refine ⟨g,⟨T.isEmbedding.comp (half_regular v L).1,?_⟩,?_,?_,?_⟩
  · intro p d s k x hx
    exact ((half_regular v L).2 p d s k x hx).trans (hT _ d s (half v L ∘ k) x rfl)
  · intro z
    rw [gm, ← T.apply_symm_apply z, im, T.symm_apply_apply]
    exact le_total _ _
  · intro p
    have h := (im (T.symm (f p))).mp (by rw [T.apply_symm_apply]; exact ⟨p,rfl⟩)
    rw [gm, ← rim]
    exact ⟨fun l => le_antisymm l h, fun e => e.le⟩
  · intro p
    change T (half v L p) ∈ range f ↔ _
    rw [im, ← (half_height v L p).2]
    exact ⟨fun h => le_antisymm (half_height v L p).1 h,fun e => e.ge⟩

theorem ofStraightening (H : Straightening) : sphereComplementType.{u} :=
  ofComplement (complement_of_straightening H)


open Surgery.Radial

/-- The plots include all subsets of Euclidean space, so the disk and
its image both admit global smooth extensions in ambient coordinates. -/
theorem extensions {f : Disk 2 → S2} (hf : Regular f) :
    ∃ (F : V 2 → V 3) (G : V 3 → V 2), ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧
      (∀ p : Disk 2, F p.val = (f p).val) ∧ (∀ p : Disk 2, G (f p).val = p.val) := by
  have : CompactSpace (Disk 2) := isCompact_iff_compactSpace.mp (by
    have k := isCompact_closedBall (0 : V 2) 1
    simp only [Metric.closedBall,dist_zero_right] at k
    exact k)
  let j : Disk 2 → V 3 := fun p => (f p).val
  obtain ⟨F,hF,eF⟩ := extendPlot (Subtype.val : Disk 2 → V 2)
    continuous_subtype_val Subtype.val_injective j
    (fun n s k x => (hf.2 _ n s k x rfl).mp)
  obtain ⟨G,hG,eG⟩ := extendPlot j (continuous_subtype_val.comp hf.1.continuous)
    (Subtype.val_injective.comp hf.1.injective) Subtype.val
    (fun n s k x => (hf.2 _ n s k x rfl).mpr)
  exact ⟨F,G,hF,hG,eF,eG⟩

theorem derivative_left_inverse {F : V 2 → V 3} {G : V 3 → V 2}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (eq : ∀ p : Disk 2, G (F p.val) = p.val) (p : Disk 2) :
    Function.LeftInverse (fderiv ℝ G (F p.val)) (fderiv ℝ F p.val) := by
  let C := Metric.closedBall (0 : V 2) 1
  have hc : UniqueDiffOn ℝ C :=
    uniqueDiffOn_convex (convex_closedBall _ _) ⟨0,mem_interior_iff_mem_nhds.mpr
      (Metric.closedBall_mem_nhds _ one_pos)⟩
  have hp : p.val ∈ C := by simpa [C,Metric.mem_closedBall] using p.property
  have h := ((hG.differentiable (by simp) _).hasFDerivAt.comp p.val
    (hF.differentiable (by simp) _).hasFDerivAt).hasFDerivWithinAt (s := C)
  have e : EqOn (G ∘ F) id C := fun x hx => eq ⟨x,by simpa [C,Metric.mem_closedBall] using hx⟩
  have a := (hc _ hp).eq h ((hasFDerivAt_id _).hasFDerivWithinAt.congr e (e hp))
  exact fun x => DFunLike.congr_fun a x


abbrev ball2 := Metric.closedBall (0 : V 2) 1

/-- Correct the inverse of a smooth extension on a neighborhood of the
whole disk, using uniqueness of derivatives up to its boundary. -/
lemma inverse_near_disk {T : V 2 → V 2} {U : Set (V 2)}
    (ho : IsOpen U) (hs : ball2 ⊆ U) (ht : ContDiffOn ℝ ∞ T U)
    (he : EqOn T id ball2) :
    ∃ (A : Set (V 2)) (J : V 2 → V 2), IsOpen A ∧ ball2 ⊆ A ∧
      ContDiffOn ℝ ∞ J A ∧ MapsTo J A U ∧ RightInvOn J T A ∧ EqOn J id ball2 := by
  have hc : UniqueDiffOn ℝ ball2 :=
    uniqueDiffOn_convex (convex_closedBall _ _) ⟨0,mem_interior_iff_mem_nhds.mpr
      (Metric.closedBall_mem_nhds _ one_pos)⟩
  have loc (x) (hx : x ∈ ball2) : ∃ j : OpenPartialHomeomorph (V 2) (V 2),
      x ∈ j.source ∧ (j : V 2 → V 2) = T ∧ ContDiffOn ℝ ∞ j.symm j.target := by
    apply smoothInverse ho ht (hs hx)
    have hd := ((ht.contDiffAt (ho.mem_nhds (hs hx))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt (s := ball2)
    rw [(hc x hx).eq hd ((hasFDerivAt_id x).hasFDerivWithinAt.congr he (he hx))]
    exact Function.injective_id
  have inj : InjOn T ball2 := by
    intro x hx y hy e
    rwa [he hx,he hy] at e
  obtain ⟨B,hB,hb,hi⟩ := inj.exists_isOpen_superset (isCompact_closedBall _ _)
    (fun x hx => ht.continuousOn.continuousAt (ho.mem_nhds (hs hx))) (by
      intro x hx
      obtain ⟨j,hj,ej,_⟩ := loc x hx
      exact ⟨j.source,j.open_source.mem_nhds hj,ej ▸ j.injOn⟩)
  let J := Function.invFunOn T B
  let A := {x | ContDiffAt ℝ ∞ J x ∧ J x ∈ U ∧ T (J x) = x}
  have fix : EqOn J id ball2 := by
    intro x hx
    have h := hi.leftInvOn_invFunOn (hb hx)
    rw [he hx] at h
    exact h
  refine ⟨interior A,J,isOpen_interior,?_,fun x hx => (interior_subset hx).1.contDiffWithinAt,
    fun x hx => (interior_subset hx).2.1,fun x hx => (interior_subset hx).2.2,fix⟩
  intro x hx
  obtain ⟨j,hj,ej,dj⟩ := loc x hx
  have htx : j x = x := by rw [ej]; exact he hx
  have hm : x ∈ j.target := htx ▸ j.map_source hj
  have hl : j.symm x = x := by simpa only [htx] using j.left_inv hj
  have ev : ∀ᶠ y in 𝓝 x, y ∈ j.target ∧ j.symm y ∈ B ∩ U :=
    (j.open_target.eventually_mem hm).and
      ((j.continuousAt_symm hm).eventually ((hB.inter ho).eventually_mem
        (by rw [hl]; exact ⟨hb hx,hs hx⟩)))
  have eq : J =ᶠ[𝓝 x] j.symm := by
    filter_upwards [ev] with y hy
    have e : T (j.symm y) = y := by rw [← ej]; exact j.right_inv hy.1
    exact (congrArg J e.symm).trans (hi.leftInvOn_invFunOn hy.2.1)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [ev,eq.eventuallyEq_nhds] with y hy ey
  refine ⟨(dj.contDiffAt (j.open_target.mem_nhds hy.1)).congr_of_eventuallyEq ey,?_,?_⟩
  · rw [ey.eq_of_nhds]; exact hy.2.2
  · rw [ey.eq_of_nhds,← ej]; exact j.right_inv hy.1

/-- A marked disk extends past its entire rim as a sphere-valued
parametrization with a single smooth ambient left inverse. -/
theorem wide {f : Disk 2 → S2} (hf : Regular f) :
    ∃ (A : Set (V 2)) (H : V 2 → V 3) (G : V 3 → V 2),
      IsOpen A ∧ ball2 ⊆ A ∧ ContDiffOn ℝ ∞ H A ∧ ContDiff ℝ ∞ G ∧
      (∀ x ∈ A, ‖H x‖ = 1 ∧ G (H x) = x) ∧ (∀ p : Disk 2, H p.val = (f p).val) := by
  obtain ⟨F,G,hF,hG,eF,eG⟩ := extensions hf
  let U := {x | F x ≠ 0}
  have ho : IsOpen U := isOpen_ne_fun hF.continuous continuous_const
  have hs : ball2 ⊆ U := by
    intro x hx
    let p : Disk 2 := ⟨x,by simpa [ball2,Metric.mem_closedBall] using hx⟩
    change F p.val ≠ 0
    exact norm_ne_zero_iff.mp (by rw [eF,(f p).property]; norm_num)
  let K := normalizeV ∘ F
  have hk : ContDiffOn ℝ ∞ K U :=
    ((hF.contDiffOn.norm ℝ (fun _ h => h)).inv (fun _ h => norm_ne_zero_iff.mpr h)).smul
      hF.contDiffOn
  have ek (p : Disk 2) : K p.val = (f p).val := by
    rw [show K p.val = normalizeV (F p.val) from rfl,eF,normalizeV_unit (f p).property]
  have eq : EqOn (G ∘ K) id ball2 := by
    intro x hx
    let p : Disk 2 := ⟨x,by simpa [ball2,Metric.mem_closedBall] using hx⟩
    change G (K p.val) = p.val
    rw [ek,eG]
  obtain ⟨A,J,ha,sub,hj,mj,rj,fj⟩ :=
    inverse_near_disk ho hs (hG.comp_contDiffOn hk) eq
  refine ⟨A,K ∘ J,G,ha,sub,hk.comp hj mj,hG,fun x hx => ?_,fun p => ?_⟩
  · exact ⟨normalizeV_norm (mj hx), rj hx⟩
  · have hp : p.val ∈ ball2 := by simpa [ball2,Metric.mem_closedBall] using p.property
    rw [Function.comp_apply,fj hp,id,ek]


/-- Adjoining the radial parameter turns the left inverse into a
local two-sided inverse, by the equal-dimensional inverse theorem. -/
theorem radial_open {A : Set (V 2)} {H : V 2 → V 3} {G : V 3 → V 2}
    (ho : IsOpen A) (hH : ContDiffOn ℝ ∞ H A) (hG : ContDiff ℝ ∞ G)
    (eq : ∀ x ∈ A, ‖H x‖ = 1 ∧ G (H x) = x) {p : V 2} (hp : p ∈ A) :
    ∀ᶠ z in 𝓝 (H p), G (normalizeV z) ∈ A ∧ H (G (normalizeV z)) = normalizeV z := by
  let F := fun q : ℝ × V 2 => q.1 • H q.2
  let R := fun z : V 3 => (‖z‖, G (normalizeV z))
  let a : ℝ × V 2 := (1,p)
  have fa : F a = H p := one_smul _ _
  have hf : ContDiffAt ℝ ∞ F a :=
    contDiffAt_fst.smul ((hH.contDiffAt (ho.mem_nhds hp)).comp a contDiffAt_snd)
  have hne : F a ≠ 0 := norm_ne_zero_iff.mp (by rw [fa,(eq p hp).1]; norm_num)
  have hn : DifferentiableAt ℝ (fun z : V 3 => ‖z‖) (F a) :=
    differentiableAt_id.norm ℝ hne
  have hr : DifferentiableAt ℝ R (F a) :=
    hn.prodMk ((hG.differentiable (by simp) _).comp _ ((hn.inv
      (norm_ne_zero_iff.mpr hne)).smul differentiableAt_id))
  have ev : ∀ᶠ q in 𝓝 a, 0 < q.1 ∧ q.2 ∈ A :=
    (continuousAt_fst.eventually (lt_mem_nhds (show 0 < a.1 from one_pos))).and
      (continuousAt_snd.eventually (ho.eventually_mem hp))
  have n (q : ℝ × V 2) (hq : 0 < q.1 ∧ q.2 ∈ A) : ‖F q‖ = q.1 := by
    rw [show F q = q.1 • H q.2 from rfl,norm_smul,(eq _ hq.2).1,Real.norm_eq_abs,
      abs_of_pos hq.1,mul_one]
  have r (q : ℝ × V 2) (hq : 0 < q.1 ∧ q.2 ∈ A) : normalizeV (F q) = H q.2 := by
    rw [normalizeV,n q hq]
    exact inv_smul_smul₀ hq.1.ne' _
  have left : R ∘ F =ᶠ[𝓝 a] id := by
    filter_upwards [ev] with q hq
    exact Prod.ext (n q hq) ((congrArg G (r q hq)).trans (eq _ hq.2).2)
  have hd := hf.hasStrictFDerivAt (by simp)
  have e := (hr.hasFDerivAt.comp a hd.hasFDerivAt).unique
    ((hasFDerivAt_id a).congr_of_eventuallyEq left)
  have inj : Function.Injective (fderiv ℝ F a) :=
    Function.LeftInverse.injective (g := fderiv ℝ R (F a)) fun x => DFunLike.congr_fun e x
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ F a).toLinearMap) (by simp [V,finrank_prod])).mp inj
  rw [← fa, ← hd.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr sur)]
  apply eventually_map.mpr
  filter_upwards [ev] with q hq
  rw [r q hq,(eq _ hq.2).2]
  exact ⟨hq.2,rfl⟩

structure DiskChart where
  A : Set (V 2)
  H : V 2 → V 3
  G : V 3 → V 2
  opened : IsOpen A
  sub : ball2 ⊆ A
  forward : ContDiffOn ℝ ∞ H A
  backward : ContDiff ℝ ∞ G
  eq : ∀ x ∈ A, ‖H x‖ = 1 ∧ G (H x) = x

theorem chart_exists {f : Disk 2 → S2} (hf : Regular f) :
    ∃ c : DiskChart, ∀ p : Disk 2, c.H p.val = (f p).val := by
  obtain ⟨A,H,G,o,s,h,g,e,t⟩ := wide hf
  exact ⟨⟨A,H,G,o,s,h,g,e⟩,t⟩

namespace DiskChart
variable (c : DiskChart)

def point (x : c.A) : S2 := ⟨c.H x.val,(c.eq _ x.property).1⟩

lemma recover (x : c.A) : c.G (c.point x).val = x.val := (c.eq _ x.property).2

lemma around (x : c.A) :
    ∀ᶠ z : S2 in 𝓝 (c.point x), c.G z.val ∈ c.A ∧ c.H (c.G z.val) = z.val := by
  have h := radial_open c.opened c.forward c.backward c.eq x.property
  have e : ContinuousAt (Subtype.val : S2 → V 3) (c.point x) :=
    continuous_subtype_val.continuousAt
  filter_upwards [e.eventually h] with z hz
  rwa [normalizeV_unit z.property] at hz

lemma chart : openProduct (ambient Subtype.val) (ambient Subtype.val) c.point := by
  have hc : Continuous c.point :=
    continuous_induced_rng.mpr (continuousOn_iff_continuous_domRestrict.mp c.forward.continuousOn)
  have hi : Function.Injective c.point := by
    intro x y h
    exact Subtype.ext ((c.recover x).symm.trans ((congrArg
      (fun z : S2 => c.G z.val) h).trans (c.recover y)))
  have cg := c.backward.continuous.comp (continuous_subtype_val (p := fun z : V 3 => ‖z‖ = 1))
  constructor
  · apply IsOpenEmbedding.of_continuous_injective_isOpenMap hc hi
    intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x,hx,rfl⟩
    have o := c.opened.isOpenMap_subtype_val U hU
    have m : c.G (c.point x).val ∈ Subtype.val '' U := ⟨x,hx,(c.recover x).symm⟩
    filter_upwards [c.around x,cg.continuousAt.eventually (o.eventually_mem m)] with z hz hu
    obtain ⟨y,hy,ey⟩ := hu
    exact ⟨y,hy,Subtype.ext ((congrArg c.H ey).trans hz.2)⟩
  intro p d s k x _
  change ambient Subtype.val s k x ↔ ambient (fun y => (c.point y).val) s k x
  constructor
  · intro h
    exact DiskAtlas.post h c.opened (k x).property c.forward (Eventually.of_forall fun _ => rfl)
  · intro h
    exact DiskAtlas.post h isOpen_univ (mem_univ _) c.backward.contDiffOn
      (Eventually.of_forall fun y => c.recover (k y))

end DiskChart

open scoped NNReal

/-- A compactly supported smooth displacement, scaled small enough,
produces a global diffeomorphism. -/
lemma small_displacement {D : V 2 → V 2} (hs : HasCompactSupport D)
    (hd : ContDiff ℝ ∞ D) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ e : V 2 ≃ₜ V 2, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      ∀ x, e x = x + t • D x := by
  obtain ⟨C,hC⟩ := (hd.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hs.fderiv (𝕜 := ℝ))
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let K : ℝ≥0 := ⟨C,h0⟩
  have hl : LipschitzWith K D :=
    lipschitzWith_of_nnnorm_fderiv_le (hd.differentiable (by simp)) (fun x => hC x)
  have ev : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖ * C < 1 :=
    (continuous_norm.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simp : ‖(0:ℝ)‖ * C < 1))
  filter_upwards [ev] with t ht
  let f := fun x => x + t • D x
  let I := ContinuousLinearEquiv.refl ℝ (V 2)
  have ha : ApproximatesLinearOn f (I : V 2 →L[ℝ] V 2) univ (‖t‖₊ * K) := by
    intro x _ y _
    change ‖x + t • D x - (y + t • D y) - (x-y)‖ ≤ ‖t‖ * C * ‖x-y‖
    rw [show x + t • D x - (y + t • D y) - (x-y) = t • (D x - D y) by
      rw [smul_sub]; abel, norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl.norm_sub_le x y) (norm_nonneg _)
  have hk : ‖t‖₊ * K < 1 := by exact_mod_cast ht
  let e := ha.toHomeomorph f (Or.inr (by simpa [I] using hk))
  have sm : ContDiff ℝ ∞ f := contDiff_id.add (ContDiff.fun_smul (contDiff_const (c := t)) hd)
  refine ⟨e,sm,contDiff_iff_contDiffAt.mpr ?_,fun _ => rfl⟩
  intro z
  obtain ⟨x,rfl⟩ := e.surjective z
  have hinj : Function.Injective (fderiv ℝ f x) := by
    have df := (hasFDerivAt_id (𝕜 := ℝ) x).add
      ((hd.differentiable (by simp) x).hasFDerivAt.const_smul t)
    rw [show fderiv ℝ f x = _ from df.fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    intro y h
    change y + t • fderiv ℝ D x y = 0 at h
    by_contra hy
    have l : ‖y‖ = ‖t‖ * ‖fderiv ℝ D x y‖ := by
      calc
        _ = ‖-(t • fderiv ℝ D x y)‖ := congrArg norm (eq_neg_of_add_eq_zero_left h)
        _ = _ := by rw [norm_neg,norm_smul]
    have b := (fderiv ℝ D x).le_of_opNorm_le (hC x) y
    have a := mul_le_mul_of_nonneg_left b (norm_nonneg t)
    nlinarith [mul_lt_mul_of_pos_right ht (norm_pos_iff.mpr hy)]
  obtain ⟨j,hj,ej,dj⟩ := smoothInverse isOpen_univ sm.contDiffOn (mem_univ x) hinj
  have m : e x ∈ j.target := by rw [show e x = j x by rw [ej]; rfl]; exact j.map_source hj
  apply (dj.contDiffAt (j.open_target.mem_nhds m)).congr_of_eventuallyEq
  filter_upwards [j.open_target.eventually_mem m] with y hy
  apply e.injective
  rw [e.apply_symm_apply]
  change y = f (j.symm y)
  rw [← ej,j.right_inv hy]

def Supported (A : Set (V 2)) (e : V 2 ≃ₜ V 2) : Prop :=
  ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧ ∃ K : Set (V 2), IsCompact K ∧ K ⊆ A ∧
    ∀ x ∉ K, e x = x

namespace Supported
variable {A : Set (V 2)} {e g : V 2 ≃ₜ V 2}

lemma refl (A : Set (V 2)) : Supported A (Homeomorph.refl _) :=
  ⟨contDiff_id,contDiff_id,∅,isCompact_empty,empty_subset _,fun _ _ => rfl⟩

lemma symm (h : Supported A e) : Supported A e.symm := by
  obtain ⟨a,b,K,c,s,f⟩ := h
  exact ⟨b,a,K,c,s,fun x hx => e.injective ((e.apply_symm_apply x).trans (f x hx).symm)⟩

lemma trans (h : Supported A e) (k : Supported A g) : Supported A (e.trans g) := by
  obtain ⟨a,b,K,c,s,f⟩ := h
  obtain ⟨d,l,M,m,t,r⟩ := k
  refine ⟨d.comp a,b.comp l,K ∪ M,c.union m,union_subset s t,?_⟩
  intro x hx
  rw [Homeomorph.trans_apply,f x (fun z => hx (.inl z)),r x (fun z => hx (.inr z))]

lemma maps (h : Supported A e) : MapsTo e A A := by
  obtain ⟨_,_,K,_,s,f⟩ := h
  intro x hx
  by_contra hn
  exact hn ((e.injective (f (e x) (fun hz => hn (s hz)))).symm ▸ hx)

end Supported

open Metric

lemma shrink {A : Set (V 2)} (ho : IsOpen A) (sub : ball2 ⊆ A)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r : ℝ) (e : V 2 ≃ₜ V 2), 0 < r ∧ r < δ ∧ Supported A e ∧
      ∀ x ∈ ball2, e x = r • x := by
  obtain ⟨d,hd,hda⟩ := (isCompact_closedBall (0 : V 2) 1).exists_cthickening_subset_open ho sub
  rw [cthickening_closedBall hd.le zero_le_one] at hda
  let b : ContDiffBump (0 : V 2) := ⟨1,d+1,one_pos,by linarith⟩
  let D := fun x => b x • x
  have hs : HasCompactSupport D := b.hasCompactSupport.smul_right
  have sm : ContDiff ℝ ∞ D := b.contDiff.smul contDiff_id
  obtain ⟨t,⟨ht,ht'⟩,e,he,hi,ef⟩ :=
    ((show ∀ᶠ t : ℝ in 𝓝[<] 0, -1 < t ∧ t < 0 from
      ((lt_mem_nhds (by norm_num : (-1:ℝ) < 0)).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin).and ((small_displacement hs sm).filter_mono nhdsWithin_le_nhds)).exists
  have se : Supported A e := by
    refine ⟨he,hi,closedBall 0 (d+1),isCompact_closedBall _ _,hda,?_⟩
    intro x hx
    have z := b.zero_of_le_dist (x := x) (le_of_not_ge hx)
    simp [ef,D,z]
  let a := 1 + t
  have ha : 0 < a := by unfold a; linarith
  have lt : a < 1 := by unfold a; linarith
  have ea (x) (hx : x ∈ ball2) : e x = a • x := by
    rw [ef,show D x = x by simp [D,b.one_of_mem_closedBall hx]]
    rw [show a = 1+t from rfl,add_smul,one_smul]
  have iter (n : ℕ) : ∃ g, Supported A g ∧ ∀ x ∈ ball2, g x = a^n • x := by
    induction n with
    | zero => exact ⟨_,Supported.refl A,fun x _ => by simp⟩
    | succ n ih =>
      obtain ⟨g,hg,eg⟩ := ih
      refine ⟨g.trans e,hg.trans se,fun x hx => ?_⟩
      have m : a^n • x ∈ ball2 := by
        rw [ball2,mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos ha _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ha.le lt.le)).trans
          (by simpa [ball2,mem_closedBall] using hx)
      rw [Homeomorph.trans_apply,eg x hx,ea _ m,smul_smul,pow_succ']
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hδ lt
  obtain ⟨g,hg,eg⟩ := iter n
  exact ⟨_,g,pow_pos ha n,hn,hg,eg⟩

def SphereSmooth (f : S2 → S2) : Prop :=
  ∀ {d} {s : Set (ModelData.Euclidean d)} {k : s → S2} {x : s},
    ambient Subtype.val s k x → ambient Subtype.val s (f ∘ k) x

namespace DiskChart
variable (c : DiskChart) {e : V 2 ≃ₜ V 2}

open Classical in
def lift (he : Supported c.A e) (z : S2) : S2 :=
  if h : c.G z.val ∈ c.A ∧ c.H (c.G z.val) = z.val then
    c.point ⟨_,he.maps h.1⟩ else z

lemma lift_point (he : Supported c.A e) (x : c.A) :
    c.lift he (c.point x) = c.point ⟨_,he.maps x.property⟩ := by
  have m := c.recover x
  have h : c.G (c.point x).val ∈ c.A ∧ c.H (c.G (c.point x).val) = (c.point x).val := by
    rw [m]; exact ⟨x.property,rfl⟩
  rw [lift,dite_eq_left h]
  exact congrArg c.point (Subtype.ext (congrArg e m))

lemma lift_inv (he : Supported c.A e) (z : S2) : c.lift he.symm (c.lift he z) = z := by
  by_cases h : c.G z.val ∈ c.A ∧ c.H (c.G z.val) = z.val
  · have hz : c.lift he z = c.point ⟨_,he.maps h.1⟩ := by rw [lift,dite_eq_left h]
    rw [hz,c.lift_point]
    exact Subtype.ext ((congrArg c.H (e.symm_apply_apply _)).trans h.2)
  · have hz : c.lift he z = z := by rw [lift,dite_eq_right h]
    rw [hz,lift,dite_eq_right h]

lemma lift_local (he : Supported c.A e) (z : S2) :
    ∃ (U : Set (V 3)) (F : V 3 → V 3), IsOpen U ∧ z.val ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
      ∀ᶠ y in 𝓝 z, F y.val = (c.lift he y).val := by
  by_cases h : c.G z.val ∈ c.A ∧ c.H (c.G z.val) = z.val
  · let g := e ∘ c.G
    have hg : ContDiff ℝ ∞ g := he.1.comp c.backward
    refine ⟨g ⁻¹' c.A,c.H ∘ g,c.opened.preimage hg.continuous,he.maps h.1,
      c.forward.comp hg.contDiffOn (fun _ m => m),?_⟩
    have hz : c.point ⟨_,h.1⟩ = z := Subtype.ext h.2
    have ev := c.around ⟨_,h.1⟩
    rw [hz] at ev
    filter_upwards [ev] with y hy
    rw [lift,dite_eq_left hy]
    rfl
  obtain ⟨K,hk,sub,fixed⟩ := he.2.2
  have hc := (hk.image_of_continuousOn (c.forward.continuousOn.mono sub)).isClosed
  have m : z.val ∉ c.H '' K := by
    rintro ⟨x,hx,hx'⟩
    apply h
    rw [← hx',(c.eq x (sub hx)).2]
    exact ⟨sub hx,rfl⟩
  refine ⟨univ,id,isOpen_univ,mem_univ _,contDiffOn_id,?_⟩
  have ct : ContinuousAt (Subtype.val : S2 → V 3) z := continuous_subtype_val.continuousAt
  filter_upwards [ct.eventually (hc.isOpen_compl.eventually_mem m)] with y hy
  rw [lift]
  split
  · rename_i a
    change y.val = c.H (e (c.G y.val))
    rw [fixed _ (fun b => hy ⟨_,b,a.2⟩),a.2]
  · rfl

lemma lift_cont (he : Supported c.A e) : Continuous (c.lift he) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨U,F,o,m,d,ev⟩ := c.lift_local he z
  apply IsEmbedding.subtypeVal.continuousAt_iff.mpr
  exact ((d.continuousOn.continuousAt (o.mem_nhds m)).comp
    continuous_subtype_val.continuousAt).congr ev

lemma lift_smooth (he : Supported c.A e) : SphereSmooth (c.lift he) := by
  intro n s k x hk
  obtain ⟨U,F,o,m,d,ev⟩ := c.lift_local he (k x)
  have ck : ContinuousAt k x := by
    obtain ⟨W,ow,mw,g,dg,eg⟩ := hk
    apply IsEmbedding.subtypeVal.continuousAt_iff.mpr
    exact ((dg.continuousOn.continuousAt (ow.mem_nhds mw)).comp
      continuous_subtype_val.continuousAt).congr eg
  exact DiskAtlas.post (j := fun y => (c.lift he y).val) hk o m d (ck.eventually ev)

def transport (he : Supported c.A e) : S2 ≃ₜ S2 :=
  ⟨⟨c.lift he,c.lift he.symm,c.lift_inv he,c.lift_inv he.symm⟩,
    c.lift_cont he,c.lift_cont he.symm⟩

end DiskChart

lemma displacement_germ {A U : Set (V 2)} (ho : IsOpen A) (hz : (0 : V 2) ∈ A)
    {F : V 2 → V 2} (hu : IsOpen U) (hm : (0 : V 2) ∈ U) (hs : ContDiffOn ℝ ∞ F U) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ e, Supported A e ∧
      ∀ᶠ x in 𝓝 (0 : V 2), e x = x + t • F x := by
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((ho.inter hu).mem_nhds ⟨hz,hm⟩)
  let b : ContDiffBump (0 : V 2) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let D := fun x => b x • F x
  have sm : ContDiff ℝ ∞ D := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases h : x ∈ closedBall (0 : V 2) r
    · exact b.contDiffAt.smul (hs.contDiffAt (hu.mem_nhds (sub h).2))
    apply (contDiffAt_const (c := (0 : V 2))).congr_of_eventuallyEq
    filter_upwards [isClosed_closedBall.isOpen_compl.eventually_mem h] with y hy
    simp [D,b.zero_of_le_dist (x := y) (le_of_not_ge hy)]
  filter_upwards [small_displacement b.hasCompactSupport.smul_right sm] with t ht
  obtain ⟨e,d,i,h⟩ := ht
  refine ⟨e,⟨d,i,closedBall 0 r,isCompact_closedBall _ _,sub.trans inter_subset_left,?_⟩,?_⟩
  · intro x hx
    simp [h,b.zero_of_le_dist (x := x) (le_of_not_ge hx)]
  · filter_upwards [b.eventuallyEq_one] with x hx
    change b x = 1 at hx
    simp [h,hx]

/-- Extend a germ by a chain of small displacements along a linear
interpolation with nonsingular differential at the common fixed point. -/
lemma interpolate {A U : Set (V 2)} (ho : IsOpen A) (hz : (0 : V 2) ∈ A)
    {F : V 2 → V 2} (hu : IsOpen U) (hm : (0 : V 2) ∈ U) (hs : ContDiffOn ℝ ∞ F U)
    (hf : F 0 = 0) (hi : ∀ t : unitInterval, Function.Injective
      (fun x => (1-t.val) • x + t.val • fderiv ℝ F 0 x)) :
    ∃ e, Supported A e ∧ e =ᶠ[𝓝 0] F := by
  let H := fun t : unitInterval => fun x => (1-t.val) • x + t.val • F x
  have fix (t) : H t 0 = 0 := by simp [H,hf]
  let S : Set unitInterval := {t | ∃ e, Supported A e ∧ e =ᶠ[𝓝 0] H t}
  have step (t : unitInterval) : ∀ᶠ s in 𝓝 t, ∃ g, Supported A g ∧
      (g ∘ H t) =ᶠ[𝓝 0] H s := by
    have sm : ContDiffOn ℝ ∞ (H t) U := by unfold H; fun_prop
    have inj : Function.Injective (fderiv ℝ (H t) 0) := by
      have df := ((hasFDerivAt_id (𝕜 := ℝ) (0 : V 2)).const_smul (1-t.val)).add
        (((hs.contDiffAt (hu.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt.const_smul t.val)
      rw [show fderiv ℝ (H t) 0 = _ from df.fderiv]
      exact hi t
    obtain ⟨j,hj,ej,dj⟩ := smoothInverse hu sm hm inj
    have j0 : j 0 = 0 := by rw [ej,fix]
    have jt : (0 : V 2) ∈ j.target := j0 ▸ j.map_source hj
    have js : j.symm 0 = 0 := by simpa only [j0] using j.left_inv hj
    let W := j.target ∩ j.symm ⁻¹' U
    have ov : IsOpen W := dj.continuousOn.isOpen_inter_preimage j.open_target hu
    have mv : (0 : V 2) ∈ W := ⟨jt,show j.symm 0 ∈ U by rw [js]; exact hm⟩
    have d : ContDiffOn ℝ ∞ (fun y => F (j.symm y) - j.symm y) W :=
      (hs.comp (dj.mono inter_subset_left) (fun _ h => h.2)).sub (dj.mono inter_subset_left)
    have ct : Tendsto (fun s : unitInterval => s.val-t.val) (𝓝 t) (𝓝 0) := by
      simpa using! (continuous_subtype_val.sub (continuous_const (y := t.val))).tendsto t
    filter_upwards [ct.eventually (displacement_germ ho hz ov mv d)] with s he
    obtain ⟨g,hg,eg⟩ := he
    refine ⟨g,hg,?_⟩
    have cj : Tendsto j (𝓝 0) (𝓝 0) := by simpa only [ContinuousAt,j0] using j.continuousAt hj
    filter_upwards [cj.eventually eg,j.open_source.eventually_mem hj] with x hx mx
    rw [Function.comp_apply,← ej,hx,j.left_inv mx,ej]
    unfold H
    module
  have iff (t : unitInterval) : ∀ᶠ s in 𝓝 t, t ∈ S ↔ s ∈ S := by
    filter_upwards [step t] with s h
    obtain ⟨g,hg,eg⟩ := h
    constructor
    · rintro ⟨e,he,ee⟩
      exact ⟨_,he.trans hg,(ee.fun_comp g).trans eg⟩
    · rintro ⟨e,he,ee⟩
      refine ⟨_,he.trans hg.symm,?_⟩
      filter_upwards [ee,eg] with x hx hy
      exact (congrArg g.symm (hx.trans hy.symm)).trans (g.symm_apply_apply _)
  have cl : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun t ht => (iff t).mono fun s h hs => ht (h.mpr hs)
    · exact isOpen_iff_mem_nhds.mpr fun t ht => (iff t).mono fun s h => h.mp ht
  have m0 : (0 : unitInterval) ∈ S := ⟨_,Supported.refl A,Eventually.of_forall (by simp [H])⟩
  have m1 : (1 : unitInterval) ∈ S := cl.eq_univ ⟨_,m0⟩ ▸ mem_univ _
  obtain ⟨e,h,e1⟩ := m1
  exact ⟨e,h,by simpa [H] using e1⟩

open InnerProductSpace

lemma align (D : V 2 →L[ℝ] V 2) (hin : Function.Injective D) :
    ∃ O : V 2 ≃ₗᵢ[ℝ] V 2, ∀ t : unitInterval, Function.Injective
      (fun x => (1-t.val) • x + t.val • O (D x)) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let w := fun i => D (b i)
  have li : LinearIndependent ℝ w := b.orthonormal.linearIndependent.map'
    D.toLinearMap (LinearMap.ker_eq_bot.mpr hin)
  have dim : finrank ℝ (V 2) = Fintype.card (Fin 2) := by simp [V]
  let O := (gramSchmidtOrthonormalBasis dim w).repr
  have tri : O (w 0) 1 = 0 :=
    gramSchmidtOrthonormalBasis_inv_triangular' dim w (by decide : (0 : Fin 2) < 1)
  have pos (i : Fin 2) : 0 < O (w i) i := by
    have nz := gramSchmidt_ne_zero i li
    have eq : ⟪gramSchmidt ℝ w i,w i⟫ = ‖gramSchmidt ℝ w i‖ ^ 2 := by
      conv_lhs => rhs; rw [gramSchmidt_def'' ℝ w i]
      rw [inner_add_right,inner_sum,Finset.sum_eq_zero,add_zero,real_inner_self_eq_norm_sq]
      intro j hj
      rw [inner_smul_right,gramSchmidt_orthogonal ℝ w (Finset.mem_Iio.mp hj).ne',mul_zero]
    unfold O
    rw [OrthonormalBasis.repr_apply_apply, gramSchmidtOrthonormalBasis_apply dim
      ((gramSchmidtNormed_linearIndependent li).ne_zero i)]
    simp only [gramSchmidtNormed,inner_smul_left,conj_trivial,eq]
    positivity
  have coord (x : V 2) (i : Fin 2) :
      O (D x) i = x 0 * O (w 0) i + x 1 * O (w 1) i := by
    have ex : x 0 • b 0 + x 1 • b 1 = x := by simpa only [b,Fin.sum_univ_two,EuclideanSpace.basisFun_repr] using b.sum_repr x
    conv_lhs => rw [← ex]
    simp only [map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,w]
  refine ⟨O,fun t x y e => ?_⟩
  have p (i : Fin 2) : 0 < 1 - t.val + t.val * O (w i) i := by
    rcases t.property.1.eq_or_lt with a|a
    · rw [← a]; norm_num
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (mul_pos a (pos i))
  have E (i : Fin 2) := congrArg (fun z : V 2 => z i) e
  simp only [PiLp.add_apply, PiLp.smul_apply,smul_eq_mul,coord] at E
  have one : x 1 = y 1 := by
    apply mul_left_cancel₀ (p 1).ne'
    have a := E 1
    rw [tri] at a
    linarith
  have zero : x 0 = y 0 := by
    apply mul_left_cancel₀ (p 0).ne'
    have a := E 0
    rw [one] at a
    linarith
  ext i
  fin_cases i
  · exact zero
  · exact one

lemma extend_rotated {A U : Set (V 2)} (ho : IsOpen A) (hz : (0 : V 2) ∈ A)
    {F : V 2 → V 2} (hu : IsOpen U) (hm : (0 : V 2) ∈ U) (hs : ContDiffOn ℝ ∞ F U)
    (hf : F 0 = 0) (hi : Function.Injective (fderiv ℝ F 0)) :
    ∃ (O : V 2 ≃ₗᵢ[ℝ] V 2) (e : V 2 ≃ₜ V 2), Supported A e ∧ e =ᶠ[𝓝 0] F ∘ O := by
  obtain ⟨O,hO⟩ := align _ hi
  have df := (hs.contDiffAt (hu.mem_nhds hm)).differentiableAt (by simp)
  have sm : ContDiffOn ℝ ∞ (F ∘ O) (O ⁻¹' U) :=
    hs.comp O.toContinuousLinearEquiv.contDiff.contDiffOn (fun _ h => h)
  have m : (0 : V 2) ∈ O ⁻¹' U := by simpa
  refine ⟨O,interpolate ho hz (hu.preimage O.continuous) m sm (by simp [hf]) ?_⟩
  intro t
  have dO := O.toContinuousLinearEquiv.hasFDerivAt (x := 0)
  rw [(show HasFDerivAt (F ∘ O) _ 0 from
    (show HasFDerivAt F (fderiv ℝ F 0) (O 0) by rw [map_zero]; exact df.hasFDerivAt).comp _ dO).fderiv]
  intro x y eq
  apply O.injective
  apply hO t
  change (1-t.val) • x + t.val • fderiv ℝ F 0 (O x) =
    (1-t.val) • y + t.val • fderiv ℝ F 0 (O y) at eq
  simpa only [map_add,map_smul] using congrArg O eq

namespace DiskChart
variable (c d : DiskChart)

lemma zero_mem : (0 : V 2) ∈ c.A := c.sub (mem_closedBall_self zero_le_one)
lemma center : ‖c.H 0‖ = 1 := (c.eq _ c.zero_mem).1

lemma near_center (eq : c.H 0 = d.H 0) :
    ∀ᶠ x in 𝓝 (0 : V 2), d.H x ∈ sphere (0 : V 3) 1 ∧
      c.G (d.H x) ∈ c.A ∧ c.H (c.G (d.H x)) = d.H x := by
  have ev := radial_open c.opened c.forward c.backward c.eq c.zero_mem
  rw [eq] at ev
  filter_upwards [d.opened.eventually_mem d.zero_mem,
    (d.forward.continuousOn.continuousAt (d.opened.mem_nhds d.zero_mem)).eventually ev]
      with x hx he
  have h := (d.eq _ hx).1
  rw [normalizeV_unit h] at he
  exact ⟨mem_sphere_zero_iff_norm.mpr h,he⟩

lemma transition (eq : c.H 0 = d.H 0) :
    ∃ (O : V 2 ≃ₗᵢ[ℝ] V 2) (e : V 2 ≃ₜ V 2), Supported c.A e ∧
      ∀ᶠ x in 𝓝 (0 : V 2), c.H (e x) = d.H (O x) := by
  let F := c.G ∘ d.H
  let R := d.G ∘ c.H
  have f0 : F 0 = 0 := by rw [show F 0 = c.G (d.H 0) from rfl,← eq,(c.eq _ c.zero_mem).2]
  have left : R ∘ F =ᶠ[𝓝 0] id := by
    filter_upwards [c.near_center d eq,d.opened.eventually_mem d.zero_mem] with x hx hd
    exact (congrArg d.G hx.2.2).trans (d.eq _ hd).2
  have sm : ContDiffOn ℝ ∞ F d.A := c.backward.comp_contDiffOn d.forward
  have df := ((sm.contDiffAt (d.opened.mem_nhds d.zero_mem)).differentiableAt
    (by simp)).hasFDerivAt
  have dr : DifferentiableAt ℝ R (F 0) := by
    rw [f0]
    exact (d.backward.differentiable (by simp) _).comp _
      ((c.forward.contDiffAt (c.opened.mem_nhds c.zero_mem)).differentiableAt (by simp))
  have e := (dr.hasFDerivAt.comp _ df).unique ((hasFDerivAt_id _).congr_of_eventuallyEq left)
  have inj : Function.Injective (fderiv ℝ F 0) :=
    Function.LeftInverse.injective (g := fderiv ℝ R (F 0)) fun x => DFunLike.congr_fun e x
  obtain ⟨O,g,hg,eg⟩ := extend_rotated c.opened c.zero_mem d.opened d.zero_mem sm f0 inj
  refine ⟨O,g,hg,?_⟩
  have ct : Tendsto O (𝓝 0) (𝓝 0) := by simpa using O.continuous.tendsto 0
  filter_upwards [ct.eventually (c.near_center d eq),eg] with x hx he
  exact (congrArg c.H he).trans hx.2.2

lemma transport_eq {e : V 2 ≃ₜ V 2} (he : Supported c.A e)
    {x : V 2} (hx : x ∈ c.A) {z : S2} (hz : z.val = c.H x) :
    (c.transport he z).val = c.H (e x) := by
  have h : z = c.point ⟨x,hx⟩ := Subtype.ext hz
  change (c.lift he z).val = _
  rw [h,c.lift_point]
  rfl

end DiskChart

lemma SphereSmooth.comp {f g : S2 → S2} (hf : SphereSmooth f) (hg : SphereSmooth g) :
    SphereSmooth (f ∘ g) := fun h => hf (hg h)

lemma Supported.mono {A B : Set (V 2)} {e : V 2 ≃ₜ V 2} (he : Supported A e)
    (sub : A ⊆ B) : Supported B e := by
  obtain ⟨a,b,K,c,s,k⟩ := he
  exact ⟨a,b,K,c,s.trans sub,k⟩

def rotate (O : V 2 ≃ₗᵢ[ℝ] V 2) (p : Disk 2) : Disk 2 :=
  ⟨O p.val,by rw [O.norm_map]; exact p.property⟩

lemma rotate_surjective (O : V 2 ≃ₗᵢ[ℝ] V 2) : Function.Surjective (rotate O) :=
  fun p => ⟨rotate O.symm p,Subtype.ext (O.apply_symm_apply _)⟩

def origin : Disk 2 := ⟨0,by simp⟩

/-- Shrink in both charts by the same factor. The extension of the
transition germ then carries one reduced disk to the other. -/
lemma matchDisks {f g : Disk 2 → S2} (hf : Regular f) (hg : Regular g)
    (eq : f origin = g origin) :
    ∃ (T : S2 ≃ₜ S2) (O : V 2 ≃ₗᵢ[ℝ] V 2), SphereSmooth T ∧ SphereSmooth T.symm ∧
      ∀ p, T (f p) = g (rotate O p) := by
  obtain ⟨c,hc⟩ := chart_exists hf
  obtain ⟨d,hd⟩ := chart_exists hg
  have ce : c.H 0 = d.H 0 :=
    (hc origin).trans ((congrArg Subtype.val eq).trans (hd origin).symm)
  obtain ⟨O,e,se,ev⟩ := c.transition d ce
  obtain ⟨δ,hδ,m⟩ := Metric.mem_nhds_iff.mp ev
  obtain ⟨r,k,hr,lt,sk,ek⟩ := shrink (c.opened.inter d.opened)
    (subset_inter c.sub d.sub) hδ
  have a := sk.mono inter_subset_left
  have b := sk.mono inter_subset_right
  let T := ((c.transport a).trans (c.transport se)).trans (d.transport b).symm
  refine ⟨T,O,?_,?_,?_⟩
  · exact (d.lift_smooth b.symm).comp ((c.lift_smooth se).comp (c.lift_smooth a))
  · exact (c.lift_smooth a.symm).comp ((c.lift_smooth se.symm).comp (d.lift_smooth b))
  intro p
  have mem (q : Disk 2) : q.val ∈ ball2 := by simpa [ball2,mem_closedBall] using q.property
  have small : k p.val ∈ ball (0 : V 2) δ := by
    rw [mem_ball,dist_zero_right,ek _ (mem p),norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hr.le p.property) lt
  have step : c.H (e (k p.val)) = d.H (O (k p.val)) := m small
  apply (d.transport b).injective
  change d.transport b ((d.transport b).symm
    (c.transport se (c.transport a (f p)))) = _
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  rw [c.transport_eq se (a.maps (c.sub (mem p))) (c.transport_eq a (c.sub (mem p)) (hc p).symm),
    d.transport_eq b (d.sub (mem (rotate O p))) (hd _).symm, step,ek _ (mem p),
    ek _ (mem (rotate O p)),map_smul]
  rfl

lemma half_origin : (half v L origin).val = -v.val := by
  change (stereoInvFun v.property (L ((2 : ℝ) • (0 : V 2)))).val = _
  rw [smul_zero,map_zero,stereoInvFun_apply]
  simp only [ZeroMemClass.coe_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,smul_zero,
    zero_sub,smul_smul]
  norm_num

theorem straighten : Straightening := by
  intro f hf
  let w := f origin
  let v : S2 := ⟨-w.val,by rw [norm_neg,w.property]⟩
  have hv : v.val ≠ 0 := norm_ne_zero_iff.mp (by rw [v.property]; norm_num)
  have : Fact (finrank ℝ (V 3) = 2 + 1) := ⟨by simp [V]⟩
  let L := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 hv).repr.symm
  have eq : f origin = half v L origin := Subtype.ext
    ((half_origin v L).trans (neg_neg w.val)).symm
  obtain ⟨T,O,hT,iT,e⟩ := matchDisks hf (half_regular v L) eq
  refine ⟨w,T.symm,?_,?_,?_⟩
  · intro z n s k x _
    refine ⟨fun h => iT h,fun h => ?_⟩
    have a := hT h
    rwa [show T ∘ T.symm ∘ k = k from funext fun y => T.apply_symm_apply (k y)] at a
  · intro z
    have m : T.symm z ∈ range f ↔ z ∈ range (half v L) := by
      constructor
      · rintro ⟨p,hp⟩
        exact ⟨_,(e p).symm.trans ((congrArg T hp).trans (T.apply_symm_apply z))⟩
      · rintro ⟨q,rfl⟩
        obtain ⟨p,rfl⟩ := rotate_surjective O q
        exact ⟨p,T.injective ((e p).trans (T.apply_symm_apply _).symm)⟩
    rw [m,half_range,show v.val = -w.val from rfl,inner_neg_left,neg_nonpos]
  · intro p
    change ⟪w.val,(T (f p)).val⟫ = 0 ↔ _
    rw [e]
    have h := (half_height v L (rotate O p)).2
    rw [show v.val = -w.val from rfl,inner_neg_left,neg_eq_zero,
      show (rotate O p).val = O p.val from rfl,O.norm_map] at h
    exact h

end SphereDisk

theorem sphereComplement : sphereComplementType.{u} :=
  SphereDisk.ofStraightening SphereDisk.straighten

end JointTopology.Bands
