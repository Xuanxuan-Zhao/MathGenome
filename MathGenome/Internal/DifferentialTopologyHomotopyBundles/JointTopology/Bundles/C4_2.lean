import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.BrouwerFixedPoint
import Mathlib.Analysis.Quaternion
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C4_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BThomClass
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.AlexanderDuality
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.BasicFundamentalGroups
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.GoodPairQuotient
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.RelativeSingularChains P202Specs.SingularChains P202Specs.CohomologyPairs
namespace JointTopology.Bundles
open BOrientationSpec BundleOrientationSpec EulerSpec LocalSystems ThomSpec Clutch
namespace EulerExample
attribute [-instance] AddCommGroup.toIntModule

abbrev S := Sphere 4
abbrev W := WithLp 2 (Horizontal 4 × ℝ)

def round : S ≃ₜ P202Specs.SpheresDisks.sphere 4 := by
  have h : Module.finrank ℝ W = 5 := by
    rw [(WithLp.linearEquiv 2 ℝ (Horizontal 4 × ℝ)).finrank_eq]
    simp [Horizontal]
  let e := ((stdOrthonormalBasis ℝ W).reindex (finCongr h)).repr
  apply ((WithLp.homeomorphProd 2 (Horizontal 4) ℝ).symm.trans e.toHomeomorph).subtype
  intro x
  change ‖x.1‖ ^ 2 + x.2 ^ 2 = 1 ↔ ‖e (WithLp.toLp 2 x) - 0‖ = 1
  rw [sub_zero,e.norm_map]
  have h1 := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 x)
  change _ = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 at h1
  rw [Real.norm_eq_abs, sq_abs] at h1
  constructor <;> intro hx <;> nlinarith [norm_nonneg (WithLp.toLp 2 x)]

instance simply : SimplyConnectedSpace S := by
  let : SimplyConnectedSpace (P202Specs.SpheresDisks.sphere 4) :=
    (P202.Topology.spheresSimplyConnected 4 (by decide)).2
  exact round.toHomotopyEquiv.simplyConnectedSpace

lemma zeroRel : IsZero (relativeCohomology ℤ ℤ (EulerSpec.base S) 3) := by
  let P := EulerSpec.base S
  have hp : IsIso (projection (ordinaryFunctor ℤ ℤ) P) :=
    cokernel.π_of_zero (P202.GoodPairQuotient.empty_inclusion_eq_zero ℤ (TopCat.of S))
  have ht : IsIso (relativeToAbsolute ℤ ℤ P) := by unfold relativeToAbsolute; infer_instance
  let f := asIso (homologyMap (relativeToAbsolute ℤ ℤ P) 3)
  let g := (ordinaryCohomologyFunctor ℤ ℤ 3).mapIso (TopCat.isoOfHomeo (X := TopCat.of S) (Y := P202Specs.SpheresDisks.sphere 4) round).op
  exact f.isZero_iff.mpr (g.isZero_iff.mp
    ((P202.AlexanderDuality.positiveReducedCohomologyIso ℤ
      (P202Specs.SpheresDisks.sphere 4) 3 (by decide)).isZero_iff.mpr
    (P202.AlexanderDuality.sphere_reducedCohomology_concentrated ℤ 4 3 (by decide))))



/- Transport the orientation generators to one fixed fiber. Simple connectivity makes this independent of the path. -/
def oriented (V : VBundle ℝ S) : Orientation V := by
  let O := BundleOrientation.canonical V
  let b : FundamentalGroupoid S := ⟨Classical.arbitrary S⟩
  let p (x : FundamentalGroupoid S) : x ⟶ b :=
    ((simply_connected_iff_unique_homotopic S).mp simply).2 x.as b.as |>.some |>.default
  let e := (BundleOrientation.basisOf (BundleOrientation.g_gen V O b)).symm
  refine ⟨constLine ℤ S, fun x => (O.fiber x).trans
    (((O.system.mapIso (asIso (p ⟨x⟩))).toLinearEquiv).trans e), ?_⟩
  intro i x y q hx hy hq a d ha hd
  change e (O.system.map (p ⟨x⟩) (O.fiber x a)) = e (O.system.map (p ⟨y⟩) (O.fiber y d))
  have he : p ⟨x⟩ = FundamentalGroupoid.fromPath (.mk q) ≫ p ⟨y⟩ :=
    Subsingleton.elim (α := Path.Homotopic.Quotient x b.as) _ _
  rw [he,Functor.map_comp,ModuleCat.comp_apply,O.chart i q hx hy hq a d ha hd]


/- Read the local cocycle as a functional on relative chains and pull an ordinary primitive back through the same comparison. -/
open ThomClass in
lemma vanish (a : localH ℤ (EulerSpec.base S) (constLine ℤ S) 3) : a = 0 := by
  let P := EulerSpec.base S
  let M := ModuleCat.of ℤ ℤ
  let K := relativeCochains ℤ M P
  have hex : K.ExactAt 3 := (exactAt_iff_isZero_homology K 3).mpr zeroRel
  rw [K.exactAt_iff' 2 3 4 ((ComplexShape.up ℤ).prev_eq' rfl) ((ComplexShape.up ℤ).next_eq' rfl)] at hex
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ a
  have hz : relativeCoboundary P (constant P.space M) 3 z.val = 0 := z.property
  have h : K.d 3 4 (functional P M 3 z.val) = 0 := by
    apply LinearMap.ext
    intro c
    change functional P M 3 z.val ((ordinary ℤ ℤ P).d 4 3 c) = 0
    refine (functional_d P M 3 z.val c).symm.trans ?_
    rw [hz]
    unfold functional
    rw [map_zero]; rfl
  obtain ⟨b,hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex _ h
  let E := (((Compare.constants M 2).2.1 P).2.choose).trans (quotientCochainsEquiv ℤ M P 2).symm
  let y := E.symm b
  have hy : functional P M 2 y = b := E.apply_symm_apply b
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨y,?_⟩
  apply ((((Compare.constants M 3).2.1 P).2.choose).trans
    (quotientCochainsEquiv ℤ M P 3).symm).injective
  apply LinearMap.ext
  intro c
  change functional P M 3 (relativeCoboundary P (constant P.space M) 2 y) c =
    functional P M 3 z.val c
  rw [functional_d,hy]
  exact congrArg (fun t : (K.sc' 2 3 4).X₂ => (show chainAt P 3 →ₗ[ℤ] M from t) c) hb
open scoped Quaternion
open P202.Cellular
abbrev D := ↥(Disk 4)
def ii : ℍ := ⟨0,1,0,0⟩
def jj : ℍ := ⟨0,0,1,0⟩
lemma ii_sq : ii * ii = -1 := by ext <;> norm_num [ii]

/- Lift a disk of imaginary units under conjugation of i. Two non-antipodal units b,c are intertwined by b+c. -/
lemma conjLift (a : D → ℍ) (ha : Continuous a) (hs : ∀ x, a x * a x = -1) :
    ∃ u : D → ℍ, Continuous u ∧ (∀ x, u x ≠ 0) ∧ ∀ x, a x * u x = u x * ii := by
  let P (b : D → ℍ) := ∃ u : D → ℍ, Continuous u ∧ (∀ x, u x ≠ 0) ∧
    ∀ x, b x * u x = u x * ii
  have step (b c : D → ℍ) (hb : Continuous b) (hc : Continuous c)
      (sb : ∀ x, b x * b x = -1) (sc : ∀ x, c x * c x = -1)
      (hne : ∀ x, b x + c x ≠ 0) : P b → P c := by
    rintro ⟨u,hu,hn,he⟩
    refine ⟨fun x => (b x + c x) * u x, (hb.add hc).mul hu,
      fun x => mul_ne_zero (hne x) (hn x), fun x => ?_⟩
    rw [← mul_assoc, mul_add, sc, mul_assoc (b x + c x), ← he, ← mul_assoc, add_mul (b x) (c x), sb, add_comm]
  let r : unitInterval × D → D := fun z => ⟨z.1.val • z.2.val, by
    have hx : ‖z.2.val‖ ≤ 1 := by simpa only [Disk,Metric.mem_closedBall,dist_zero_right] using z.2.property
    simp only [Disk,Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg z.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) z.1.property.2).trans hx⟩
  have hr : Continuous r := by unfold r; fun_prop
  let f (t : unitInterval) (x : D) := a (r (t,x))
  have hf (t) : Continuous (f t) := (ha.comp hr).comp (continuous_const.prodMk continuous_id)
  have sf (t x) : f t x * f t x = -1 := hs _
  have : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let U (t : unitInterval) := (Prod.fst '' {z : unitInterval × D | f t z.2 + a (r z) = 0})ᶜ
  have ho (t) : IsOpen (U t) := (isClosedMap_fst_of_compactSpace _
    (isClosed_eq (((hf t).comp continuous_snd).add (ha.comp hr)) continuous_const)).isOpen_compl
  have hm (t) : t ∈ U t := by
    rintro ⟨⟨s,x⟩,h,rfl⟩
    change f s x + f s x = 0 at h
    have hz : f s x = 0 := by
      rw [← two_smul ℝ] at h
      exact (smul_eq_zero.mp h).resolve_left (by norm_num)
    simpa [hz] using sf s x
  have hn (t s) (h : s ∈ U t) (x) : f t x + f s x ≠ 0 :=
    fun e => h ⟨(s,x),e,rfl⟩
  obtain ⟨t,h0,mono,⟨N,hN⟩,cover⟩ := exists_monotone_Icc_subset_open_cover_unitInterval ho
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hm x⟩)
  have aux (n : ℕ) : P (f (t n)) := by
    induction n with
    | zero =>
      rw [h0]
      let o : D := ⟨0, by simp [Disk]⟩
      have he : f 0 = fun _ => a o := by
        funext x
        exact congrArg a (Subtype.ext (by simp [r,o]))
      rw [he]
      by_cases h : ii + a o = 0
      · refine ⟨fun _ => jj, continuous_const, fun _ => ?_, fun _ => ?_⟩
        · intro e
          simpa [jj] using congrArg (fun q : ℍ => q.imJ) e
        · rw [show a o = -ii from eq_neg_of_add_eq_zero_right h]
          ext <;> norm_num [ii,jj]
      · exact step (fun _ => ii) _ continuous_const continuous_const (fun _ => ii_sq)
          (fun _ => hs o) (fun _ => h) ⟨fun _ => 1, continuous_const, fun _ => one_ne_zero, by simp⟩
    | succ n ih =>
      obtain ⟨i,hi⟩ := cover n
      have hle := mono (Nat.le_succ n)
      exact step _ _ (hf i) (hf _) (sf i) (sf _) (hn i _ (hi ⟨hle,le_rfl⟩))
        (step _ _ (hf _) (hf i) (sf _) (sf i)
          (fun x => by rw [add_comm]; exact hn i _ (hi ⟨le_rfl,hle⟩) x) ih)
  have he : f (t N) = a := by
    funext x
    exact congrArg a (Subtype.ext (by simp [r,hN N le_rfl]))
  exact he ▸ aux N

def quat : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] ℍ :=
  ((stdOrthonormalBasis ℝ ℍ).reindex (finCongr Quaternion.finrank_eq_four)).repr.symm


/- Lifts on both disks would turn the equatorial identity into a map commuting with i. Project onto the complex plane and add a j component inside the disk to obtain a nonvanishing extension. -/
lemma obstruction (a b : D → ℍ) (ha : Continuous a) (hb : Continuous b)
    (sa : ∀ x, a x * a x = -1) (sb : ∀ x, b x * b x = -1)
    (hab : ∀ x : D, ‖x.val‖ = 1 → a x * quat x.val = quat x.val * b x) : False := by
  obtain ⟨u,hu,nu,eu⟩ := conjLift a ha sa
  obtain ⟨v,hv,nv,ev⟩ := conjLift b hb sb
  let z (x : D) := (u x)⁻¹ * quat x.val * v x
  have hz : Continuous z := ((hu.inv₀ nu).mul (quat.continuous.comp continuous_subtype_val)).mul hv
  let w (x : D) := (z x).re • (1 : ℍ) + (z x).imI • ii + (1 - ‖x.val‖) • jj
  have hw : Continuous w := (((Quaternion.continuous_re.comp hz).smul continuous_const).add
    ((Quaternion.continuous_imI.comp hz).smul continuous_const)).add
      ((continuous_const.sub continuous_subtype_val.norm).smul continuous_const)
  have eq (x : D) (hx : ‖x.val‖ = 1) : w x = z x := by
    have hc : z x * ii = ii * z x := by
      apply mul_left_cancel₀ (nu x)
      have ht : u x * z x = quat x.val * v x := by
        unfold z
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (nu x),one_mul]
      rw [← mul_assoc,ht,← mul_assoc (u x),← eu,mul_assoc (a x),ht,
        ← mul_assoc (a x),hab x hx,mul_assoc (quat x.val) (b x),ev,mul_assoc]
    have hj := congrArg (fun q : ℍ => q.imK) hc
    have hk := congrArg (fun q : ℍ => q.imJ) hc
    simp [ii] at hj hk
    ext <;> simp [w,ii,jj,hx] <;> linarith
  have nw (x : D) : w x ≠ 0 := by
    intro h
    have hx := congrArg (fun q : ℍ => q.imJ) h
    simp [w,ii,jj] at hx
    have he : ‖x.val‖ = 1 := by linarith
    rw [eq x he] at h
    have hn : quat x.val ≠ 0 := norm_ne_zero_iff.mp (by rw [quat.norm_map,he]; norm_num)
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (nu x)) hn) (nv x) h
  let F (x : D) := quat.symm (u x * w x * (v x)⁻¹)
  have hF : Continuous F := quat.symm.continuous.comp ((hu.mul hw).mul (hv.inv₀ nv))
  have nF (x : D) : ‖F x‖ ≠ 0 := by
    unfold F
    rw [quat.symm.norm_map]
    exact norm_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (nu x) (nw x)) (inv_ne_zero (nv x)))
  apply P202.BrouwerFixedPoint.noRetraction 3
  have mem (x : D) : ‖F x‖⁻¹ • F x ∈ P202.Cellular.Sphere 4 := by
    simp [P202.Cellular.Sphere,norm_smul,inv_mul_cancel₀ (nF x)]
  refine ⟨fun x => ⟨‖F x‖⁻¹ • F x, mem x⟩,
    ((hF.norm.inv₀ nF).smul hF).subtype_mk mem, ?_⟩
  intro y
  let x : D := boundaryInclusion 4 y
  have hx : ‖x.val‖ = 1 := by
    change ‖y.val‖ = 1
    simpa only [P202.Cellular.Sphere,Metric.mem_sphere,dist_zero_right] using y.property
  have hf : F x = x.val := by
    unfold F
    rw [eq x hx]
    unfold z
    rw [← mul_assoc (u x),← mul_assoc (u x),mul_inv_cancel₀ (nu x),one_mul,
      mul_assoc,mul_inv_cancel₀ (nv x),mul_one,LinearIsometryEquiv.symm_apply_apply]
  apply Subtype.ext
  change ‖F x‖⁻¹ • F x = x.val
  rw [hf,hx,inv_one,one_smul]

def qRe : ℍ →ₗ[ℝ] ℝ := QuaternionAlgebra.reₗ _ _ _
abbrev ImQ := ↥(LinearMap.ker qRe)

lemma imag (v : ImQ) : star (v.val) = -v.val := Quaternion.star_eq_neg.mpr v.property

def rotate (q : ℍ) : ImQ →L[ℝ] ImQ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => ⟨q * v.val * star q, by
      change (q * v.val * star q).re = 0
      apply Quaternion.star_eq_neg.mp
      rw [star_mul,star_mul,star_star,imag,neg_mul,mul_neg,mul_assoc]⟩
    map_add' := by intros; apply Subtype.ext; simp [mul_add,add_mul]
    map_smul' := by intros; apply Subtype.ext; simp }

lemma starUnit (q : ℍ) (h : ‖q‖ = 1) : star q * q = 1 := by
  simp [Quaternion.star_mul_self,Quaternion.normSq_eq_norm_mul_self,h]

lemma undo (q : ℍ) (h : ‖q‖ = 1) (v : ImQ) : rotate (star q) (rotate q v) = v := by
  apply Subtype.ext
  change star q * (q * v.val * star q) * star (star q) = v.val
  rw [star_star, ← mul_assoc, ← mul_assoc,starUnit q h,one_mul,mul_assoc,starUnit q h,mul_one]

def chartSet (i : Bool) : Set S :=
  if i then {x | -1 < x.val.2} else {x | x.val.2 < 1}
def unitQ (x : S) := ‖x.val.1‖⁻¹ • quat x.val.1
def tr (i j : Bool) (x : S) : ImQ →L[ℝ] ImQ :=
  if i = j then ContinuousLinearMap.id ℝ ImQ else
    rotate (if j then unitQ x else star (unitQ x))

lemma horiz {i j : Bool} (h : i ≠ j) {x : S} (hx : x ∈ chartSet i ∩ chartSet j) :
    ‖x.val.1‖ ≠ 0 := by
  intro he
  have t := x.property
  rw [he] at t
  cases i <;> cases j <;> simp [chartSet] at hx h <;> nlinarith [hx.1,hx.2]


/- The two charts omit opposite poles. On the equator the transition from south to north is conjugation by the unit quaternion itself. -/
def qAtlas : VectorBundleCore ℝ S ImQ Bool where
  baseSet := chartSet
  isOpen_baseSet i := by
    cases i
    · exact isOpen_lt continuous_subtype_val.snd continuous_const
    · exact isOpen_lt continuous_const continuous_subtype_val.snd
  indexAt x := decide (0 ≤ x.val.2)
  mem_baseSet_at x := by
    by_cases h : 0 ≤ x.val.2 <;> simp [chartSet,h] <;> linarith
  coordChange := tr
  coordChange_self := by intros; simp [tr]
  continuousOn_coordChange i j := by
    by_cases h : i = j
    · rw [show tr i j = fun _ => ContinuousLinearMap.id ℝ ImQ by funext; simp [tr,h]]
      exact continuousOn_const
    rw [continuousOn_iff_continuous_domRestrict,continuous_clm_apply]
    intro v
    let U := chartSet i ∩ chartSet j
    have hc : Continuous (fun x : U => x.val.val.1) := continuous_subtype_val.subtype_val.fst
    have hq : Continuous (fun x : U => unitQ x.val) :=
      (hc.norm.inv₀ (fun x => horiz h x.property)).smul (quat.continuous.comp hc)
    have hg : Continuous (fun x : U => if j then unitQ x.val else star (unitQ x.val)) := by
      cases j <;> simp only [Bool.false_eq_true,↓reduceIte] <;> first | exact hq | exact hq.star
    simp only [Set.domRestrict_apply,tr,ite_eq_right h]
    exact ((hg.mul (continuous_const (y := v.val))).mul hg.star).subtype_mk _
  coordChange_comp i j k x hx v := by
    by_cases h : i = j
    · subst j; simp [tr]
    have hq : ‖unitQ x‖ = 1 := by
      simp [unitQ,norm_smul,inv_mul_cancel₀ (horiz h hx.1)]
    cases i <;> cases j <;> cases k <;> simp [tr] at h ⊢
    · exact undo _ hq v
    · simpa using undo (star (unitQ x)) (by simpa using hq) v

def V : VBundle ℝ S where
  F := ImQ
  E := qAtlas.Fiber
  addE := fun _ => inferInstanceAs (IsTopologicalAddGroup ImQ)
  smulE := fun _ => inferInstanceAs (ContinuousSMul ℝ ImQ)

lemma rank : V.rank = 3 := by
  have h := qRe.finrank_range_add_finrank_ker
  rw [show qRe.range = ⊤ from LinearMap.range_eq_top.mpr (fun r => ⟨(r : ℍ),rfl⟩),finrank_top,
    Module.finrank_self,Quaternion.finrank_eq_four] at h
  change Module.finrank ℝ (LinearMap.ker qRe) = 3
  omega

def hemi (i : Bool) (x : D) : S :=
  ⟨(x.val, if i then Real.sqrt (1 - ‖x.val‖^2) else -Real.sqrt (1 - ‖x.val‖^2)), by
    have hx : ‖x.val‖ ≤ 1 := by simpa only [Disk,Metric.mem_closedBall,dist_zero_right] using x.property
    have h := Real.sq_sqrt (show 0 ≤ 1 - ‖x.val‖^2 by nlinarith [norm_nonneg x.val])
    cases i <;> simp <;> linarith⟩

lemma hemiCont (i : Bool) : Continuous (hemi i) := by
  cases i <;> unfold hemi <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

lemma hemiMem (i : Bool) (x : D) : hemi i x ∈ chartSet i := by
  cases i <;> simp [hemi,chartSet] <;> linarith [Real.sqrt_nonneg (1 - ‖x.val‖ ^ 2)]


/- Normalize the coordinates of a hypothetical section on the two closed hemispheres. -/
lemma noSection : ¬ ∃ s : ∀ x, V.E x, Continuous (fun x => (⟨x, s x⟩ : V.Total)) ∧
    ∀ x, s x ≠ 0 := by
  rintro ⟨s,hs,hn⟩
  let c (i : Bool) (x : D) : ImQ := qAtlas.coordChange (qAtlas.indexAt (hemi i x)) i
    (hemi i x) (s (hemi i x))
  have hc (i) : Continuous (c i) := by
    have h : Continuous (fun x => (⟨x,s x⟩ : qAtlas.TotalSpace)) := hs
    exact ((qAtlas.localTriv i).continuousOn.comp_continuous (h.comp (hemiCont i))
      (fun x => (qAtlas.mem_localTriv_source i _).mpr (hemiMem i x))).snd
  have nc (i x) : (c i x).val ≠ 0 := by
    intro h
    have hz : c i x = 0 := Subtype.ext h
    let y := hemi i x
    have he := qAtlas.coordChange_comp (qAtlas.indexAt y) i (qAtlas.indexAt y) y
      ⟨⟨qAtlas.mem_baseSet_at y,hemiMem i x⟩,qAtlas.mem_baseSet_at y⟩ (s y)
    change qAtlas.coordChange i (qAtlas.indexAt y) y (c i x) = _ at he
    rw [hz,map_zero,qAtlas.coordChange_self _ _ (qAtlas.mem_baseSet_at y)] at he
    exact hn y he.symm
  let a (i : Bool) (x : D) := ‖(c i x).val‖⁻¹ • (c i x).val
  have ha (i) : Continuous (a i) :=
    ((hc i).subtype_val.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (nc i x))).smul (hc i).subtype_val
  have sa (i x) : a i x * a i x = -1 := by
    have hu : ‖a i x‖ = 1 := by simp [a,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nc i x))]
    have he : star (a i x) = -a i x := by simp [a,imag]
    have h := starUnit _ hu
    rw [he,neg_mul] at h
    simpa only [neg_neg] using congrArg Neg.neg h
  apply obstruction (a true) (a false) (ha _) (ha _) (sa _) (sa _)
  intro x hx
  have hy : hemi false x = hemi true x := by simp [hemi,hx]
  let y := hemi true x
  have he := qAtlas.coordChange_comp (qAtlas.indexAt y) false true y
    ⟨⟨qAtlas.mem_baseSet_at y,by unfold y; rw [← hy]; exact hemiMem false x⟩,hemiMem true x⟩ (s y)
  have hq : unitQ y = quat x.val := by simp [unitQ,y,hemi,hx]
  have ht : c true x = rotate (quat x.val) (c false x) := by
    unfold c
    rw [hy, ← hq]
    exact he.symm
  have heq : (c true x).val = quat x.val * (c false x).val * star (quat x.val) :=
    congrArg Subtype.val ht
  have hu : ‖quat x.val‖ = 1 := (quat.norm_map _).trans hx
  have hn' : ‖(c true x).val‖ = ‖(c false x).val‖ := by simp [heq,norm_mul,hu]
  unfold a
  rw [hn',heq,smul_mul_assoc,mul_assoc,starUnit _ hu,mul_one,mul_smul_comm]

end EulerExample

theorem vanishingEulerWithoutSection : vanishingEulerWithoutSectionType := by
  let V := EulerExample.V
  refine ⟨V, EulerExample.rank, EulerExample.oriented V, ⟨Iso.refl _⟩, ?_, EulerExample.noSection⟩
  have hz : ∀ (n : ℕ), n = 3 → ∀ a : localH ℤ (EulerSpec.base EulerExample.S)
      (constLine ℤ EulerExample.S) n, a = 0 := by
    rintro _ rfl
    exact EulerExample.vanish
  exact hz V.rank EulerExample.rank _

end JointTopology.Bundles
