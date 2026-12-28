import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BOrientation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DLinearSign
import Mathlib.Topology.Homotopy.Lifting

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory Bundle P202Specs.LocalOrientation P202Specs.RelativeSingularChains
open scoped Bundle Topology
namespace JointTopology.BOrientation
open DiskSpec LinearSignSpec BOrientationSpec
universe u
variable {X : Type u} [TopologicalSpace X] (V : VBundle ℝ X)

def center (x : X) : Chart V := ⟨trivializationAt V.F V.E x, inferInstance⟩
lemma mem (x : X) : x ∈ (center V x).val.baseSet := mem_baseSet_trivializationAt _ _ _

theorem fiber : fiberType.{u} := by
  intro X _ V x
  refine ⟨fun b => DLinearSign.generators ℤ _ _ b 1, ?_⟩
  intro j hj
  by_cases h : j < 0
  · exact (P202.RelativeSingularChains.ordinary_negative ℤ ℤ _ j h).2
  obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt h)
  let b := frame V (center V x) x (mem V x)
  have := (DiskProduct.comparison ℤ V.rank).1
  let e := asIso (HomologicalComplex.homologyMap
    (relativeMap (P202Specs.SingularChains.ordinaryFunctor ℤ ℤ) (intoLocal V.rank)) (m : ℤ))
  let f := (relativeHomologyFunctor ℤ ℤ m).mapIso (asIso (induced b))
  exact ((Singular.diskHomology ℤ ℤ V.rank m).2 (by omega)).of_iso (f.symm ≪≫ e.symm)

theorem transition : transitionType.{u} := by
  intro X _ V x b c a d ha hd
  let I := ContinuousLinearEquiv.refl ℝ (V.E x)
  have h := DLinearSign.action ℤ _ _ _ b c I 1 1 a d ha hd
  have hi : induced I = 𝟙 _ := by apply PairMap.ext; rfl
  rw [hi, CategoryTheory.Functor.map_id, Units.val_one, one_mul, one_mul] at h
  exact h

def gen {x : X} (b : Frame V x) : H V x := ((fiber V x).1 b).choose
lemma oriented {x : X} (b : Frame V x) : Oriented ℤ b 1 (gen V b) :=
  ((fiber V x).1 b).choose_spec.1.1

def basis {x : X} (b : Frame V x) : ℤ ≃ₗ[ℤ] H V x :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _ (gen V b))
    ((fiber V x).1 b).choose_spec.1.2

lemma basis_apply {x : X} (b : Frame V x) (z : ℤ) : basis V b z = z • gen V b := by
  have h : basis V b 1 = gen V b := LinearMap.toSpanSingleton_apply_one ℤ _ _
  simpa only [zsmul_eq_mul, mul_one, Int.cast_id, h] using (map_zsmul (basis V b) z (1 : ℤ))

open Classical in
def change (i j : Chart V) (x : X) : ℤ ≃ₗ[ℤ] ℤ :=
  if h : x ∈ i.val.baseSet ∩ j.val.baseSet then
    (basis V (frame V i x h.1)).trans (basis V (frame V j x h.2)).symm
  else LinearEquiv.refl ℤ ℤ

lemma change_eq (i j : Chart V) {x : X} (h : x ∈ i.val.baseSet ∩ j.val.baseSet) (z : ℤ) :
    change V i j x z = z * sign ((frame V i x h.1).trans (frame V j x h.2).symm) := by
  rw [change, dite_eq_left h, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  rw [basis_apply, basis_apply]
  rw [transition V x _ _ _ _ (oriented V (frame V i x h.1)) (oriented V (frame V j x h.2)),
    smul_smul]

def matrix (i j : Chart V) (x : X) : E V.rank ≃L[ℝ] E V.rank :=
  letI := i.property
  letI := j.property
  ((model V).trans (i.val.coordChangeL ℝ j.val x)).trans (model V).symm

lemma matrix_eq (i j : Chart V) {x : X} (h : x ∈ i.val.baseSet ∩ j.val.baseSet) :
    matrix V i j x = (frame V i x h.1).trans (frame V j x h.2).symm := by
  have := i.property
  have := j.property
  ext v k
  simp only [matrix, ContinuousLinearEquiv.trans_apply, Trivialization.coordChangeL_apply _ _ h]
  rfl

lemma matrix_cont (i j : Chart V) :
    ContinuousOn (fun x => (matrix V i j x : E V.rank →L[ℝ] E V.rank))
      (i.val.baseSet ∩ j.val.baseSet) := by
  have := i.property
  have := j.property
  rw [continuousOn_clm_apply]
  intro v
  refine (model V).symm.continuous.comp_continuousOn ?_
  have hi := i.val.continuousOn_symm_prodMk_left (v := model V v)
  refine (j.val.continuousOn.comp (hi.mono Set.inter_subset_left) ?_).snd.congr ?_
  · intro x hx
    rw [Trivialization.mem_source, i.val.proj_symm_apply' hx.1]
    exact hx.2
  · intro x hx
    exact i.val.coordChangeL_apply' j.val hx _

lemma sign_cont {n : ℕ} {s : Set X} (f : X → E n ≃L[ℝ] E n)
    (hf : ContinuousOn (fun x => (f x : E n →L[ℝ] E n)) s) :
    ContinuousOn (fun x => sign (f x)) s := by
  let d := fun x => (LinearEquiv.det (f x).toLinearEquiv).val
  have hd : ContinuousOn d s := by
    simp only [d, LinearEquiv.coe_det]
    exact ContinuousLinearMap.continuous_det.comp_continuousOn hf
  intro x hx
  rcases lt_or_gt_of_ne (show d x ≠ 0 from (LinearEquiv.det (f x).toLinearEquiv).ne_zero) with h|h
  · refine (continuousWithinAt_const (b := (-1 : ℤ))).congr_of_eventuallyEq ?_ (ite_eq_right (not_lt_of_ge h.le))
    filter_upwards [(hd x hx).eventually (Iio_mem_nhds h)] with y hy
    exact ite_eq_right (not_lt_of_ge (show d y < 0 from hy).le)
  · refine (continuousWithinAt_const (b := (1 : ℤ))).congr_of_eventuallyEq ?_ (ite_eq_left h)
    filter_upwards [(hd x hx).eventually (Ioi_mem_nhds h)] with y hy
    exact ite_eq_left hy

/-- Glue discrete copies of ℤ using the change of homology generators. -/
def core : FiberBundleCore (Chart V) X ℤ where
  baseSet i := i.val.baseSet
  isOpen_baseSet i := i.val.open_baseSet
  indexAt := center V
  mem_baseSet_at := mem V
  coordChange i j x := change V i j x
  coordChange_self := by
    intro i x hx z
    simp [change, hx]
  coordChange_comp := by
    rintro i j k x ⟨⟨hi,hj⟩,hk⟩ z
    simp [change,hi,hj,hk]
  continuousOn_coordChange := by
    intro i j
    have h := sign_cont (matrix V i j) (matrix_cont V i j)
    refine (continuous_snd.continuousOn.mul (h.comp continuous_fst.continuousOn
      (fun _ hp => hp.1))).congr ?_
    intro p hp
    simp only [Pi.mul_apply, Function.comp_apply, change_eq V i j hp.1, matrix_eq V i j hp.1]

theorem covering : IsCoveringMap (core V).proj :=
  IsCoveringMap.mk _ (fun _ => ℤ) (core V).localTrivAt (core V).mem_localTrivAt_baseSet

def point (x : X) (z : ℤ) : (core V).proj ⁻¹' {x} := ⟨⟨x,z⟩, rfl⟩

def coord (p : (core V).TotalSpace) : ℤ := p.2

lemma point_coord {x : X} (p : (core V).proj ⁻¹' {x}) : point V x (coord V p.val) = p := by
  rcases p with ⟨⟨y,z⟩,h⟩
  change y = x at h
  subst y
  rfl

def scale (z : ℤ) (p : (core V).TotalSpace) : (core V).TotalSpace :=
  ⟨p.1,z * coord V p⟩

lemma scale_cont (z : ℤ) : Continuous (scale V z) := by
  rw [continuous_iff_continuousAt]
  intro p
  let e := (core V).localTrivAt p.1
  have he : p ∈ e.source := e.mem_source.mpr (mem V _)
  have h := e.continuousOn.continuousAt (e.open_source.mem_nhds he)
  refine e.continuousAt_of_comp_left (e.continuousAt_proj he) (mem V _) ?_
  have eq : e ∘ scale V z = fun q => ((e q).1, z * (e q).2) := by
    funext q
    refine Prod.ext rfl ?_
    change change V (center V q.1) (center V p.1) q.1 (z * coord V q) =
      z * change V (center V q.1) (center V p.1) q.1 (coord V q)
    simpa only [smul_eq_mul] using (change V (center V q.1) (center V p.1) q.1).map_smul z (coord V q)
  rw [eq]
  exact h.fst.prodMk (continuousAt_const.mul h.snd)

/-- Covering monodromy descends to endpoint-fixed homotopy classes. Mathlib constructs
path lifts by subdividing the interval into pieces over evenly covered sets. -/
def move {x y : X} (p : Path.Homotopic.Quotient x y) (z : ℤ) : ℤ :=
  coord V ((covering V).monodromy p (point V x z)).val

/-- Scaling a lift gives the lift from the scaled initial element. -/
lemma move_mul {x y : X} (p : Path.Homotopic.Quotient x y) (z : ℤ) :
    move V p z = z * move V p 1 := by
  obtain ⟨p⟩ := p
  let g := (covering V).liftPath p (point V x 1).val p.source
  let f : C(unitInterval, (core V).TotalSpace) := ⟨scale V z ∘ g, (scale_cont V z).comp g.continuous⟩
  have h : (core V).proj ∘ f = p := (covering V).liftPath_lifts p (point V x 1).val p.source
  have h0 : f 0 = (point V x z).val := by
    change scale V z ((covering V).liftPath p (point V x 1).val p.source 0) = _
    rw [IsCoveringMap.liftPath_zero]
    change (⟨x,z * 1⟩ : (core V).TotalSpace) = _
    rw [mul_one]
    rfl
  exact congrArg (coord V) ((covering V).monodromy_eq_apply_one (γ := p)
    (e := point V x z) (Γ := f) h h0)

def linearMove {x y : X} (p : Path.Homotopic.Quotient x y) : ℤ →ₗ[ℤ] ℤ where
  toFun := move V p
  map_add' a b := by
    rw [move_mul V p (a+b), move_mul V p a, move_mul V p b, add_mul]
  map_smul' a b := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [move_mul V p (a*b), move_mul V p b, mul_assoc]

def system : LocalSystems.System.{0,0,u} ℤ X where
  obj _ := ModuleCat.of ℤ ℤ
  map p := ModuleCat.ofHom (linearMove V p)
  map_id x := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change move V (.refl x.as) z = z
    rw [move, IsCoveringMap.monodromy_refl]
    rfl
  map_comp {x y w} p q := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change move V (Path.Homotopic.Quotient.trans p q) z = move V q (move V p z)
    unfold move
    rw [IsCoveringMap.monodromy_trans_apply, point_coord]

def identify (x : X) : H V x ≃ₗ[ℤ] ℤ :=
  (basis V (frame V (center V x) x (mem V x))).symm

lemma identify_eq (i : Chart V) (x : X) (hx : x ∈ i.val.baseSet)
    (a : H V x) (ha : Oriented ℤ (frame V i x hx) 1 a) :
    identify V x a = change V i (center V x) x 1 := by
  have he : a = gen V (frame V i x hx) :=
    (DLinearSign.oriented_eq ℤ _ _ ha).trans
      (DLinearSign.oriented_eq ℤ _ _ (oriented V _)).symm
  rw [change, dite_eq_left (show x ∈ i.val.baseSet ∩ (center V x).val.baseSet from
    ⟨hx,mem V x⟩), LinearEquiv.trans_apply, basis_apply, one_smul, he]
  rfl

lemma move_chart (i : Chart V) {x y : X} (p : Path x y) (hp : ∀ t, p t ∈ i.val.baseSet) :
    move V (.mk p) (change V i (center V x) x 1) = change V i (center V y) y 1 := by
  let e := (core V).localTriv i
  let g := fun t => e.toOpenPartialHomeomorph.symm (p t, (1 : ℤ))
  have hg : Continuous g := e.continuousOn_symm_prodMk_left.comp_continuous p.continuous hp
  let f : C(unitInterval, (core V).TotalSpace) := ⟨g,hg⟩
  have h : (core V).proj ∘ f = p := rfl
  have h0 : f 0 = (point V x (change V i (center V x) x 1)).val := by
    change e.toOpenPartialHomeomorph.symm (p 0, (1 : ℤ)) = _
    rw [p.source]
    rfl
  have he := congrArg (coord V) ((covering V).monodromy_eq_apply_one (γ := p)
    (e := point V x (change V i (center V x) x 1)) (Γ := f) h h0)
  refine he.trans ?_
  change coord V (e.toOpenPartialHomeomorph.symm (p 1, (1 : ℤ))) = _
  rw [p.target]
  rfl

theorem assembly : assemblyType.{u} := by
  intro X _ V
  refine ⟨system V, identify V, ?_⟩
  intro i x y p hx hy hp a d ha hd
  change move V (.mk p) (identify V x a) = identify V y d
  rw [identify_eq V i x hx a ha, identify_eq V i y hy d hd]
  exact move_chart V i p hp

end JointTopology.BOrientation
