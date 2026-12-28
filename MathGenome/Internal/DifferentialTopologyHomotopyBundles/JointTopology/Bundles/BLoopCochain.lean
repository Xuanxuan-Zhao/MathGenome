import Mathlib.Topology.Subpath
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWParacompact
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BNumerable
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLoopCochain
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.DiskBoundaryFilling

/-!
# The degree-two obstruction for sections

The cochain is indexed by oriented characteristic disks. A path to the
center specifies a lift, with inverse transport as in TOP-04. First we
prove the extension criterion for arbitrary normalized charts. We then
construct the charts and local system from continuous path transport.
Finally we obtain that transport for both bundles using local isometries.
-/
noncomputable section
namespace JointTopology.Bundles.Loop
open P202.Cellular P202Specs.Topology unitInterval CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe u
variable {X E : Type u} [TopologicalSpace X] [TopologicalSpace E]
  {D : X → Type} [∀ x, TopologicalSpace (D x)] {inc : ∀ x, D x → E}

theorem lift_prepend (L : LocalSystems.integral.{0,u} X) {b x : X}
    (g : Pi1 X b) (p : Path.Homotopic.Quotient b x) (v : Coeff L x) :
    lifted L ((pathClass g).trans p) v = CellularSpec.action L g (lifted L p v) := by
  apply (LocalSystems.transport (X := TopCat.of X) L ((pathClass g).trans p)).injective
  rw [lifted, LinearEquiv.apply_symm_apply]
  have h (w : Coeff L b) :
      LocalSystems.transport (X := TopCat.of X) L ((pathClass g).trans p) w =
      LocalSystems.transport (X := TopCat.of X) L p
        (LocalSystems.transport (X := TopCat.of X) L (pathClass g) w) := by
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (L.map_comp (FundamentalGroupoid.fromPath (pathClass g))
        (FundamentalGroupoid.fromPath p))) w
  rw [h, CellularSpec.action, LinearEquiv.apply_symm_apply, lifted,
    LinearEquiv.apply_symm_apply]

theorem basepoint_independent {F : Type} [TopologicalSpace F] {a b : F}
    (comm : ∀ g h : FundamentalGroup F a, g*h = h*g)
    (p q : Path a b) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath p =
      FundamentalGroup.fundamentalGroupMulEquivOfPath q := by
  ext g
  let P := (Groupoid.isoEquivHom (FundamentalGroupoid.mk a)
    (FundamentalGroupoid.mk b)).symm ⟦p⟧
  let Q := (Groupoid.isoEquivHom (FundamentalGroupoid.mk a)
    (FundamentalGroupoid.mk b)).symm ⟦q⟧
  have h : g.asHom ≫ P.hom ≫ Q.inv = (P.hom ≫ Q.inv) ≫ g.asHom :=
    congrArg (fun k : FundamentalGroup F a => k.asHom) (comm (.of (P.hom ≫ Q.inv)) g)
  change P.inv ≫ g.asHom ≫ P.hom = Q.inv ≫ g.asHom ≫ Q.hom
  simpa using congrArg (fun k => P.inv ≫ k ≫ Q.hom) h

variable [CWStructure X]

omit [∀ x, TopologicalSpace (D x)] in
theorem glue (hi : ∀ x, Function.Injective (inc x)) (n : ℕ)
    (s : ∀ x : skeletonLT X n, D x.val) (hs : Continuous fun x => inc _ (s x))
    (d : ∀ c : Cell X n, ∀ z, D (characteristic X n c z))
    (hd : ∀ c, Continuous fun z => inc _ (d c z))
    (hb : ∀ c z, d c (boundaryInclusion n z) = s (attachingMap n c z)) :
    ∃ t : Section inc n, ∀ x, t.val (oldSkeletonInclusion X n x) = s x := by
  obtain ⟨h,⟨ho,hc⟩,_⟩ := P202.Topology.attachmentPushout n
    (⟨fun x => inc _ (s x),hs⟩ : C(skeletonLT X n,E))
    (fun c => ⟨fun z => inc _ (d c z),hd c⟩)
    (fun c z => congrArg (inc _) (hb c z))
  have hex (x : skeletonLT X (n+1)) : ∃ a : D x.val, inc _ a = h x := by
    obtain ⟨y,rfl⟩ := (CWStructure.attachment_quotient n).surjective x
    rcases y with y | ⟨c,z⟩
    · exact ⟨s y,(ho y).symm⟩
    · exact ⟨d c z,(hc c z).symm⟩
  choose t ht using hex
  exact ⟨⟨t,h.continuous.congr fun x => (ht x).symm⟩,fun x => hi _ ((ht _).trans (ho x))⟩

theorem interval_fill {F : Type} [TopologicalSpace F] [PathConnectedSpace F]
    (f : Sphere 1 → F) :
    ∃ g : C(Disk 1,F), ∀ z, g (boundaryInclusion 1 z) = f z := by
  let a : Sphere 1 := ⟨!₂[(-1 : ℝ)], by simp [EuclideanSpace.norm_eq]⟩
  let b : Sphere 1 := ⟨!₂[(1 : ℝ)], by simp [EuclideanSpace.norm_eq]⟩
  let t : Disk 1 → I := fun z => ⟨(z.val 0 + 1)/2, by
    have h := (PiLp.norm_apply_le z.val 0).trans (mem_closedBall_zero_iff.mp z.property)
    rw [Real.norm_eq_abs, abs_le] at h
    constructor <;> linarith⟩
  have ht : Continuous t := by
    apply Continuous.subtype_mk
    exact (((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).add
      continuous_const).div_const _
  let l := PathConnectedSpace.somePath (f a) (f b)
  refine ⟨⟨fun z => l (t z),l.continuous.comp ht⟩,fun z => ?_⟩
  have hz : |z.val 0| = 1 := by
    have h := mem_sphere_zero_iff_norm.mp z.property
    rw [EuclideanSpace.norm_eq] at h
    simp at h
    rcases h with h|h <;> simp [h]
  have cases : z = a ∨ z = b := by
    rcases le_total (z.val 0) 0 with h|h
    · rw [abs_of_nonpos h] at hz
      left
      apply Subtype.ext
      ext i
      fin_cases i
      simp [a]
      linarith
    · rw [abs_of_nonneg h] at hz
      right
      apply Subtype.ext
      ext i
      fin_cases i
      simpa [b] using hz
  change l (t _) = _
  rcases cases with rfl|rfl
  · have ha : t (boundaryInclusion 1 a) = 0 := by
      apply Subtype.ext
      simp [t,boundaryInclusion,a]
    rw [ha,l.source]
  · have hb : t (boundaryInclusion 1 b) = 1 := by
      apply Subtype.ext
      norm_num [t,boundaryInclusion,b]
    rw [hb,l.target]

theorem section_one (hi : ∀ x, Function.Injective (inc x)) (hs : Simple D)
    (charts : ∀ n (f : C(Disk n,X)), Nonempty (Chart inc f)) :
    Nonempty (Section inc 1) := by
  have empty (x : skeletonLT X 0) : False := by
    obtain ⟨m,h⟩ := Set.mem_iUnion.mp x.property
    obtain ⟨hm,_⟩ := Set.mem_iUnion.mp h
    omega
  let : IsEmpty (skeletonLT X 0) := ⟨empty⟩
  let : IsEmpty (Sphere 0) := ⟨fun z => by
    have h := mem_sphere_zero_iff_norm.mp z.property
    rw [EuclideanSpace.norm_eq] at h
    simp at h⟩
  let T (n : ℕ) (c : Cell X n) := (charts n (characteristic X n c)).some
  let a (x : X) := (hs x).1.nonempty.some
  obtain ⟨s,_⟩ := glue hi 0 (fun x => (empty x).elim) continuous_of_discreteTopology
    (fun c z => ((T 0 c).e z).symm (a _))
    (fun c => (T 0 c).backward (.id _) (.const _ (a _))) (fun _ z => isEmptyElim z)
  have fill (c : Cell X 1) := @interval_fill (D (characteristic X 1 c (center 1))) _
    (hs _).1 (fun z => (T 1 c).e (boundaryInclusion 1 z) (s.val (attachingMap 1 c z)))
  choose g hg using fill
  obtain ⟨t,_⟩ := glue hi 1 s.val s.cont (fun c z => ((T 1 c).e z).symm (g c z))
    (fun c => (T 1 c).backward (.id _) (g c)) (by
      intro c z
      rw [hg,Homeomorph.symm_apply_apply])
  exact ⟨t⟩

theorem extend_iff_fill (hi : ∀ x, Function.Injective (inc x)) (s : Section inc 1)
    (T : ∀ c : Cell X 2, Chart inc (characteristic X 2 c)) :
    extendsToTwo s ↔ ∀ c, ∃ g : C(Disk 2,D (characteristic X 2 c (center 2))),
      ∀ z, g (boundaryInclusion 2 z) = edge s c (T c) z := by
  constructor
  · rintro ⟨t,h⟩ c
    let j := diskToSkeleton X CWStructure.boundary_lands 2 c
    have hj : Continuous j := (characteristic X 2 c).continuous.subtype_mk _
    refine ⟨⟨fun z => (T c).e z (t.val (j z)),(T c).forward (.id _)
      (fun z => t.val (j z)) (t.cont.comp hj)⟩,fun z => ?_⟩
    exact congrArg ((T c).e _) (h (attachingMap 2 c z))
  · intro H
    choose g hg using H
    refine glue hi 2 s.val s.cont (fun c z => ((T c).e z).symm (g c z))
      (fun c => (T c).backward (.id _) (g c)) ?_
    intro c z
    rw [hg]
    exact Homeomorph.symm_apply_apply _ _
open scoped Real

def asCircle (z : Sphere 2) : Circle :=
  ⟨⟨z.val 0,z.val 1⟩, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [← Real.sqrt_sq (norm_nonneg (_ : ℂ)), Complex.sq_norm]
    have h := mem_sphere_zero_iff_norm.mp z.property
    rw [EuclideanSpace.norm_eq] at h
    simpa [Complex.normSq_apply,Fin.sum_univ_two,sq] using h⟩

lemma asCircle_injective : Function.Injective asCircle := by
  intro x y h
  apply Subtype.ext
  ext i
  fin_cases i
  · exact congrArg (fun w : Circle => w.val.re) h
  · exact congrArg (fun w : Circle => w.val.im) h

lemma asCircle_positive (t : I) :
    asCircle (positive t) = AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) t.val := by
  rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,div_one]
  apply Subtype.ext
  rw [Circle.coe_exp]
  exact Complex.ext (Complex.exp_ofReal_mul_I_re _).symm (Complex.exp_ofReal_mul_I_im _).symm

lemma positive_surjective : Function.Surjective positive := by
  intro z
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  have h := AddCircle.coe_image_Icc_eq (1 : ℝ) 0
  rw [zero_add] at h
  obtain ⟨r,hr,he⟩ := h.symm ▸ (Set.mem_univ (e.symm (asCircle z)))
  refine ⟨⟨r,hr⟩,asCircle_injective ?_⟩
  rw [asCircle_positive]
  exact (congrArg e he).trans (e.apply_symm_apply _)

lemma positive_factors {F : Type} (g : I → F) (hg : g 0 = g 1)
    {x y : I} (h : positive x = positive y) : g x = g y := by
  have hc := congrArg asCircle h
  rw [asCircle_positive,asCircle_positive] at hc
  have he := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).injective hc
  have aux (z : I) : ∃ r : I, r.val ∈ Set.Ico 0 (0+(1:ℝ)) ∧
      (r.val : AddCircle (1 : ℝ)) = (z.val : AddCircle (1 : ℝ)) ∧ g r = g z := by
    rcases lt_or_eq_of_le z.property.2 with hz|hz
    · exact ⟨z,⟨z.property.1,by simpa using hz⟩,rfl,rfl⟩
    · have hz' : z = 1 := Subtype.ext hz
      subst z
      exact ⟨0,by simp,by simp [AddCircle.coe_period],hg⟩
  obtain ⟨r,hr,er,gr⟩ := aux x
  obtain ⟨s,hs,es,gs⟩ := aux y
  have eq : r = s := Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico hr hs).mp
    (er.trans (he.trans es.symm)))
  exact gr.symm.trans ((congrArg g eq).trans gs)

lemma positive_continuous : Continuous positive :=
  (around (.id (Sphere 2))).continuous

theorem fill_of_zero {F : Type} [TopologicalSpace F] (f : C(Sphere 2,F))
    (h : cls (around f) = 1) :
    ∃ g : C(Disk 2,F), ∀ z, g (boundaryInclusion 2 z) = f z := by
  have hq : Path.Homotopic.Quotient.mk (around f) =
      Path.Homotopic.Quotient.mk (Path.refl (f (positive 0))) :=
    congrArg FundamentalGroup.toPath h
  obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.mp hq
  let q : C(I × I,I × Sphere 2) :=
    ⟨fun z => (z.1,positive z.2),continuous_fst.prodMk (positive_continuous.comp continuous_snd)⟩
  have sur : Function.Surjective q := by
    rintro ⟨t,z⟩
    obtain ⟨w,rfl⟩ := positive_surjective z
    exact ⟨(t,w),rfl⟩
  have quot := q.continuous.isClosedMap.isQuotientMap q.continuous sur
  have fac : Function.FactorsThrough H q := by
    rintro ⟨t,x⟩ ⟨s,y⟩ eq
    obtain ⟨rfl,he⟩ := Prod.mk.inj eq
    exact positive_factors (fun z => H (t,z)) ((H.source t).trans (H.target t).symm) he
  let K := quot.lift H.toContinuousMap fac
  have hk (t z : I) : K (t,positive z) = H (t,z) :=
    DFunLike.congr_fun (quot.lift_comp H.toContinuousMap fac) (t,z)
  suffices hn : f.Nullhomotopic by
    obtain ⟨g,hg⟩ := P202.Topology.DiskBoundaryFilling.sphere_filling_of_nullhomotopic (positive 0) f hn
    exact ⟨⟨fun z => g ⟨z.val,mem_closedBall_zero_iff.mp z.property⟩,
      g.continuous.comp (continuous_subtype_val.subtype_mk _)⟩,hg⟩
  refine ⟨f (positive 0),⟨⟨K,?_,?_⟩⟩⟩
  · intro z
    obtain ⟨w,rfl⟩ := positive_surjective z
    exact (hk 0 w).trans (H.toHomotopy.apply_zero w)
  · intro z
    obtain ⟨w,rfl⟩ := positive_surjective z
    exact (hk 1 w).trans (H.toHomotopy.apply_one w)

def rad : C(I × Sphere 2,Disk 2) :=
  ⟨fun z => ⟨z.1.val • z.2.val,by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg z.1.property.1,
      mem_sphere_zero_iff_norm.mp z.2.property,mul_one]
    exact z.1.property.2⟩,by fun_prop⟩

lemma rad_zero (z : Sphere 2) : rad (0,z) = center 2 := by
  apply Subtype.ext
  simp [rad,center]

lemma rad_one (z : Sphere 2) : rad (1,z) = boundaryInclusion 2 z := by
  apply Subtype.ext
  simp [rad,boundaryInclusion]

omit [CWStructure X] in
theorem free_invariance (M : Coefficients inc) (x : X) (hc : Continuous (inc x))
    (f g : C(Sphere 2,D x)) (H : C(I × Sphere 2,D x))
    (h0 : ∀ z, H (0,z) = f z) (h1 : ∀ z, H (1,z) = g z) :
    M.identify x _ (cls (around f)) = M.identify x _ (cls (around g)) := by
  let k (t : I) : C(Sphere 2,D x) :=
    ⟨fun z => H (t,z), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have e0 : k 0 = f := ContinuousMap.ext h0
  have e1 : k 1 = g := ContinuousMap.ext h1
  have h := M.move (.const I x) (fun t => k t (positive 0)) (fun t => around (k t))
    (hc.comp (H.continuous.comp (continuous_fst.prodMk (positive_continuous.comp continuous_snd))))
  have hi (w : Coeff M.L x) :
      LocalSystems.transport (X := TopCat.of X) M.L ⟦Path.refl x⟧ w = w :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (M.L.map_id (FundamentalGroupoid.mk x))) w
  have eq : M.identify x _ (cls (around (k 0))) = M.identify x _ (cls (around (k 1))) :=
    (hi _).symm.trans h
  rw [e0,e1] at eq
  exact eq

/-- Evaluate the change of coordinates at every radius, keeping the
original loop fixed in T-coordinates. At radius zero normalization
identifies the two central fibers by the identity. -/
theorem chart_independent (M : Coefficients inc) (hc : ∀ x, Continuous (inc x))
    (s : Section inc 1) (c : Cell X 2) (T U : Chart inc (characteristic X 2 c)) :
    value M s c T = value M s c U := by
  let f := edge s c T
  let H : C(I × Sphere 2,D (characteristic X 2 c (center 2))) :=
    ⟨fun z => U.e (rad z) ((T.e (rad z)).symm (f z.2)),
      U.forward rad _ (T.backward rad (f.comp ⟨Prod.snd,continuous_snd⟩))⟩
  apply congrArg Multiplicative.toAdd
  refine free_invariance M _ (hc _) f (edge s c U) H ?_ ?_
  · intro z
    change U.e (rad (0,z)) ((T.e (rad (0,z))).symm (f z)) = _
    rw [rad_zero,U.normalized]
    exact (T.e _).injective ((Homeomorph.apply_symm_apply _ _).trans (T.normalized _).symm)
  · intro z
    change U.e (rad (1,z)) ((T.e (rad (1,z))).symm (f z)) = _
    rw [rad_one]
    exact congrArg (U.e _) (Homeomorph.symm_apply_apply _ _)

theorem value_zero_iff (M : Coefficients inc) (hc : ∀ x, Continuous (inc x))
    (s : Section inc 1) (c : Cell X 2) (T : Chart inc (characteristic X 2 c)) :
    value M s c T = 0 ↔ ∃ g : C(Disk 2,D (characteristic X 2 c (center 2))),
      ∀ z, g (boundaryInclusion 2 z) = edge s c T z := by
  change M.identify _ _ (cls (around (edge s c T))) = 1 ↔ _
  constructor
  · intro h
    exact fill_of_zero _ ((M.identify _ _).injective (h.trans (map_one _).symm))
  · rintro ⟨g,hg⟩
    rw [← free_invariance M _ (hc _) (.const _ (g (center 2))) (edge s c T)
      (g.comp rad) (fun z => congrArg g (rad_zero z))
      (fun z => (congrArg g (rad_one z)).trans (hg z))]
    exact (M.identify _ _).map_one

theorem result_of_charts (hi : ∀ x, Function.Injective (inc x))
    (hc : ∀ x, Continuous (inc x)) (hs : Simple D)
    (charts : ∀ n (f : C(Disk n,X)), Nonempty (Chart inc f))
    (M : Coefficients inc) : Result inc := by
  refine ⟨charts,section_one hi hs charts,M,fun s => ?_⟩
  let T (c : Cell X 2) := (charts 2 (characteristic X 2 c)).some
  refine ⟨fun c => value M s c (T c),fun c U => chart_independent M hc s c _ U,
    fun _ _ _ _ => lift_prepend _ _ _ _,?_⟩
  rw [extend_iff_fill hi s T]
  exact forall_congr' fun c => value_zero_iff M hc s c (T c)


omit [CWStructure X] in
theorem unit_injective (V : VBundle ℝ X) (m : V.Metric) (x : X) :
    Function.Injective (unitInc V m x) := by
  intro a b h
  exact Subtype.ext (Bundle.TotalSpace.mk_inj.mp (congrArg Subtype.val h))

omit [CWStructure X] in
theorem unit_continuous (V : VBundle ℝ X) (m : V.Metric) (x : X) :
    Continuous (unitInc V m x) :=
  ((FiberBundle.continuous_totalSpaceMk V.F V.E x).comp continuous_subtype_val).subtype_mk _

omit [CWStructure X] in
theorem frame_injective (V : VBundle ℝ X) (m : V.Metric) (k : ℕ) (x : X) :
    Function.Injective (frameInc V m k x) := by
  intro a b h
  exact Subtype.ext (funext fun i => Bundle.TotalSpace.mk_inj.mp
    (congrFun (congrArg Prod.snd h) i))

omit [CWStructure X] in
theorem frame_continuous (V : VBundle ℝ X) (m : V.Metric) (k : ℕ) (x : X) :
    Continuous (frameInc V m k x) :=
  continuous_const.prodMk (continuous_pi fun i =>
    (FiberBundle.continuous_totalSpaceMk V.F V.E x).comp
      ((continuous_apply i).comp continuous_subtype_val))


section Algebra
variable {F G K : Type} [TopologicalSpace F] [TopologicalSpace G] [TopologicalSpace K]
  [PathConnectedSpace F] [PathConnectedSpace G] [PathConnectedSpace K]

def shift (a b : F) := FundamentalGroup.fundamentalGroupMulEquivOfPath
  (PathConnectedSpace.somePath a b)

theorem shift_path {a b : F} (p : Path a b)
    (h : ∀ g k : FundamentalGroup F a, g*k = k*g) :
    shift a b = FundamentalGroup.fundamentalGroupMulEquivOfPath p :=
  basepoint_independent h _ p

theorem shift_id (a : F) (h : ∀ g k : FundamentalGroup F a, g*k = k*g)
    (g : FundamentalGroup F a) : shift a a g = g := by
  rw [shift_path (Path.refl a) h]
  change (Iso.refl _).conj g = g
  exact Iso.refl_conj _

theorem shift_comp {a b c : F} (p : Path a b)
    (h : ∀ g k : FundamentalGroup F a, g*k = k*g) (g : FundamentalGroup F a) :
    shift b c (FundamentalGroup.fundamentalGroupMulEquivOfPath p g) = shift a c g := by
  let q := PathConnectedSpace.somePath b c
  rw [shift_path (p.trans q) h]
  let P := (Groupoid.isoEquivHom (FundamentalGroupoid.mk a)
    (FundamentalGroupoid.mk b)).symm ⟦p⟧
  let Q := (Groupoid.isoEquivHom (FundamentalGroupoid.mk b)
    (FundamentalGroupoid.mk c)).symm ⟦q⟧
  have e : (Groupoid.isoEquivHom (FundamentalGroupoid.mk a)
    (FundamentalGroupoid.mk c)).symm ⟦p.trans q⟧ = P ≪≫ Q := by
    apply Iso.ext
    rfl
  exact (Iso.trans_conj P Q g).symm.trans
    (congrArg (fun i => Iso.conj i g) e.symm)

def induced (a : F) (b : G) (f : C(F,G)) : FundamentalGroup F a →* FundamentalGroup G b :=
  (shift (f a) b).toMonoidHom.comp (FundamentalGroup.map f a)

theorem induced_loop (a : F) (b : G) (f : C(F,G))
    (h : ∀ y : G, ∀ g k : FundamentalGroup G y, g*k = k*g)
    {x : F} (g : FundamentalGroup F x) :
    induced a b f (shift x a g) = shift (f x) b (FundamentalGroup.map f x g) := by
  let p := PathConnectedSpace.somePath x a
  have eq : FundamentalGroup.map f a (shift x a g) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map f.continuous)
        (FundamentalGroup.map f x g) := by
    let P := (Groupoid.isoEquivHom (FundamentalGroupoid.mk x)
      (FundamentalGroupoid.mk a)).symm ⟦p⟧
    have e : (FundamentalGroupoid.map f).mapIso P =
        (Groupoid.isoEquivHom (FundamentalGroupoid.mk (f x))
          (FundamentalGroupoid.mk (f a))).symm ⟦p.map f.continuous⟧ := by
      apply Iso.ext
      rfl
    apply CategoryTheory.End.ext
    exact ((FundamentalGroupoid.map f).map_conj P g).trans
      (congrArg (fun i => (Iso.conj i (FundamentalGroup.map f x g)).asHom) e)
  change shift _ _ (FundamentalGroup.map f a _) = _
  rw [eq]
  exact shift_comp _ (h _) _

theorem free_shift (b : F) (h : ∀ x : F, ∀ g k : FundamentalGroup F x, g*k = k*g)
    (a : I → F) (l : ∀ t, Path (a t) (a t))
    (hl : Continuous fun z : I × I => l z.1 z.2) :
    shift _ b (cls (l 0)) = shift _ b (cls (l 1)) := by
  let p : Path (a 0) (a 1) := ⟨⟨a, (hl.comp (continuous_id.prodMk continuous_const :
    Continuous fun t : I => (t,(0:I)))).congr fun t => (l t).source⟩,rfl,rfl⟩
  let H : ContinuousMap.Homotopy (l 0).toContinuousMap (l 1).toContinuousMap :=
    ⟨⟨fun z => l z.1 z.2,hl⟩,fun _ => rfl,fun _ => rfl⟩
  have eq : ((l 0).trans p).Homotopic (p.trans (l 1)) := by
    have e := Path.Homotopic.map_trans_evalAt H Path.id
    obtain ⟨A⟩ := e
    refine ⟨(A.pathCast (l 0).source.symm (l 1).target.symm).cast ?_ ?_⟩
    all_goals
      ext t
      simp only [Path.cast_coe,Path.trans_apply]
      split <;> simp [H,p,ContinuousMap.Homotopy.evalAt]
    all_goals first | exact (l _).target | exact (l _).source
  let P := (Groupoid.isoEquivHom (FundamentalGroupoid.mk (a 0))
    (FundamentalGroupoid.mk (a 1))).symm ⟦p⟧
  have ep : (cls (l 0)).asHom ≫ P.hom = P.hom ≫ (cls (l 1)).asHom :=
    Path.Homotopic.Quotient.eq.mpr eq
  have hh : FundamentalGroup.fundamentalGroupMulEquivOfPath p (cls (l 0)) = cls (l 1) := by
    apply CategoryTheory.End.ext
    change P.inv ≫ (cls (l 0)).asHom ≫ P.hom = _
    rw [ep,Iso.inv_hom_id_assoc]
  exact (shift_comp (c := b) p (h _) (cls (l 0))).symm.trans (congrArg (shift _ b) hh)
end Algebra

omit [CWStructure X] in
theorem induced_homotopy {F G : Type} [TopologicalSpace F] [TopologicalSpace G]
    [PathConnectedSpace G] (a : F) (b : G)
    (h : ∀ y : G, ∀ g k : FundamentalGroup G y, g*k = k*g)
    (f g : C(F,G)) (H : I → F → G)
    (hc : Continuous fun z : I × F => H z.1 z.2)
    (h0 : ∀ v, H 0 v = f v) (h1 : ∀ v, H 1 v = g v) :
    induced a b f = induced a b g := by
  let k (t : I) : C(F,G) :=
    ⟨H t,hc.comp (continuous_const.prodMk continuous_id)⟩
  have e0 : k 0 = f := ContinuousMap.ext h0
  have e1 : k 1 = g := ContinuousMap.ext h1
  rw [← e0,← e1]
  apply MonoidHom.ext
  rintro ⟨q⟩
  obtain ⟨l,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  exact free_shift b h (fun t => k t a) (fun t => l.map (k t).continuous)
    (hc.comp (continuous_fst.prodMk (l.continuous.comp continuous_snd)))

/-- Continuous endpoint transport, stationary on constant paths.
Composition up to homotopy is proved by moving the cut along the path. -/
structure Travel (inc : ∀ x, D x → E) where
  go : ∀ {x y : X}, Path x y → D x ≃ₜ D y
  fixed : ∀ x v, go (Path.refl x) v = v
  read : ∀ (x : X) {Z : Type} [TopologicalSpace Z] (v : Z → D x),
    Continuous (fun z => inc x (v z)) → Continuous v
  write : ∀ x, Continuous (inc x)
  forward : ∀ {Z : Type} [TopologicalSpace Z] {a b : Z → X} (p : ∀ z, Path (a z) (b z))
    (v : ∀ z, D (a z)), Continuous (fun z : Z × I => p z.1 z.2) →
    Continuous (fun z => inc _ (v z)) → Continuous (fun z => inc _ (go (p z) (v z)))
  backward : ∀ {Z : Type} [TopologicalSpace Z] {a b : Z → X} (p : ∀ z, Path (a z) (b z))
    (v : ∀ z, D (b z)), Continuous (fun z : Z × I => p z.1 z.2) →
    Continuous (fun z => inc _ (v z)) → Continuous (fun z => inc _ ((go (p z)).symm (v z)))

namespace Travel
variable (T : Travel inc)
omit [CWStructure X]
variable [∀ x, PathConnectedSpace (D x)] (a : ∀ x, D x)
  (ab : ∀ x (v : D x), ∀ g h : FundamentalGroup (D x) v, g*h = h*g)

def along {x y : X} (p : Path x y) : C(D x,D y) := ⟨T.go p,(T.go p).continuous⟩

def push {x y : X} (p : Path x y) :=
  induced (a x) (a y) (T.along p)

include ab in
theorem push_hom {x y : X} {p q : Path x y} (h : p.Homotopic q) :
    T.push a p = T.push a q := by
  obtain ⟨H⟩ := h
  let r (t : I) : Path x y := ⟨⟨fun s => H (t,s),H.continuous.comp
    (continuous_const.prodMk continuous_id)⟩,H.source t,H.target t⟩
  have e0 : r 0 = p := Path.ext (funext (H.toHomotopy.apply_zero))
  have e1 : r 1 = q := Path.ext (funext (H.toHomotopy.apply_one))
  refine induced_homotopy _ _ (ab _) _ _ (fun t v => T.go (r t) v) ?_
    (fun v => by rw [e0]; rfl) (fun v => by rw [e1]; rfl)
  exact T.read _ _ (T.forward (fun z : I × D x => r z.1) Prod.snd
    (H.continuous.comp (continuous_fst.fst.prodMk continuous_snd))
    ((T.write _).comp continuous_snd))

include ab in
theorem push_id (x : X) (g : FundamentalGroup (D x) (a x)) :
    T.push a (Path.refl x) g = g := by
  have e : (T.along (Path.refl x)) = .id _ := ContinuousMap.ext (T.fixed x)
  unfold push
  rw [e]
  change shift (a x) (a x) (FundamentalGroup.map (.id _) _ g) = g
  rw [shift_id _ (ab _ _)]
  rcases g with ⟨q⟩
  obtain ⟨l,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  rfl

omit [∀ x, PathConnectedSpace (D x)] in
theorem cont_pair {x z : X} {p : I → X} (A : ∀ t, Path x (p t)) (B : ∀ t, Path (p t) z)
    (ha : Continuous fun w : I × I => A w.1 w.2)
    (hb : Continuous fun w : I × I => B w.1 w.2) :
    Continuous fun w : I × D x => T.go (B w.1) (T.go (A w.1) w.2) := by
  have h := T.forward (fun w : I × D x => A w.1) Prod.snd
    (ha.comp (continuous_fst.fst.prodMk continuous_snd)) ((T.write _).comp continuous_snd)
  exact T.read z _ (T.forward (a := fun w : I × D x => p w.1) (b := fun _ => z)
    (fun w => B w.1) (fun w => T.go (A w.1) w.2)
    (hb.comp (continuous_fst.fst.prodMk continuous_snd)) h)

set_option maxHeartbeats 480000 in
include ab in
theorem push_comp_aux (p : C(I,X)) {z : X} (q : Path (p 1) z) :
    let r : Path (p 0) (p 1) := ⟨p,rfl,rfl⟩
    T.push a (r.trans q) = (T.push a q).comp (T.push a r) := by
  let r : Path (p 0) (p 1) := ⟨p,rfl,rfl⟩
  let A (t : I) : Path (p 0) (p t) := r.subpath 0 t
  let B (t : I) : Path (p t) z := (r.subpath t 1).trans q
  have a0 : A 0 = Path.refl (p 0) := r.subpath_self _
  have a1 : A 1 = r := r.subpath_zero_one
  have b0 : B 0 = r.trans q := congrArg (fun w => Path.trans w q) a1
  have b1 : (B 1).Homotopic q := by
    unfold B
    rw [Path.subpath_self]
    exact Path.Homotopic.refl_trans q
  have eq : T.push a (r.trans q) =
      induced (a (p 0)) (a z) ((T.along (B 1)).comp (T.along r)) := by
    refine induced_homotopy _ _ (ab _) _ _ (fun t v => T.go (B t) (T.go (A t) v)) ?_
      (fun v => by rw [a0,T.fixed,b0];rfl) (fun v => by rw [a1];rfl)
    have ha : Continuous (fun z : I × I => A z.1 z.2) :=
      r.subpath_continuous_family.comp (continuous_const.prodMk continuous_id)
    have hb : Continuous (fun z : I × I => B z.1 z.2) :=
      Path.trans_continuous_family (fun t => r.subpath t 1)
        (r.subpath_continuous_family.comp
          (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
        (fun _ => q) (q.continuous.comp continuous_snd)
    exact T.cont_pair A B ha hb
  change T.push a (r.trans q) = _
  rw [eq,← T.push_hom a ab b1]
  apply MonoidHom.ext
  rintro ⟨g⟩
  obtain ⟨l,rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  exact (induced_loop (a (p 1)) (a z) (T.along (B 1)) (ab _)
    (FundamentalGroup.map (T.along r) _ (cls l))).symm

include ab in
theorem push_comp {x y z : X} (p : Path x y) (q : Path y z) :
    T.push a (p.trans q) = (T.push a q).comp (T.push a p) := by
  rcases p with ⟨p,rfl,rfl⟩
  exact T.push_comp_aux a ab p q

include ab in
theorem push_family (p : C(I,X)) (v : ∀ t, D (p t)) (l : ∀ t, Path (v t) (v t))
    (hc : Continuous fun z : I × I => inc _ (l z.1 z.2)) :
    T.push a (⟨p,rfl,rfl⟩ : Path (p 0) (p 1)) (shift _ _ (cls (l 0))) =
      shift _ (a (p 1)) (cls (l 1)) := by
  let r : Path (p 0) (p 1) := ⟨p,rfl,rfl⟩
  let q (t : I) : Path (p t) (p 1) := r.subpath t 1
  have hq : Continuous (fun z : I × I => q z.1 z.2) :=
    r.subpath_continuous_family.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have h := free_shift (a (p 1)) (ab _) (fun t => T.go (q t) (v t))
    (fun t => (l t).map (T.go (q t)).continuous)
    (T.read _ _ (T.forward (fun z : I × I => q z.1) (fun z => l z.1 z.2)
      (hq.comp (continuous_fst.fst.prodMk continuous_snd)) hc))
  have e0 : q 0 = r := r.subpath_zero_one
  have e1 : q 1 = Path.refl (p 1) := r.subpath_self _
  unfold push
  rw [induced_loop _ _ _ (ab _)]
  refine Eq.trans ?_ (h.trans ?_)
  · rw [e0]
    rfl
  · rw [e1]
    have e : T.along (Path.refl (p 1)) = .id _ := ContinuousMap.ext (T.fixed _)
    change shift _ _ (FundamentalGroup.map (T.along (Path.refl (p 1))) _ (cls (l 1))) = _
    rw [e]
    rfl


abbrev abelian (x : X) : CommGroup (FundamentalGroup (D x) (a x)) :=
  { (inferInstance : Group (FundamentalGroup (D x) (a x))) with mul_comm := ab x (a x) }

def pushQ {x y : X} (q : Path.Homotopic.Quotient x y) :
    FundamentalGroup (D x) (a x) →* FundamentalGroup (D y) (a y) :=
  Quotient.lift (T.push a) (fun _ _ h => T.push_hom a ab h) q

def system : LocalSystems.integral.{0,u} X := by
  letI : ∀ x, CommGroup (FundamentalGroup (D x) (a x)) := abelian a ab
  exact {
    obj := fun x => ModuleCat.of ℤ (Additive (FundamentalGroup (D x.as) (a x.as)))
    map := fun p => ModuleCat.ofHom (MonoidHom.toAdditive (T.pushQ a ab p)).toIntLinearMap
    map_id := by
      intro x
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro g
      exact congrArg Additive.ofMul (T.push_id a ab x.as g.toMul)
    map_comp := by
      intro x y z p q
      obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
      obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro g
      exact congrArg Additive.ofMul (DFunLike.congr_fun (T.push_comp a ab p q) g.toMul) }

def coefficients : Coefficients inc where
  L := T.system a ab
  identify x v := {
    toFun := fun g => Multiplicative.ofAdd (Additive.ofMul (shift v (a x) g))
    invFun := fun g => (shift v (a x)).symm g.toAdd.toMul
    left_inv := fun g => (shift v (a x)).symm_apply_apply g
    right_inv := fun g => (shift v (a x)).apply_symm_apply g.toAdd.toMul
    map_mul' := fun g h => map_mul (shift v (a x)) g h }
  change := fun x {_ _} p g => shift_comp p (ab x _) g
  move := fun p v l hc => T.push_family a ab p v l hc

end Travel

def radial {n : ℕ} (z : Disk n) : Path (center n) z where
  toFun t := ⟨t.val • z.val,by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans
      (mem_closedBall_zero_iff.mp z.property)⟩
  continuous_toFun := by fun_prop
  source' := by apply Subtype.ext; simp [center]
  target' := by apply Subtype.ext; simp

def Travel.chart (T : Travel inc) {n : ℕ} (f : C(Disk n,X)) : Chart inc f where
  e z := (T.go ((radial z).map f.continuous)).symm
  normalized := by
    intro a
    have h : (radial (center n)).map f.continuous = Path.refl (f (center n)) := by
      ext t
      simp [radial,center]
    rw [h]
    exact (T.go _).injective ((Homeomorph.apply_symm_apply _ _).trans (T.fixed _ _).symm)
  forward := by
    intro Z _ z v hv
    refine T.read _ _ (T.backward (fun t => (radial (z t)).map f.continuous) v ?_ hv)
    exact f.continuous.comp ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp (z.continuous.comp continuous_fst)) |>.subtype_mk _)
  backward := by
    intro Z _ z v
    refine T.forward (fun t => (radial (z t)).map f.continuous) v ?_
      ((T.write _).comp v.continuous)
    exact f.continuous.comp ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp (z.continuous.comp continuous_fst)) |>.subtype_mk _)

theorem Travel.result (T : Travel inc) (hi : ∀ x, Function.Injective (inc x))
    (hs : Simple D) : Result inc := by
  let : ∀ x, PathConnectedSpace (D x) := fun x => (hs x).1
  exact result_of_charts hi T.write hs (fun _ f => ⟨T.chart f⟩)
    (T.coefficients (fun x => (hs x).1.nonempty.some) (fun x => (hs x).2))

open private assemble from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGridTransport
open Grid

def emptyOp (D : X → Type) (a : PEmpty.{u+1}) (x : X) (_ _ : D x) : D x := a.elim

def evaluation (X : Type u) [TopologicalSpace X] : C(C(I,X) × I,X) :=
  ⟨fun z => z.1 z.2, continuous_fst.eval continuous_snd⟩

abbrev Moving (inc : ∀ x, D x → E) := Transport (evaluation X) inc (emptyOp D)

omit [CWStructure X] in
def route (T : Moving inc) {x y : X} (p : Path x y) : D x ≃ₜ D y := by
  rcases p with ⟨p,rfl,rfl⟩
  exact T.move p 0 1

omit [CWStructure X] in
theorem route_cont (T : Moving inc) {Z : Type} [TopologicalSpace Z] {a b : Z → X}
    (p : ∀ z, Path (a z) (b z)) (v : ∀ z, D (a z))
    (hp : Continuous fun z : Z × I => p z.1 z.2)
    (hv : Continuous fun z => inc _ (v z)) :
    Continuous fun z => inc _ (route T (p z) (v z)) := by
  let e : ULift.{u} Z ≃ₜ Z := Homeomorph.ulift
  let f (z : ULift.{u} Z) := (p (e z)).toContinuousMap
  have hf : Continuous f :=
    (ContinuousMap.curry (⟨fun z => p z.1 z.2,hp⟩ : C(Z × I,X))).continuous.comp e.continuous
  have aux {x y : X} (q : Path x y) (w : D x) :
      ∃ r : D (q 0), inc _ r = inc _ w ∧
        inc _ (T.move q.toContinuousMap 0 1 r) = inc _ (route T q w) := by
    rcases q with ⟨q,rfl,rfl⟩
    exact ⟨w,rfl,rfl⟩
  choose r hr he using fun z => aux (p (e z)) (v (e z))
  have hc := T.joint f (fun _ => 0) (fun _ => 1) r hf continuous_const continuous_const
    ((hv.comp e.continuous).congr fun z => (hr z).symm)
  exact (hc.comp e.symm.continuous).congr fun z => he (e.symm z)

omit [CWStructure X] in
theorem route_cont_inv (T : Moving inc) {Z : Type} [TopologicalSpace Z] {a b : Z → X}
    (p : ∀ z, Path (a z) (b z)) (v : ∀ z, D (b z))
    (hp : Continuous fun z : Z × I => p z.1 z.2)
    (hv : Continuous fun z => inc _ (v z)) :
    Continuous fun z => inc _ ((route T (p z)).symm (v z)) := by
  let e : ULift.{u} Z ≃ₜ Z := Homeomorph.ulift
  let f (z : ULift.{u} Z) := (p (e z)).toContinuousMap
  have hf : Continuous f :=
    (ContinuousMap.curry (⟨fun z => p z.1 z.2,hp⟩ : C(Z × I,X))).continuous.comp e.continuous
  have aux {x y : X} (q : Path x y) (w : D y) :
      ∃ r : D (q 1), inc _ r = inc _ w ∧
        inc _ (T.move q.toContinuousMap 1 0 r) = inc _ ((route T q).symm w) := by
    rcases q with ⟨q,rfl,rfl⟩
    refine ⟨w,rfl,?_⟩
    change inc _ (T.move q 1 0 w) = inc _ ((T.move q 0 1).symm w)
    rw [T.reverse]
  choose r hr he using fun z => aux (p (e z)) (v (e z))
  have hc := T.joint f (fun _ => 1) (fun _ => 0) r hf continuous_const continuous_const
    ((hv.comp e.continuous).congr fun z => (hr z).symm)
  exact (hc.comp e.symm.continuous).congr fun z => he (e.symm z)

theorem from_atlas (hi : ∀ x, Function.Injective (inc x)) (hc : ∀ x, Continuous (inc x))
    (hr : ∀ (x : X) {Z : Type} [TopologicalSpace Z] (v : Z → D x),
      Continuous (fun z => inc x (v z)) → Continuous v)
    (hs : Simple D) {F : Type} [TopologicalSpace F]
    (c : X → Coordinates inc (emptyOp D) F)
    (ho : ∀ x, IsOpen (c x).U) (hx : ∀ x, x ∈ (c x).U) : Result inc := by
  let _ := CWParacompact.base X
  have h : Nonempty (Moving inc) := by
    apply Covering.glue (Cvr := fun S => ∃ x, S ⊆ (c x).U)
    · exact ⟨X,fun x => (c x).U,paracompactNumerable _ ho (fun x => ⟨x,hx x⟩),
        fun x _ h => ⟨x,h⟩⟩
    · intro Z _ K grid
      refine assemble.{u,0,0} K grid ?_
      rintro S ⟨x,h⟩
      exact ⟨F,inferInstance,c x,h⟩
  obtain ⟨T⟩ := h
  exact Travel.result ⟨route T,fun x v => hi x
    (T.stationary (Path.refl x).toContinuousMap (fun _ _ => rfl) 0 1 v),
    hr,hc,route_cont T,route_cont_inv T⟩ hi hs


namespace Ortho
abbrev R (n : ℕ) := Fin n → ℝ
variable {Y : Type u} [TopologicalSpace Y] {n : ℕ}

/-- A continuously varying positive definite real form in one linear chart. -/
structure Form (Y : Type u) [TopologicalSpace Y] (n : ℕ) where
  b : Y → R n → R n →ₗ[ℝ] ℝ
  sym : ∀ y v w, b y v w = b y w v
  pos : ∀ y v, v ≠ 0 → 0 < b y v v
  cont : ∀ {Z : Type u} [TopologicalSpace Z] (y : Z → Y) (v w : Z → R n),
    Continuous y → Continuous v → Continuous w → Continuous fun z => b (y z) (v z) (w z)

variable (B : Form Y n)

/-- Continuous Gram–Schmidt in standard coordinates. The triangular
support condition ensures the next residual has coordinate one at its
own index, so every normalization has a positive denominator. -/
theorem partial_basis (m : ℕ) (hm : m ≤ n) :
    ∃ v : Fin n → Y → R n, (∀ i, Continuous (v i)) ∧
      (∀ i : Fin n, i.val < m → ∀ j : Fin n, i.val < j.val → ∀ y, v i y j = 0) ∧
      ∀ i : Fin n, i.val < m → ∀ j : Fin n, j.val < m → ∀ y,
        B.b y (v i y) (v j y) = if i = j then 1 else 0 := by
  induction m with
  | zero => exact ⟨fun _ _ => 0,fun _ => continuous_const,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨v,hv,tri,orth⟩ := ih (by omega)
    let k : Fin n := ⟨m,hm⟩
    let e : R n := Pi.single k 1
    let S : Finset (Fin n) := Finset.univ.filter (fun i => i.val < m)
    have mem (i : Fin n) : i ∈ S ↔ i.val < m := by simp [S]
    let w (y : Y) := e - ∑ i ∈ S, B.b y (v i y) e • v i y
    have hw : Continuous w := continuous_const.sub (continuous_finsetSum _ fun i _ =>
      (B.cont id (v i) (fun _ => e) continuous_id (hv i) continuous_const).smul (hv i))
    have val (y : Y) (j : Fin n) (hj : m ≤ j.val) : w y j = e j := by
      unfold w
      rw [Pi.sub_apply,Finset.sum_apply,sub_eq_self]
      exact Finset.sum_eq_zero fun i hi => by
        rw [Pi.smul_apply,tri i ((mem i).mp hi) j (lt_of_lt_of_le ((mem i).mp hi) hj),smul_zero]
    have pos (y : Y) : 0 < B.b y (w y) (w y) := by
      apply B.pos
      intro h
      have he := val y k le_rfl
      simp [h,e] at he
    have perp (i : Fin n) (hi : i.val < m) (y : Y) : B.b y (v i y) (w y) = 0 := by
      unfold w
      rw [map_sub,map_sum,Finset.sum_eq_single_of_mem i ((mem i).mpr hi)]
      · rw [map_smul,orth i hi i hi,ite_eq_left rfl,smul_eq_mul,mul_one,sub_self]
      · intro j hj hji
        rw [map_smul,orth i hi j ((mem j).mp hj),ite_eq_right (Ne.symm hji),smul_zero]
    let u (y : Y) := (Real.sqrt (B.b y (w y) (w y)))⁻¹ • w y
    have hu : Continuous u :=
      ((B.cont id w w continuous_id hw hw).sqrt.inv₀
        (fun y => (Real.sqrt_pos.mpr (pos y)).ne')).smul hw
    have unit (y : Y) : B.b y (u y) (u y) = 1 := by
      unfold u
      rw [map_smul,B.sym y (_ • w y) (w y),map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,inv_pow,
        Real.sq_sqrt (pos y).le,inv_mul_cancel₀ (pos y).ne']
    let v' (i : Fin n) := if i = k then u else v i
    have old (i : Fin n) (hi : i ≠ k) : i.val < m+1 → i.val < m := by
      have h : i.val ≠ m := fun h => hi (Fin.ext h)
      omega
    refine ⟨v',fun i => by unfold v'; split; exact hu; exact hv _,?_,?_⟩
    · intro i hi j hj y
      by_cases h : i = k
      · subst i
        change m < j.val at hj
        simp only [v',ite_eq_left rfl,u,Pi.smul_apply,val y j hj.le]
        rw [show e j = 0 from Pi.single_eq_of_ne (show j ≠ k from
          fun he => hj.ne (congrArg Fin.val he.symm)) _,smul_zero]
      · simpa [v',h] using tri i (old i h hi) j hj y
    · intro i hi j hj y
      by_cases h : i = k
      · subst i
        by_cases h' : j = k
        · subst j
          simpa [v'] using unit y
        · simp only [v',ite_eq_left rfl,ite_eq_right h',ite_eq_right (Ne.symm h')]
          rw [B.sym]
          unfold u
          rw [map_smul,perp j (old j h' hj),smul_zero]
      · by_cases h' : j = k
        · subst j
          simp only [v',ite_eq_right h,ite_eq_left rfl]
          unfold u
          rw [map_smul,perp i (old i h hi),smul_zero]
        · simpa only [v',ite_eq_right h,ite_eq_right h'] using orth i (old i h hi) j (old j h' hj) y

structure Basis (B : Form Y n) where
  v : Fin n → Y → R n
  cont : ∀ i, Continuous (v i)
  orth : ∀ i j y, B.b y (v i y) (v j y) = if i = j then 1 else 0

def basis : Basis B := by
  let h := partial_basis B n le_rfl
  exact ⟨h.choose,h.choose_spec.1,fun i j => h.choose_spec.2.2 i i.isLt j j.isLt⟩

variable {B} (A : Basis B)
def Basis.coords (y : Y) : R n →ₗ[ℝ] R n :=
  LinearMap.pi fun i => B.b y (A.v i y)

def Basis.expand (y : Y) (w : R n) := ∑ i, w i • A.v i y

lemma Basis.left (y : Y) (w : R n) : A.coords y (A.expand y w) = w := by
  ext i
  change B.b y (A.v i y) (∑ j, w j • A.v j y) = w i
  simp [map_sum,map_smul,A.orth]

lemma Basis.bij (y : Y) : Function.Bijective (A.coords y) := by
  have sur : Function.Surjective (A.coords y) := fun w => ⟨_,A.left y w⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr sur,sur⟩

def Basis.e (y : Y) : R n ≃ₜ R n :=
  (LinearEquiv.ofBijective (A.coords y) (A.bij y)).toContinuousLinearEquiv.toHomeomorph

lemma Basis.inverse (y : Y) (w : R n) : (A.e y).symm w = A.expand y w :=
  (A.e y).injective ((Homeomorph.apply_symm_apply _ _).trans (A.left y w).symm)

def dot (v w : R n) := ∑ i, v i * w i
lemma Basis.isometry (y : Y) (v w : R n) : B.b y v w = dot (A.e y v) (A.e y w) := by
  have hw : A.expand y (A.e y w) = w := (A.bij y).1 (A.left y _)
  calc
    _ = B.b y v (A.expand y (A.e y w)) := congrArg (B.b y v) hw.symm
    _ = _ := by
      unfold expand dot
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,smul_eq_mul,mul_comm,B.sym]
      rfl
end Ortho

namespace Ortho
variable (V : VBundle ℝ X) (m : V.Metric)

structure Local (x : X) where
  U : Set X
  ho : IsOpen U
  mem : x ∈ U
  e : ∀ y, y ∈ U → V.E y ≃ₜ R V.rank
  metric : ∀ y h v w, m.inner y v w = dot (e y h v) (e y h w)
  read : ∀ {Z : Type u} [TopologicalSpace Z] (f : Z → X) (h : ∀ z, f z ∈ U)
    (v : ∀ z, V.E (f z)), Continuous (fun z => (⟨f z,v z⟩ : V.Total)) →
      Continuous (fun z => e _ (h z) (v z))
  write : ∀ {Z : Type u} [TopologicalSpace Z] (f : Z → X) (h : ∀ z, f z ∈ U)
    (v : Z → R V.rank), Continuous f → Continuous v →
      Continuous (fun z => (⟨f z,(e _ (h z)).symm (v z)⟩ : V.Total))

variable (c : Bundle.Trivialization V.F (Bundle.TotalSpace.proj : V.Total → X))
  [c.IsLinear ℝ]

def lin (y : c.baseSet) : V.E y.val ≃L[ℝ] R V.rank :=
  (c.continuousLinearEquivAt ℝ y.val y.property).trans V.standard

omit [CWStructure X] in
lemma lin_write {Z : Type u} [TopologicalSpace Z] (f : Z → c.baseSet)
    (v : Z → R V.rank) (hf : Continuous f) (hv : Continuous v) :
    Continuous (fun z => (⟨(f z).val,(lin V c (f z)).symm (v z)⟩ : V.Total)) :=
  c.continuousOn_symm.comp_continuous ((continuous_subtype_val.comp hf).prodMk
    (V.standard.symm.continuous.comp hv)) (fun z => ⟨(f z).property,Set.mem_univ _⟩)

def form : Form c.baseSet V.rank where
  b y v := {
    toFun w := m.inner y.val ((lin V c y).symm v) ((lin V c y).symm w)
    map_add' := by intro x z; rw [map_add,m.add]
    map_smul' := by intro r x; rw [map_smul,m.smul]; rfl }
  sym y v w := by
    simpa using m.symm y.val ((lin V c y).symm v) ((lin V c y).symm w)
  pos y v hv := m.pos _ _ (fun h => hv ((lin V c y).symm.injective (h.trans (map_zero _).symm)))
  cont := by
    intro Z _ y v w hy hv hw
    refine m.continuous.comp (f := fun z => (⟨(y z).val,
      (lin V c (y z)).symm (v z),(lin V c (y z)).symm (w z)⟩ : (V.sum V).Total)) ?_
    exact (FiberBundle.Prod.isInducing_diag V.F V.E V.F V.E).continuous_iff.mpr
      ((lin_write V c y v hy hv).prodMk (lin_write V c y w hy hw))

def coordinates (x : X) (hx : x ∈ c.baseSet) : Local V m x := by
  let A := basis (form V m c)
  refine ⟨c.baseSet,c.open_baseSet,hx,fun y h =>
    (lin V c ⟨y,h⟩).toHomeomorph.trans (A.e ⟨y,h⟩),?_,?_,?_⟩
  · intro y h v w
    have eq := A.isometry ⟨y,h⟩ (lin V c ⟨y,h⟩ v) (lin V c ⟨y,h⟩ w)
    change m.inner y ((lin V c ⟨y,h⟩).symm (lin V c ⟨y,h⟩ v))
      ((lin V c ⟨y,h⟩).symm (lin V c ⟨y,h⟩ w)) = _ at eq
    rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply] at eq
    exact eq
  · intro Z _ f h v hv
    let y : Z → c.baseSet := fun z => ⟨f z,h z⟩
    have hy : Continuous y := ((FiberBundle.continuous_proj V.F V.E).comp hv).subtype_mk _
    have hl : Continuous (fun z => lin V c (y z) (v z)) :=
      V.standard.continuous.comp
        (c.continuousOn.comp_continuous hv (fun z => c.mem_source.mpr (h z))).snd
    exact continuous_pi fun i => (form V m c).cont y (fun z => A.v i (y z))
      (fun z => lin V c (y z) (v z)) hy ((A.cont i).comp hy) hl
  · intro Z _ f h v hf hv
    let y : Z → c.baseSet := fun z => ⟨f z,h z⟩
    have hy : Continuous y := hf.subtype_mk _
    apply lin_write V c y (fun z => (A.e (y z)).symm (v z)) hy
    simp only [Basis.inverse,Basis.expand]
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hv).smul ((A.cont i).comp hy)

def atPoint (x : X) : Local V m x :=
  coordinates V m (trivializationAt V.F V.E x) x (FiberBundle.mem_baseSet_trivializationAt _ _ _)

end Ortho

namespace Ortho
variable (V : VBundle ℝ X) (m : V.Metric)

abbrev UnitModel (n : ℕ) := {v : R n // dot v v = 1}
abbrev FrameModel (n k : ℕ) :=
  {v : Fin k → R n // ∀ i j, dot (v i) (v j) = if i = j then 1 else 0}

def sphereChart (x : X) : Coordinates (unitInc V m) (emptyOp _) (UnitModel V.rank) := by
  let c := atPoint V m x
  refine ⟨c.U,fun y h => (c.e y h).subtype ?_,fun a => a.elim,
    fun _ _ a => a.elim,?_,?_⟩
  · intro v
    change m.inner y v v = 1 ↔ _
    rw [c.metric y h]
  · intro Z _ f h v hv
    exact (c.read f h (fun z => (v z).val) (continuous_subtype_val.comp hv)).subtype_mk _
  · intro Z _ f h v hf hv
    exact (c.write f h (fun z => (v z).val) hf
      (continuous_subtype_val.comp hv)).subtype_mk _

def frameChart (k : ℕ) (x : X) :
    Coordinates (frameInc V m k) (emptyOp _) (FrameModel V.rank k) := by
  let c := atPoint V m x
  refine ⟨c.U,fun y h => (Homeomorph.piCongrRight (fun _ : Fin k => c.e y h)).subtype ?_,
    fun a => a.elim,fun _ _ a => a.elim,?_,?_⟩
  · intro v
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    rw [c.metric y h]
    rfl
  · intro Z _ f h v hv
    exact (continuous_pi fun i => c.read f h (fun z => (v z).val i)
      ((continuous_apply i).comp hv.snd)).subtype_mk _
  · intro Z _ f h v hf hv
    exact hf.prodMk (continuous_pi fun i => c.write f h (fun z => (v z).val i)
      hf ((continuous_apply i).comp (continuous_subtype_val.comp hv)))
end Ortho

theorem sphere : sphereType.{u} := by
  intro X _ _ V m hs
  refine from_atlas (unit_injective V m) (unit_continuous V m) ?_ hs
    (Ortho.sphereChart V m) (fun x => (Ortho.atPoint V m x).ho)
    (fun x => (Ortho.atPoint V m x).mem)
  intro x Z _ v hv
  exact continuous_induced_rng.mpr ((FiberBundle.totalSpaceMk_isInducing V.F V.E x).continuous_iff.mpr
    (continuous_subtype_val.comp hv))

theorem frames : framesType.{u} := by
  intro X _ _ V m k hs
  refine from_atlas (frame_injective V m k) (frame_continuous V m k) ?_ hs
    (Ortho.frameChart V m k) (fun x => (Ortho.atPoint V m x).ho)
    (fun x => (Ortho.atPoint V m x).mem)
  intro x Z _ v hv
  apply continuous_induced_rng.mpr
  exact continuous_pi fun i => (FiberBundle.totalSpaceMk_isInducing V.F V.E x).continuous_iff.mpr
    ((continuous_apply i).comp hv.snd)

end JointTopology.Bundles.Loop
