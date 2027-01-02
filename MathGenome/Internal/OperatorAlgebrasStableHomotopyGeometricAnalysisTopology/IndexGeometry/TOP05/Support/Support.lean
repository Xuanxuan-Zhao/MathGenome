import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Support
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProductOperator

noncomputable section
namespace IndexGeometry.TOP05.Support
open SupportSpec RelativeKSpec GluingSpec BundleKSpec ProductSpec
open scoped OnePoint unitInterval Topology
open Topology Gluing ProductOperator BundleGroup
open JointGeometry.Spectra.Specs
universe u
set_option maxHeartbeats 800000

abbrev atInfinity := @SupportSpec.atInfinity.{u}

theorem productSupport : productSupportType.{u} := by
  intro X Y Z _ _ _ E F G H d k f g S T h l r
  refine ⟨_,h,Set.Subset.rfl,fun z hz => invertible d k _ ?_⟩
  by_cases hs : z ∈ S
  · exact Or.inr (r z fun ht => hz ⟨hs,ht⟩)
  exact Or.inl (l z hs)

theorem homotopy : SupportSpec.homotopyType.{u} := by
  intro Y _ _ _ K _ a E F _ _ z w hz hw
  apply Subtype.ext
  rw [hz,hw]
  exact congrArg₂ (· - ·) (ends E (ContinuousMap.id _)) (ends F (ContinuousMap.id _))

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

lemma collapseOpen [T2Space X] (j : Y → X) (hj : IsOpenEmbedding j) :
    ∃ c : C(X,OnePoint Y), (∀ y, c (j y) = ↑y) ∧ (∀ x, x ∉ Set.range j → c x = ∞) := by
  classical
  let c : X → OnePoint Y := fun x => if h : x ∈ Set.range j then ↑h.choose else ∞
  have onJ (y : Y) : c (j y) = ↑y := by
    have h := Set.mem_range_self (f := j) y
    unfold c
    rw [dite_eq_left h, hj.injective h.choose_spec]
  have off (x : X) (h : x ∉ Set.range j) : c x = ∞ := dite_eq_right h
  refine ⟨⟨c,continuous_def.mpr ?_⟩,onJ,off⟩
  intro s hs
  have eq (t : Set (OnePoint Y)) (ht : ∞ ∉ t) :
      c ⁻¹' t = j '' (((↑) : Y → OnePoint Y) ⁻¹' t) := by
    ext x
    by_cases h : x ∈ Set.range j
    · obtain ⟨y,rfl⟩ := h
      rw [Set.mem_preimage,onJ,hj.injective.mem_set_image]
      rfl
    · exact iff_of_false (fun k => ht (off x h ▸ (show c x ∈ t from k)))
        (fun ⟨y,_,e⟩ => h ⟨y,e⟩)
  by_cases h : ∞ ∈ s
  · rw [← isClosed_compl_iff,← Set.preimage_compl,eq _ (by simpa)]
    exact (((OnePoint.isClosed_iff_of_notMem (by simpa using h : ∞ ∉ sᶜ)).mp
      hs.isClosed_compl).2.image hj.continuous).isClosed
  rw [eq _ h]
  exact hj.isOpenMap _ (hs.preimage OnePoint.continuous_coe)

section Reduced
variable [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y]

lemma rankPull (f : C(X,Y)) (p : K0 Y →+ K0 X) (hp : Pulls f p) (x : X) (z : K0 Y) :
    rankAt ℂ x (p z) = rankAt ℂ (f x) z := by
  obtain ⟨E,r,rfl⟩ := normal z
  rw [map_sub,hp,hp,map_sub,map_sub,rankBundle,rankBundle,rankBundle,rankBundle]
  rfl

abbrev ker (x : X) := ↥(evaluation ℂ x).ker

def restrict (f : C(X,Y)) (p : K0 Y →+ K0 X) (hp : Pulls f p)
    (x : X) (y : Y) (h : f x = y) : ker y →+ ker x where
  toFun z := ⟨p z.val,by
    change rankAt ℂ x (p z.val) • ofBundle (.trivial ℂ Unit 1) = 0
    rw [rankPull f p hp,h]
    exact z.property⟩
  map_zero' := Subtype.ext (map_zero p)
  map_add' a b := Subtype.ext (map_add p a.val b.val)

lemma roundtrip (f : C(X,Y)) (g : C(Y,X)) (p : K0 Y →+ K0 X) (q : K0 X →+ K0 Y)
    (hp : Pulls f p) (hq : Pulls g q) (h : ∀ x, g (f x) = x) (a : K0 X) :
    p (q a) = a := by
  have c := composition f g p q hp hq
  rw [show g.comp f = ContinuousMap.id X from ContinuousMap.ext h] at c
  exact DFunLike.congr_fun ((pull _).unique c identity) a
end Reduced

theorem extension : extensionType.{u} := by
  intro Y Z _ _ _ _ _ _ j hj
  obtain ⟨c,h,k⟩ := collapseOpen _ (OnePoint.isOpenEmbedding_coe.comp hj)
  obtain ⟨p,hp,_⟩ := pull c
  exact ⟨c,p,restrict c p hp ∞ ∞ (k _ (by simp [Function.comp_def])),h,k,hp,fun _ => rfl⟩

def Factors (c : C(X,OnePoint Y)) (B : BasedSpace.{u}) (q : C(X,B)) : Prop :=
  (∃ d : C(B,OnePoint Y), d B.point = ∞ ∧ ∀ x, d (q x) = c x) ∧
  ∀ b : B, b = B.point ∨ ∃ x, q x = b

lemma castFactors (c : C(X,OnePoint Y)) {B D : BasedSpace.{u}} (e : B = D) (q : C(X,D))
    (h : Factors c D q) :
    Factors c B (Eq.mpr (congrArg (fun R : BasedSpace.{u} => C(X,R)) e) q) := by
  subst D
  exact h

lemma factors {A : Set X} (h : IsClosed A) (c : C(X,OnePoint Y)) (k : ∀ x ∈ A, c x = ∞) :
    Factors c (pairSpace A h) (collapse A h) := by
  classical
  unfold collapse
  by_cases ha : A.Nonempty
  · simp only [ha,dite_eq_left]
    apply castFactors c (B := pairSpace A h)
      (D := based (Quot (collapseRel (· ∈ A))) (Quot.mk _ ha.choose))
      (by unfold pairSpace; rw [dite_eq_left ha]) ⟨Quot.mk _,continuous_quot_mk⟩
    have l : ∀ a b, collapseRel (· ∈ A) a b → c a = c b :=
      fun a b hab => (k a hab.1).trans (k b hab.2).symm
    refine ⟨⟨⟨Quot.lift c l,continuous_quot_lift _ c.continuous⟩,k _ ha.choose_spec,
      fun _ => rfl⟩,?_⟩
    rintro ⟨x⟩
    exact Or.inr ⟨x,rfl⟩
  · simp only [ha]
    apply castFactors c (B := pairSpace A h) (D := Spaces.plus (TopCat.of X))
      (by unfold pairSpace; rw [dite_eq_right ha]) ⟨Sum.inl,continuous_inl⟩
    refine ⟨⟨⟨Sum.elim c (fun _ => ∞),continuous_sum_dom.mpr ⟨c.continuous,continuous_const⟩⟩,
      rfl,fun _ => rfl⟩,?_⟩
    rintro (x|⟨⟩)
    · exact Or.inr ⟨x,rfl⟩
    exact Or.inl rfl

lemma pairHomeo [T2Space X] [CompactSpace X] [T2Space Y] [LocallyCompactSpace Y]
    {A : Set X} (h : IsClosed A) (j : Y → X) (hj : IsOpenEmbedding j) (r : Set.range j = Aᶜ) :
    ∃ d : (pairSpace A h) ≃ₜ OnePoint Y,
      d (pairSpace A h).point = ∞ ∧ ∀ y, d (collapse A h (j y)) = ↑y := by
  let := compactPair h
  obtain ⟨c,l,k⟩ := collapseOpen j hj
  obtain ⟨⟨d,u,v⟩,w⟩ := factors h c (fun x hx => k x (by simpa [r]))
  let i := fun y => collapse A h (j y)
  have di (y : Y) : d (i y) = ↑y := (v _).trans (l y)
  have ex (b : pairSpace A h) : b = (pairSpace A h).point ∨ ∃ y, i y = b := by
    rcases w b with e|⟨x,rfl⟩
    · exact Or.inl e
    by_cases hx : x ∈ A
    · exact Or.inl (collapse_on h ⟨x,hx⟩)
    obtain ⟨y,rfl⟩ := (show x ∈ Set.range j by rw [r]; exact hx)
    exact Or.inr ⟨y,rfl⟩
  have bij : Function.Bijective d := by
    constructor
    · intro a b e
      rcases ex a with rfl|⟨x,rfl⟩ <;> rcases ex b with rfl|⟨y,rfl⟩
      · rfl
      · simp [di,u] at e
      · simp [di,u] at e
      · rw [di,di] at e
        exact congrArg i (OnePoint.coe_injective e)
    · intro y
      induction y using OnePoint.rec with
      | infty => exact ⟨_,u⟩
      | coe y => exact ⟨_,di y⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective d bij) d.continuous,u,di⟩

theorem pair : pairType.{u} := by
  intro X Y _ _ _ _ _ _ A h j hj r
  let := compactPair h
  let := hausdorffPair h
  obtain ⟨d,a,b⟩ := pairHomeo h j hj r
  let f : C(pairSpace A h,OnePoint Y) := ⟨d,d.continuous⟩
  let g : C(OnePoint Y,pairSpace A h) := ⟨d.symm,d.symm.continuous⟩
  obtain ⟨p,hp,_⟩ := pull f
  obtain ⟨q,hq,_⟩ := pull g
  let e : compactSupport 0 Y ≃+ RelativeKSpec.relative A h :=
    { toFun := restrict f p hp _ _ a
      invFun := restrict g q hq _ _ (d.symm_apply_eq.mpr a.symm)
      left_inv := fun z => Subtype.ext (roundtrip g f q p hq hp d.apply_symm_apply z.val)
      right_inv := fun z => Subtype.ext (roundtrip f g p q hp hq d.symm_apply_apply z.val)
      map_add' := fun z w => Subtype.ext (map_add p z.val w.val) }
  obtain ⟨t,_,_,addt,_,desc⟩ := gluing A h
  refine ⟨d,e,t,a,b,?_,addt,desc⟩
  intro z E F hz
  change p z.val = _
  exact (congrArg p hz).trans ((map_sub p (ofBundle E) (ofBundle F)).trans
    (congrArg₂ (· - ·) (hp E) (hp F)))

section Local
variable [CompactSpace X] [T2Space X]
open Transport JointTopology.Bundles.Frames

omit [CompactSpace X] [T2Space X] in
lemma fiberDimension (E : PlaneBundle ℂ X) (x : X) :
    Module.finrank ℂ (E.Fiber x) = E.rank x :=
  (frame E x).symm.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun ℂ)

/-- Projection into the fixed fiber gives a frame near x. -/
lemma frameNear (E : PlaneBundle ℂ X) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      Nonempty (Identification (single E) (single (.trivial ℂ X (E.rank x))) (inc U) (inc U)) := by
  obtain ⟨n,⟨R⟩⟩ := embedding E
  let P := fun y => (R.i y).comp (R.p y)
  let M := Vec n →L[ℂ] Vec n
  let a : X → M := fun y => (LinearMap.id - P y + P x).toContinuousLinearMap
  have ca : Continuous a := by
    rw [continuous_clm_apply]
    intro v
    have c : Continuous (fun y => P y v) :=
      R.ci id continuous_id _ (R.cp id continuous_id (fun _ => v) continuous_const)
    exact (continuous_const.sub c).add continuous_const
  have ax : a x = 1 := by
    ext v : 1
    exact sub_add_cancel v (P x v)
  let U := {y | IsUnit (a y)} ∩ {y | E.rank y = E.rank x}
  have ho : IsOpen U := (Units.isOpen.preimage ca).inter
    ((isOpen_discrete ({E.rank x} : Set ℕ)).preimage E.rank.continuous)
  have hx : x ∈ U := ⟨show IsUnit (a x) by rw [ax]; exact isUnit_one,rfl⟩
  let L := (frame E x).symm.toLinearEquiv.toLinearMap.comp (R.p x)
  let J := fun y => L.comp (R.i y)
  have bij (y : U) : Function.Bijective (J y.val) := by
    have inj : Function.Injective (J y.val) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro v hv
      have hv' : R.p x (R.i y.val v) = 0 :=
        (frame E x).symm.injective (hv.trans (map_zero _).symm)
      have z : a y.val (R.i y.val v) = 0 := by
        change R.i y.val v - R.i y.val (R.p y.val (R.i y.val v)) +
          R.i x (R.p x (R.i y.val v)) = 0
        rw [R.left,hv',map_zero,sub_self,add_zero]
      have h := DFunLike.congr_fun (Ring.inverse_mul_cancel (a y.val) y.property.1) (R.i y.val v)
      change Ring.inverse (a y.val) (a y.val (R.i y.val v)) = R.i y.val v at h
      rw [z,map_zero] at h
      exact (R.left y.val v).symm.trans (by rw [← h,map_zero])
    have dim : Module.finrank ℂ (E.Fiber y.val) = Module.finrank ℂ (Fin (E.rank x) → ℂ) := by
      rw [fiberDimension,Module.finrank_fin_fun]
      exact y.property.2
    exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩
  let F := PlaneBundle.trivial ℂ X (E.rank x)
  let s : ∀ y : U, E.Fiber y.val ≃ₗ[ℂ] F.Fiber y.val :=
    fun y => LinearEquiv.ofBijective (J y.val) (bij y)
  have c : Along (single E) (single F) (inc U) (inc U) (fun y => s y) := by
    intro T _ b v hv
    let f := (inc U).comp b
    apply (trivialGood (E.rank x) f f.continuous _).mpr
    exact L.toContinuousLinearMap.continuous.comp (R.ci f f.continuous v hv)
  exact ⟨U,ho,hx,⟨⟨s,c,inverse_along (E := E) (F := F) s c⟩⟩⟩

omit [CompactSpace X] [T2Space X] in
lemma rankZero (x : X) (z : ker x) : rankAt ℂ x z.val = 0 := by
  have hz : rankAt ℂ x z.val • ofBundle (.trivial ℂ Unit 1) = 0 := z.property
  have ht := congrArg (rankAt ℂ ()) hz
  rw [map_zsmul,map_zero,rankBundle] at ht
  exact (mul_one (rankAt ℂ x z.val)).symm.trans ht

def forgetPoint (x : X) (z : RelativeKSpec.Classes ({x} : Set X)) : ker x :=
  ⟨forgetK (pointed X x) z,by
    obtain ⟨a⟩ := z
    obtain ⟨E,⟨l⟩⟩ := represent a.even
    obtain ⟨F,⟨r⟩⟩ := represent a.odd
    have d : E.rank x = F.rank x := by
      rw [← fiberDimension E x,← fiberDimension F x]
      exact ((l.e x).symm.trans ((a.seam.e ⟨x,rfl⟩).trans (r.e x))).finrank_eq
    change rankAt ℂ x (forgetK (pointed X x) (RelativeKSpec.mk a)) •
      ofBundle (.trivial ℂ Unit 1) = 0
    have eq : (forgetK (pointed X x) (RelativeKSpec.mk a) : K0 X) = ofBundle E - ofBundle F :=
      forgetK_mk (pointed X x) a E F ⟨l⟩ ⟨r⟩
    erw [eq]
    change rankAt ℂ x (ofBundle E - ofBundle F) • ofBundle (.trivial ℂ Unit 1) = 0
    rw [map_sub,rankBundle,rankBundle,d,sub_self,zero_smul]⟩

lemma reducedForm (x : X) (z : ker x) :
    ∃ E : PlaneBundle ℂ X, z.val = ofBundle E - ofBundle (.trivial ℂ X (E.rank x)) := by
  obtain ⟨E,n,e⟩ := normal z.val
  have h := rankZero x z
  rw [e,map_sub,rankBundle,rankBundle] at h
  change (E.rank x : ℤ) - (n : ℤ) = 0 at h
  exact ⟨E,by rw [show E.rank x = n by omega]; exact e⟩

lemma forgetBij (x : X) : Function.Bijective (forgetPoint x) := by
  constructor
  · have h : ExtensionProperty ({x} : Set X) := by
      intro U _ _ _ f
      exact ⟨ContinuousMap.const _ (f ⟨x,rfl⟩),fun a => congrArg f (Subtype.ext a.property.symm)⟩
    exact fun _ _ e => forgetK_injective (pointed X x) h (congrArg Subtype.val e)
  · intro z
    obtain ⟨E,e⟩ := reducedForm x z
    refine ⟨RelativeKSpec.mk (pointTriple E x),Subtype.ext ?_⟩
    exact (forgetK_mk (pointed X x) (pointTriple E x) E (.trivial ℂ X (E.rank x))
      (atomRep _) (atomRep _)).trans e.symm
end Local

theorem triples : triplesType.{u} := by
  intro Y _ _ _
  let x : OnePoint Y := ∞
  let P := pointed (OnePoint Y) x
  refine ⟨Equiv.ofBijective (forgetPoint x) (forgetBij x),?_,?_,?_⟩
  · intro a b
    apply Subtype.ext
    change forgetMap P (idx P (add a b)).val =
      forgetMap P (idx P a).val + forgetMap P (idx P b).val
    erw [idx_add P a b]
    exact map_add _ _ _
  · intro a E F l r
    exact forgetK_mk P a E F l r
  · intro z
    obtain ⟨E,e⟩ := @reducedForm (OnePoint Y) inferInstance inferInstance inferInstance x z
    obtain ⟨U,ho,hx,⟨s⟩⟩ := frameNear E x
    let F := PlaneBundle.trivial ℂ (OnePoint Y) (E.rank x)
    let a := ofBundles E F s
    refine ⟨U,ho,hx,a,((OnePoint.isOpen_iff_of_mem' hx).mp ho).1,Subtype.ext ?_⟩
    exact (forgetK_mk P (SupportSpec.atInfinity hx a) E F (atomRep _) (atomRep _)).trans e.symm

theorem cylinder : cylinderType.{u} := by
  intro Y Z _ _ _ _ _ _ j hj
  let i : Z × I → OnePoint Z × I := Prod.map ((↑) : Z → OnePoint Z) id
  have hi : IsOpenEmbedding i := OnePoint.isOpenEmbedding_coe.prodMap IsOpenEmbedding.id
  obtain ⟨c,h,k⟩ := collapseOpen _ (hi.comp hj)
  let f := fun t => c.comp (endpoint (OnePoint Z) t)
  have atTop (t : I) : f t ∞ = ∞ := by
    apply k
    rintro ⟨y,e⟩
    exact OnePoint.coe_ne_infty (j y).1 (congrArg Prod.fst e)
  choose p hp using fun t => (pull (f t)).exists
  let e := fun t => restrict (f t) (p t) (hp t) ∞ ∞ (atTop t)
  refine ⟨c,p,e,h,k,hp,fun _ _ => rfl,?_⟩
  have eq : p 0 = p 1 := by
    apply (pull (f 0)).unique (hp 0)
    intro E
    exact (hp 1 E).trans (ends E c).symm
  apply AddMonoidHom.ext
  intro z
  exact Subtype.ext (DFunLike.congr_fun eq z.val)

section DiskBundle
open Transport
variable {E : PlaneBundle ℂ X} (g : E.Metric)

lemma radius_cont : Continuous (radius E g) :=
  (Complex.continuous_re.comp
    (metric_cont g E.proj (proj_cont E) E.vector E.vector (taut E) (taut E))).sqrt

def scale (E : PlaneBundle ℂ X) (r : ℝ) (v : E.Total) :=
  E.point (E.proj v) ((r : ℂ) • E.vector v)

lemma scale_scale (r s : ℝ) (v : E.Total) (h : r * s = 1) :
    scale E r (scale E s v) = v := by
  change E.point (E.proj v) ((r : ℂ) • (s : ℂ) • E.vector v) = v
  rw [smul_smul,← Complex.ofReal_mul,h,Complex.ofReal_one,one_smul,point_vector]

lemma radius_scale (r : ℝ) (hr : 0 ≤ r) (v : E.Total) :
    radius E g (scale E r v) = r * radius E g v := by
  let m := g (E.rank (E.proj v))
  let x : Level E.rank (E.rank (E.proj v)) := ⟨E.proj v,rfl⟩
  let w := E.vector v
  change Real.sqrt (m.inner x ((r : ℂ) • w) ((r : ℂ) • w)).re =
    r * Real.sqrt (m.inner x w w).re
  rw [m.smul,← m.symm x w,m.smul,star_mul',m.symm]
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr]

variable [CompactSpace X] [T2Space X]

lemma scale_cont (r : Y → ℝ) (v : Y → E.Total) (hr : Continuous r) (hv : Continuous v) :
    Continuous (fun y => scale E (r y) (v y)) := by
  obtain ⟨n,⟨R⟩⟩ := embedding E
  let x := E.proj ∘ v
  have cx := (proj_cont E).comp hv
  have cv : Good E x (fun y => E.vector (v y)) := (taut E).comp hv
  have c := R.cp x cx (fun y => (r y : ℂ) • R.i (x y) (E.vector (v y))) ((Complex.continuous_ofReal.comp hr).smul (R.ci x cx _ cv))
  unfold Good at c
  simp only [map_smul,R.left] at c
  exact c

lemma totalT2 (E : PlaneBundle ℂ X) : T2Space E.Total := by
  obtain ⟨n,⟨R⟩⟩ := embedding E
  apply T2Space.of_injective_continuous _ ((proj_cont E).prodMk
    (R.ci E.proj (proj_cont E) E.vector (taut E)))
  apply Function.LeftInverse.injective (g := fun z : X × Vec n => E.point z.1 (R.p z.1 z.2))
  intro v
  change E.point (E.proj v) (R.p _ (R.i _ (E.vector v))) = v
  rw [R.left,point_vector]

/-- A compact parametrization. On the image of the bundle embedding the
denominator is the larger of the metric radius and the ambient distance
to the unit sphere. The defect term prevents zeros off that image. -/
lemma diskCompact : CompactSpace (Disk E g) := by
  obtain ⟨n,⟨R⟩⟩ := embedding E
  let p : X × Vec n → E.Total := fun z => E.point z.1 (R.p z.1 z.2)
  let i : X × Vec n → Vec n := fun z => R.i z.1 (R.p z.1 z.2)
  have cp : Continuous p := R.cp Prod.fst continuous_fst Prod.snd continuous_snd
  have ci : Continuous i := R.ci Prod.fst continuous_fst _ (R.cp Prod.fst continuous_fst
    Prod.snd continuous_snd)
  let d := fun z : X × Vec n => max (radius E g (p z)) (1 - ‖z.2‖) + ‖z.2 - i z‖
  have cd : Continuous d := (((radius_cont g).comp cp).max
    (continuous_const.sub continuous_snd.norm)).add (continuous_snd.sub ci).norm
  have hd (z : X × Vec n) : d z ≠ 0 := by
    have h : 0 ≤ radius E g (p z) := Real.sqrt_nonneg _
    apply ne_of_gt
    unfold d
    by_cases e : z.2 = i z
    · apply add_pos_of_pos_of_nonneg _ (norm_nonneg _)
      by_cases b : R.p z.1 z.2 = 0
      · have a : z.2 = 0 := e.trans (by unfold i; rw [b,map_zero])
        exact lt_of_lt_of_le (by rw [a,norm_zero]; norm_num) (le_max_right _ _)
      exact lt_of_lt_of_le (Real.sqrt_pos.2 ((g _).pos ⟨z.1,rfl⟩ _ b)) (le_max_left _ _)
    exact add_pos_of_nonneg_of_pos (h.trans (le_max_left _ _))
      (norm_pos_iff.mpr (sub_ne_zero.mpr e))
  let f := fun z => scale E (d z)⁻¹ (p z)
  have cf : Continuous f := scale_cont _ p (cd.inv₀ hd) cp
  apply isCompact_iff_compactSpace.mp
  apply ((isCompact_univ.prod (isCompact_closedBall (0 : Vec n) 1)).image cf).of_isClosed_subset
    (isClosed_le (radius_cont g) continuous_const)
  intro v hv
  change radius E g v ≤ 1 at hv
  let w := R.i (E.proj v) (E.vector v)
  let s : ℝ := (1 + ‖w‖)⁻¹
  have hs : 0 < s := by unfold s; positivity
  let z : X × Vec n := (E.proj v,(s : ℂ) • w)
  have normZ : ‖z.2‖ = 1 - s := by
    change ‖(s : ℂ) • w‖ = _
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    unfold s
    field_simp
    ring
  refine ⟨z,⟨Set.mem_univ _,Metric.mem_closedBall.mpr ?_⟩,?_⟩
  · rw [dist_zero_right,normZ]; linarith
  have lp : R.p z.1 z.2 = (s : ℂ) • E.vector v := by
    change R.p (E.proj v) ((s : ℂ) • R.i _ _) = _
    rw [map_smul,R.left]
  have pe : p z = scale E s v := by unfold p; rw [lp]; rfl
  have ie : i z = z.2 := by unfold i; rw [lp,map_smul]
  have de : d z = s := by
    unfold d
    rw [pe,radius_scale g _ hs.le,normZ,ie,sub_self,norm_zero,add_zero,sub_sub_cancel,
      max_eq_right (mul_le_of_le_one_right hs.le hv)]
  unfold f
  rw [de,pe,scale_scale _ _ _ (inv_mul_cancel₀ hs.ne')]

lemma radial : ∃ j : E.Total → Disk E g, IsOpenEmbedding j ∧
    Set.range j = (boundary E g)ᶜ ∧
    ∀ v, (j v).val = scale E (1 + radius E g v)⁻¹ v := by
  let U := {v : Disk E g | radius E g v.val < 1}
  have ho : IsOpen U := isOpen_lt ((radius_cont g).comp continuous_subtype_val) continuous_const
  let a := fun v => 1 + radius E g v
  let b := fun v : U => 1 - radius E g v.val.val
  have ha (v) : 0 < a v := add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)
  have hb (v : U) : 0 < b v := sub_pos.mpr v.property
  have small (v) : radius E g (scale E (a v)⁻¹ v) < 1 := by
    rw [radius_scale g _ (inv_pos.mpr (ha v)).le,inv_mul_lt_iff₀ (ha v),mul_one]
    exact lt_add_of_pos_left _ one_pos
  let f : E.Total → U := fun v => ⟨⟨_,(small v).le⟩,small v⟩
  let k : U → E.Total := fun v => scale E (b v)⁻¹ v.val.val
  have cf : Continuous f :=
    ((scale_cont _ id ((continuous_const.add (radius_cont g)).inv₀
      (fun v => (ha v).ne')) continuous_id).subtype_mk _).subtype_mk _
  have cv : Continuous (fun v : U => v.val.val) := continuous_subtype_val.comp continuous_subtype_val
  have ck : Continuous k := scale_cont _ _ ((continuous_const.sub
    ((radius_cont g).comp cv)).inv₀ (fun v => (hb v).ne')) cv
  have l (v) : k (f v) = v := by
    apply scale_scale
    have e : b (f v) = (a v)⁻¹ := by
      change 1 - radius E g (scale E (a v)⁻¹ v) = _
      rw [radius_scale g _ (inv_pos.mpr (ha v)).le]
      have h := inv_mul_cancel₀ (ha v).ne'
      unfold a at *
      rw [mul_add,mul_one] at h
      linarith
    rw [e,inv_inv,mul_inv_cancel₀ (ha v).ne']
  have r (v) : f (k v) = v := by
    apply Subtype.ext
    apply Subtype.ext
    apply scale_scale
    have e : a (k v) = (b v)⁻¹ := by
      unfold a k
      rw [radius_scale g _ (inv_pos.mpr (hb v)).le]
      have h := inv_mul_cancel₀ (hb v).ne'
      unfold b at *
      rw [mul_sub,mul_one] at h
      linarith
    rw [e,inv_inv,mul_inv_cancel₀ (hb v).ne']
  let d : E.Total ≃ₜ U := ⟨⟨f,k,l,r⟩,cf,ck⟩
  refine ⟨Subtype.val ∘ d,ho.isOpenEmbedding_subtypeVal.comp d.isOpenEmbedding,?_,fun _ => rfl⟩
  rw [Set.range_comp,d.surjective.range_eq,Set.image_univ,Subtype.range_val]
  ext v
  exact ⟨fun h => ne_of_lt h,fun h => lt_of_le_of_ne v.property h⟩
end DiskBundle

lemma augmentedHomeo [CompactSpace X] [T2Space X] [T2Space Y] [LocallyCompactSpace Y]
    {A : Set X} (h : IsClosed A) (j : Y → X) (hj : IsOpenEmbedding j) (r : Set.range j = Aᶜ) :
    ∃ d : (augmented A) ≃ₜ pairSpace A h,
      d (augmented A).point = (pairSpace A h).point ∧
      ∀ v, d (Quot.mk (collapseRel (Sum.elim (fun _ : Unit => True) (· ∈ A))) (Sum.inr v)) =
        collapse A h v := by
  let B := pairSpace A h
  let R := collapseRel (Sum.elim (fun _ : Unit => True) (· ∈ A))
  let q : Unit ⊕ X → B := Sum.elim (fun _ => B.point) (collapse A h)
  have eq (x : Unit ⊕ X) (hx : Sum.elim (fun _ => True) (· ∈ A) x) : q x = B.point := by
    cases x with
    | inl => rfl
    | inr x => exact collapse_on h ⟨x,hx⟩
  let d : Quot R → B := Quot.lift q (fun x y hxy => (eq x hxy.1).trans (eq y hxy.2).symm)
  have cd : Continuous d := continuous_quot_lift _
    (continuous_sum_dom.mpr ⟨continuous_const,(collapse A h).continuous⟩)
  obtain ⟨e,ep,ej⟩ := pairHomeo h j hj r
  let i := fun y => Quot.mk R (Sum.inr (j y))
  let o := Quot.mk R (Sum.inl ())
  have ex (b : Quot R) : b = o ∨ ∃ y, i y = b := by
    obtain ⟨(_|x)⟩ := b
    · exact Or.inl rfl
    by_cases hx : x ∈ A
    · exact Or.inl (Quot.sound ⟨hx,trivial⟩)
    obtain ⟨y,rfl⟩ := (show x ∈ Set.range j by rw [r]; exact hx)
    exact Or.inr ⟨y,rfl⟩
  have bij : Function.Bijective (e ∘ d) := by
    have a : (e ∘ d) o = ∞ := ep
    have b (y) : (e ∘ d) (i y) = ↑y := ej y
    constructor
    · intro u v he
      rcases ex u with rfl|⟨x,rfl⟩ <;> rcases ex v with rfl|⟨y,rfl⟩
      · rfl
      · rw [a,b] at he; exact (OnePoint.coe_ne_infty _ he.symm).elim
      · rw [b,a] at he; exact (OnePoint.coe_ne_infty _ he).elim
      · rw [b,b] at he; exact congrArg i (OnePoint.coe_injective he)
    intro z
    induction z using OnePoint.rec with
    | infty => exact ⟨_,a⟩
    | coe y => exact ⟨_,b y⟩
  have bd : Function.Bijective d :=
    ⟨fun _ _ t => bij.1 (congrArg e t),fun z => by
      obtain ⟨w,hw⟩ := bij.2 (e z)
      exact ⟨w,e.injective hw⟩⟩
  let : T2Space B := hausdorffPair h
  let _ : CompactSpace (augmented A) := inferInstanceAs (CompactSpace (Quot R))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective d bd) cd,rfl,fun _ => rfl⟩

theorem disk : diskType.{u} := by
  intro X _ _ _ E g
  let := totalT2 E
  let := diskCompact g
  have h : IsClosed (boundary E g) :=
    isClosed_eq ((radius_cont g).comp continuous_subtype_val) continuous_const
  obtain ⟨j,hj,r,formula⟩ := radial g
  let := hj.locallyCompactSpace
  refine ⟨inferInstance,inferInstance,inferInstance,h,j,hj,r,formula,pair _ h j hj r,?_⟩
  obtain ⟨d,a,b⟩ := augmentedHomeo h j hj r
  let B := pairSpace (boundary E g) h
  let D := augmented (boundary E g)
  let : CompactSpace B := compactPair h
  let : T2Space B := hausdorffPair h
  let : CompactSpace D := d.symm.compactSpace
  let : T2Space D := d.symm.t2Space
  let f : C(D,B) := ⟨d,d.continuous⟩
  let k : C(B,D) := ⟨d.symm,d.symm.continuous⟩
  obtain ⟨p,hp,_⟩ := pull f
  obtain ⟨q,hq,_⟩ := pull k
  let e : ker B.point ≃+ ker D.point :=
    { toFun := restrict f p hp _ _ a
      invFun := restrict k q hq _ _ (d.symm_apply_eq.mpr a.symm)
      left_inv := fun z => Subtype.ext (roundtrip k f q p hq hp d.apply_symm_apply z.val)
      right_inv := fun z => Subtype.ext (roundtrip f k p q hp hq d.symm_apply_apply z.val)
      map_add' := fun z w => Subtype.ext (map_add p z.val w.val) }
  refine ⟨d,e,a,b,?_⟩
  intro z F G hz
  exact (congrArg p hz).trans ((map_sub p (ofBundle F) (ofBundle G)).trans
    (congrArg₂ (· - ·) (hp F) (hp G)))

end IndexGeometry.TOP05.Support
