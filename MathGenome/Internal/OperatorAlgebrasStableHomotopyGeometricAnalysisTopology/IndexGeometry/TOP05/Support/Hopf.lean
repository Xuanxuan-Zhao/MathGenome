import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C4_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_6
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Hopf
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ComplexProjective
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.HomotopyLES
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HHopf
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BCircle

noncomputable section
open JointGeometry.Spectra.Specs JointTopology JointTopology.Homotopy HHopf
open JointTopology.Bundles Projective P202Specs.Topology P202Specs.CupProduct
namespace IndexGeometry.TOP05.Hopf
open HopfSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem positive : HopfSpec.positive := by
  obtain ⟨hne,_,_,a,_,_,_,_,_,_,h⟩ := ComplexProjective.calculation
  refine ⟨hne, fun μ => ?_⟩
  let v := ComplexProjectiveSpec.restrict 2 2 (-a)
  have hv : ComplexProjectiveSpec.finitePresentation μ 2 v := (h μ).1 2
  letI := (μ.ring (TopCat.of (Lines ℂ 2))).gradedRing
  refine ⟨v,hv,?_,?_⟩
  · obtain ⟨b,hb,e⟩ := hv.2.2.2 1 (by decide)
    rw [pow_one] at e
    have eq : v = b := DirectSum.of_injective 2 e
    exact eq.symm ▸ hb
  · obtain ⟨b,hb,e⟩ := hv.2.2.2 2 le_rfl
    rw [pow_two, DirectSum.of_mul_of, (μ.ring _).product_eq] at e
    have eq : square μ v = b := DirectSum.of_injective 4 e
    exact eq.symm ▸ hb

open C1_8.Spec in
theorem piThreeBijective (p : C(S,L)) [CompactlyGeneratedSpace L]
    (hp : C1_5.Spec.IsSerreFibration p)
    (fib : ∀ l, Nonempty (Circle ≃ₜ {y : S // p y = l})) (x : S) :
    Function.Bijective (higherInduced 2 (C1_8.Spec.proj p x)) := by
  obtain ⟨e⟩ := fib (p x)
  have van (n : ℕ) : Subsingleton (HigherPi (n+2) (C1_8.Spec.F p x) (pt p x)) := by
    letI := BCircle.higher (e.symm (pt p x)) n
    exact ((P202.Topology.homeomorph_weakHomotopyEquivalence e.symm).2 (n+1) (pt p x)).1.subsingleton
  obtain ⟨l,_,_,_,_,_,_,ker,im,_⟩ := homotopySequences.{0,0}.2.1.1 p hp x
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    intro a ha
    obtain ⟨z,rfl⟩ := (ker 2 a).mpr ha
    letI := van 1
    rw [Subsingleton.elim z 1,map_one]
  · intro a
    letI := van 0
    exact (im 1 a).mpr (Subsingleton.elim _ _)

theorem fibration : HopfSpec.fibration := by
  obtain ⟨hs,a,p,e,hc,he,_,hf,hp⟩ := HHopf.hopf
  letI : T2Space L := e.symm.t2Space
  letI : CompactSpace L := e.symm.compactSpace
  have hs' : C1_5.Spec.IsSerreFibration p := by
    intro m h f h0
    obtain ⟨g,hg,hg'⟩ := hp m ((e : C(L,B)).comp h) f
      (fun y => congrArg e (h0 y))
    exact ⟨g,hg,fun y t => e.injective (hg' y t)⟩
  have fib (l : L) : Nonempty (Circle ≃ₜ {y : S // p y = l}) := by
    obtain ⟨_,_,b,_⟩ := hf l
    exact ⟨b⟩
  exact ⟨hs,p,⟨a,hc,he⟩,⟨e⟩,⟨inferInstance,hs'⟩,fib,piThreeBijective p hs' fib⟩

theorem cyclicSource (x : S) :
    ∃ u : HigherPi 3 S x, Function.Bijective (fun k : ℤ => u ^ k) := by
  obtain ⟨e⟩ := HHopf.sphere3
  obtain ⟨q,hq⟩ := (C2_6.degree 1 (e x)).1
  obtain ⟨_,d,hd,_⟩ := (C2_6.degree 1 (e x)).2 q hq
  let f := higherInduced 2 (⟨(e : C(S,(C1_1.Spec.Sphere 3))),rfl⟩ : PointedMap S (C1_1.Spec.Sphere 3) x (e x))
  have hf : Function.Bijective f :=
    (P202.Topology.homeomorph_weakHomotopyEquivalence e).2 2 x
  obtain ⟨u,hu⟩ := hf.2 (cubeClass q)
  let D := fun v : HigherPi 3 S x => d (Additive.ofMul (f v))
  have hD : Function.Bijective D :=
    d.bijective.comp ((Additive.ofMul.bijective).comp hf)
  have h (k : ℤ) : D (u ^ k) = k := by
    unfold D
    rw [map_zpow,hu,ofMul_zpow, map_zsmul,hd]
    simp
  exact ⟨u,fun i j hij => (h i).symm.trans ((congrArg D hij).trans (h j)),
    fun a => ⟨D a,hD.1 (h (D a))⟩⟩


theorem cyclicTarget :
    ∃ p : C(S,L), Projection p ∧ ∀ x : S,
      ∃ u : HigherPi 3 S x, Function.Bijective (fun k : ℤ => u ^ k) ∧
        Function.Bijective (fun k : ℤ => higherInduced 2 (C1_8.Spec.proj p x) u ^ k) := by
  obtain ⟨_,p,hp,_,_,_,h⟩ := fibration
  refine ⟨p,hp,fun x => ?_⟩
  obtain ⟨u,hu⟩ := cyclicSource x
  refine ⟨u,hu,?_⟩
  simpa only [Function.comp_def,map_zpow] using (h x).comp hu

open CategoryTheory P202Specs.CohomologyPairs
open scoped unitInterval DirectSum
variable {A X Y Z : BasedSpace.{0}}

lemma pullComp (f : BasedMap X Y) (g : BasedMap Y Z)
    (k : ℕ) (x : H ℤ Z.space k) :
    pull f k (pull g k x) = pull (g.comp f) k x :=
  ConcreteCategory.congr_hom ((ordinaryCohomologyFunctor ℤ ℤ (k : ℤ)).map_comp
    (TopCat.ofHom g.hom).op (TopCat.ofHom f.hom).op).symm x

lemma squarePull (μ : RingData) (f : BasedMap X Y) (a : H ℤ Y.space 2) :
    square μ (pull f 2 a) = pull f 4 (square μ a) := by
  letI := (μ.ring X.space).gradedRing
  letI := (μ.ring X.space).algebra
  letI := (μ.ring Y.space).gradedRing
  letI := (μ.ring Y.space).algebra
  have sq {W : TopCat.{0}} (b : H ℤ W 2) :
      letI := (μ.ring W).gradedRing
      DirectSum.of _ 4 (square μ b) = DirectSum.of _ 2 b * DirectSum.of _ 2 b := by
    letI := (μ.ring W).gradedRing
    rw [DirectSum.of_mul_of, (μ.ring _).product_eq]
  apply DirectSum.of_injective (β := H ℤ X.space) 4
  unfold pull
  erw [← μ.pullback_homogeneous,sq,sq,map_mul,μ.pullback_homogeneous]
  rfl

def coneMap (f : BasedMap A X) (g : BasedMap A A) :
    BasedMap (mappingCone (f.comp g)) (mappingCone f) :=
  Cofiber.glue (f.comp g) (coneInclusion f)
    ⟨fun z => coneCylinder f (z.1,g z.2), (coneCylinder f).continuous.comp
      (continuous_fst.prodMk (g.hom.continuous.comp continuous_snd))⟩
    (fun a => coneCylinder_zero f (g a)) (fun a => coneCylinder_one f (g a))
    (fun t => by change coneCylinder f (t,g A.point) = _; rw [g.point_eq,coneCylinder_point])

lemma coneBoundary (f : BasedMap A X) (g : BasedMap A A) :
    (Cofiber.boundary f).comp (coneMap f g) =
      (suspMap g).comp (Cofiber.boundary (f.comp g)) := by
  apply BasedMap.ext
  intro z
  induction z using Cofiber.coneInd (f.comp g) with
  | l y => exact (suspMap g).point_eq.symm
  | r t a => rfl

theorem squarePrecompose (μ : RingData) (f : BasedMap A X) (g : BasedMap A A)
    (a : H ℤ (mappingCone f).space 2) (b : H ℤ (suspension A).space 4)
    (k : ℤ) (h : square μ a = pull (Cofiber.boundary f) 4 b)
    (hg : pull (suspMap g) 4 b = k • b) :
    pull (coneInclusion (f.comp g)) 2 (pull (coneMap f g) 2 a) =
      pull (coneInclusion f) 2 a ∧
    square μ (pull (coneMap f g) 2 a) = k • pull (Cofiber.boundary (f.comp g)) 4 b := by
  constructor
  · rw [pullComp]
    rfl
  · erw [squarePull,h,pullComp,coneBoundary,← pullComp,hg,map_zsmul]


lemma projection_unique {p : C(S,L)} (hp : Projection p) : p = HHopf.p := by
  obtain ⟨a,hc,he⟩ := hp
  apply ContinuousMap.ext
  intro x
  have eq : HHopf.back (a x) = x := by
    apply Subtype.ext
    ext j
    have h : (Pi.single 0 1 : Fin 1 → ℂ) = 1 := by ext i; fin_cases i; simp
    change (a x).eval 1 j.val = _
    simpa only [Grass.columns,h] using hc x j
  rw [he]
  change Grass.spanMap (a x) = Grass.spanMap (HHopf.frame x)
  exact congrArg Grass.spanMap ((fb (a x)).symm.trans (congrArg HHopf.frame eq))

theorem inducedBijective {p : C(S,L)} (hp : Projection p) (x : S) :
    Function.Bijective (higherInduced 2 (C1_8.Spec.proj p x)) := by
  obtain ⟨_,q,hq,_,_,_,h⟩ := fibration
  have he : p = q := (projection_unique hp).trans (projection_unique hq).symm
  subst q
  exact h x


theorem factorization {p : C(S,L)} (hp : Projection p) {x : S}
    (f : BasedMap (source x) (target p x)) :
    ∃ g : BasedMap (source x) (source x),
      f.hom.HomotopicRel ((eta p x).comp g).hom {x} := by
  obtain ⟨e⟩ := HHopf.sphere3
  obtain ⟨q,hq,hb,hf⟩ := (C2_6.degree 1 (e x)).1
  obtain ⟨U,hU,_,su,_⟩ := HCubeSphere.descent 2 (e x) q.val hq hb hf S x
  obtain ⟨V,hV,_,_,hv⟩ := HCubeSphere.descent 2 (e x) q.val hq hb hf L (p x)
  let t : PointedMap (C1_1.Spec.Sphere 3) L (e x) (p x) :=
    ⟨f.hom.comp (e.symm : C(C1_1.Spec.Sphere 3,S)), (congrArg f.hom (e.symm_apply_apply x)).trans f.point_eq⟩
  obtain ⟨a,ha⟩ := (inducedBijective hp x).2 (cubeClass (V t))
  obtain ⟨b,hb'⟩ := su a
  let c := (C1_8.Spec.proj p x).comp b
  have eq : V c = cubeMap (C1_8.Spec.proj p x) (U b) := by
    apply Subtype.ext
    rw [hV]
    change _ = p.comp (U b).val
    rw [hU]
    rfl
  have ht : cubeClass (V t) = cubeClass (V c) := by
    rw [eq,← ha,← hb']
    rfl
  obtain ⟨H⟩ := (hv t c).1.mp ht
  refine ⟨⟨b.map.comp (e : C(S,C1_1.Spec.Sphere 3)), b.point⟩,?_⟩
  have he : t.map.comp (e : C(S,C1_1.Spec.Sphere 3)) = f.hom :=
    ContinuousMap.ext fun z => congrArg f.hom (e.symm_apply_apply z)
  rw [← he]
  refine ⟨⟨H.toHomotopy.compContinuousMap (e : C(S,C1_1.Spec.Sphere 3)),?_⟩⟩
  intro s z hz
  have hz' : z = x := hz
  subst z
  exact H.eq_fst s (Set.mem_singleton (e x))


namespace Disk
open P202.ComplexProjective
open scoped InnerProductSpace

def chord (x a : S) (t : I) : V := x.val + (1-(t:ℝ)) • (a.val-x.val)

lemma radial (x : S) (v : V) (s : ℝ) :
    ‖x.val + s • v‖ ^ 2 = 1 + s * (2 * ⟪x.val,v⟫_ℝ + s * ‖v‖^2) := by
  rw [norm_add_sq_real,HHopf.unit,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs]
  ring

lemma normChord (x a : S) (t : I) :
    ‖chord x a t‖ ^ 2 = 1 - (t:ℝ)*(1-t)*‖a.val-x.val‖^2 := by
  have h := radial x (a.val-x.val) 1
  rw [one_smul,add_sub_cancel,HHopf.unit] at h
  unfold chord
  rw [radial]
  linear_combination (1 - (t:ℝ)) * (-h)

def disk (x : S) : C(I × S, ↥(ComplexDisk 2)) := by
  refine ⟨fun w => ⟨chord x w.2 w.1,?_⟩,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    have h : ‖chord x w.2 w.1‖ ^ 2 ≤ 1 := by
      rw [normChord]
      exact sub_le_self _ (mul_nonneg (mul_nonneg w.1.property.1
        (sub_nonneg.mpr w.1.property.2)) (sq_nonneg _))
    nlinarith
  · unfold chord
    fun_prop

lemma radialParameter (x a : S) (t : I) :
    (1-(t:ℝ)) * (1 - ‖chord x a t‖^2) = (t:ℝ) * ‖chord x a t - x.val‖^2 := by
  rw [normChord]
  unfold chord
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

lemma uniqueChord (x a b : S) (t s : I) (h : chord x a t = chord x b s)
    (hi : ‖chord x a t‖ < 1) : t = s ∧ a = b := by
  have e := radialParameter x b s
  rw [← h] at e
  have hp : 0 < 1 - ‖chord x a t‖^2 + ‖chord x a t - x.val‖^2 := by
    nlinarith [norm_nonneg (chord x a t),sq_nonneg ‖chord x a t - x.val‖]
  have ts : t = s := by
    apply Subtype.ext
    apply mul_right_cancel₀ hp.ne'
    linear_combination e - radialParameter x a t
  subst s
  have ht : 1 - (t:ℝ) ≠ 0 := by
    intro he
    simp [chord,he] at hi
  exact ⟨rfl,Subtype.ext (sub_left_inj.mp (smul_right_injective V ht (add_left_cancel h)))⟩

lemma reaches (x : S) (z : V) (hz : ‖z‖ < 1) :
    ∃ t a, chord x a t = z := by
  let v := z - x.val
  have hv : v ≠ 0 := sub_ne_zero.mpr (by intro e; rw [e,HHopf.unit] at hz; exact lt_irrefl _ hz)
  have hd : 0 < ‖v‖^2 := pow_pos (norm_pos_iff.mpr hv) _
  have h := radial x v 1
  rw [one_smul,show x.val + v = z by unfold v; abel] at h
  let r := -(2 * ⟪x.val,v⟫_ℝ) / ‖v‖^2
  have hr : 1 < r := (lt_div_iff₀ hd).mpr (by nlinarith [norm_nonneg z])
  have hr0 := zero_lt_one.trans hr
  have ha : ‖x.val + r • v‖ = 1 := by
    have eq := radial x v r
    rw [show r * ‖v‖^2 = -(2 * ⟪x.val,v⟫_ℝ) from div_mul_cancel₀ _ hd.ne',
      add_neg_cancel,mul_zero,add_zero] at eq
    nlinarith [norm_nonneg (x.val + r • v)]
  refine ⟨⟨1-r⁻¹,sub_nonneg.mpr (inv_le_one_of_one_le₀ hr.le),
    sub_le_self _ (inv_nonneg.mpr hr0.le)⟩,⟨x.val + r • v,by simpa using ha⟩,?_⟩
  change x.val + (1-(1-r⁻¹)) • (x.val + r • v - x.val) = z
  rw [add_sub_cancel_left,sub_sub_cancel,inv_smul_smul₀ hr0.ne']
  unfold v
  abel


def lower : C(L,Space 2) :=
  ⟨fun y => P202.ComplexProjective.inclusion 2 1 (by decide) ((complexEquiv 1).symm y),
    (inclusion_continuous 2 1 (by decide)).comp (complexEquiv 1).symm.continuous⟩

lemma lower_eq (y : L) :
    complexEquiv 2 (lower y) = Projective.inclusion (n := 1) (m := 2) (by decide) y := by
  obtain ⟨z,rfl⟩ := (complexEquiv 1).surjective y
  unfold lower
  simp only [ContinuousMap.coe_mk,Homeomorph.symm_apply_apply]
  obtain ⟨v,rfl⟩ := (quotientMap_quotient 1).surjective z
  let w := inclusionVector 2 1 (by decide) v.val
  have hn : w ≠ 0 := fun h => v.property ((inclusionVector_injective 2 1 (by decide))
    (h.trans (map_zero _).symm))
  apply line_ext
  change (line (n := 2) ⟨w,hn⟩).space = (line v).space
  rw [line_span,line_span]
  suffices Projective.pad (n := 2) w = Projective.pad v.val by rw [this]
  funext j
  simp only [Projective.pad,w,inclusionVector,LinearMap.coe_mk,AddHom.coe_mk]
  split <;> split <;> first | rfl | omega

abbrev cell := characteristic 2 2 le_rfl

lemma attach (z : ↥(ComplexDisk 2)) (a : S) (ha : z.val = a.val) :
    cell z = lower (HHopf.p a) := by
  let v : Fin 2 → ℂ := fun i => a.val i
  have hv : v ≠ 0 := by
    intro he
    apply HHopf.nz a
    ext i
    exact congrFun he i
  have eq : HHopf.p a = complexEquiv 1 (quotientMap 1 ⟨v,hv⟩) := by
    apply line_ext
    change (Grass.spanMap (HHopf.frame a)).space = (line (n := 1) ⟨v,hv⟩).space
    rw [frame_span,HHopf.col,line_span]
    rfl
  rw [eq]
  unfold lower
  simp only [ContinuousMap.coe_mk,Homeomorph.symm_apply_apply]
  have vec : diskVector 2 2 z = inclusionVector 2 1 (by decide) v := by
    funext i
    simp [diskVector,coordinateVector,ha,inclusionVector,v]
  exact (mk_eq_mk' _ _ _ _).mpr ⟨1,by rw [one_smul]; exact vec.symm⟩


abbrev Cx (x : S) := mappingCone (eta HHopf.p x)
abbrev Yx (x : S) := based (Space 2) (lower (HHopf.p x))

def realize (x : S) : BasedMap (Cx x) (Yx x) :=
  Cofiber.glue (eta HHopf.p x) ⟨lower,rfl⟩
    ⟨fun z => cell (disk x z), (characteristic_continuous 2 2 le_rfl).comp (disk x).continuous⟩
    (fun a => attach _ a (by change chord x a 0 = _; simp [chord]))
    (fun a => attach _ x (by change chord x a 1 = _; simp [chord]))
    (fun t => attach _ x (by change chord x x t = _; simp [chord]))

lemma lowerMem (y : L) : lower y ∈ lowerSpace 2 2 := by
  rw [← inclusion_range 2 1 (by decide)]
  exact ⟨(complexEquiv 1).symm y,rfl⟩

lemma casesCone (x : S) (z : Cx x) :
    (∃ y : L, z = coneInclusion (eta HHopf.p x) y) ∨
    ∃ (t : I) (a : S), ‖chord x a t‖ < 1 ∧ z = coneCylinder (eta HHopf.p x) (t,a) := by
  induction z using Cofiber.coneInd (eta HHopf.p x) with
  | l y => exact .inl ⟨y,rfl⟩
  | r t a =>
    by_cases h : t = 0
    · subst t
      exact .inl ⟨_,coneCylinder_zero _ _⟩
    by_cases j : t = 1
    · subst t
      exact .inl ⟨HHopf.p x,coneCylinder_one _ _⟩
    by_cases k : a = x
    · subst a
      exact .inl ⟨HHopf.p x,coneCylinder_point _ _⟩
    refine .inr ⟨t,a,?_,rfl⟩
    have ht : 0 < (t:ℝ) := lt_of_le_of_ne t.property.1 (fun e => h (Subtype.ext e.symm))
    have hj : (t:ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun e => j (Subtype.ext e))
    have hk := norm_pos_iff.mpr (sub_ne_zero.mpr (show a.val ≠ x.val from
      fun e => k (Subtype.ext e)))
    have pos := mul_pos (mul_pos ht (sub_pos.mpr hj)) (pow_pos hk 2)
    nlinarith [normChord x a t]

lemma injective (x : S) : Function.Injective (realize x) := by
  intro z w h
  rcases casesCone x z with ⟨y,rfl⟩ | ⟨t,a,ha,rfl⟩ <;>
    rcases casesCone x w with ⟨v,rfl⟩ | ⟨s,b,hb,rfl⟩
  · have hy := (inclusion_embedding 2 1 (by decide)).injective
      (show lower y = lower v from h)
    rw [(complexEquiv 1).symm.injective hy]
  · have hm := ((characteristic_mem_stratum 2 2 le_rfl (disk x (s,b))).mpr hb).2
    change lower y = cell (disk x (s,b)) at h
    exact False.elim <| hm ((congrArg (fun z => z ∈ lowerSpace 2 2) h).mp (lowerMem y))
  · have hm := ((characteristic_mem_stratum 2 2 le_rfl (disk x (t,a))).mpr ha).2
    change cell (disk x (t,a)) = lower v at h
    exact False.elim <| hm ((congrArg (fun z => z ∈ lowerSpace 2 2) h.symm).mp (lowerMem v))
  · have e := characteristic_injective_interior 2 2 le_rfl (disk x (t,a)) (disk x (s,b)) ha hb h
    obtain ⟨rfl,rfl⟩ := uniqueChord x a b t s (congrArg Subtype.val e) ha
    rfl

lemma surjective (x : S) : Function.Surjective (realize x) := by
  intro z
  change Space 2 at z
  by_cases hz : z ∈ lowerSpace 2 2
  · rw [← inclusion_range 2 1 (by decide)] at hz
    obtain ⟨y,rfl⟩ := hz
    refine ⟨coneInclusion (eta HHopf.p x) (complexEquiv 1 y),?_⟩
    change lower (complexEquiv 1 y) = _
    simp [lower]
  · have hm : z ∈ stratum 2 2 := ⟨by rw [lowerSpace_top]; trivial,hz⟩
    rw [← interiorCharacteristic_range 2 2 le_rfl] at hm
    obtain ⟨v,rfl⟩ := hm
    obtain ⟨t,a,he⟩ := reaches x v.val (by simpa only [Metric.mem_ball,dist_zero_right] using v.property)
    exact ⟨coneCylinder (eta HHopf.p x) (t,a),
      congrArg cell (show disk x (t,a) = complexInteriorInclusion 2 v from Subtype.ext he)⟩

def homeo (x : S) : Cx x ≃ₜ Lines ℂ 2 := by
  letI : CompactSpace L := (complexEquiv 1).compactSpace
  letI : CompactSpace (Cx x) := by
    change CompactSpace (Quot (coneRel (eta HHopf.p x)))
    letI : CompactSpace (target HHopf.p x) := ‹CompactSpace L›
    letI : CompactSpace (source x) := inferInstanceAs (CompactSpace S)
    exact (Quot.mk_surjective (r := coneRel (eta HHopf.p x))).compactSpace continuous_quot_mk
  let e : Cx x ≃ₜ Space 2 := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (realize x) ⟨injective x,surjective x⟩) (realize x).hom.continuous
  exact e.trans (complexEquiv 2)

lemma homeo_lower (x : S) (y : L) : homeo x (coneInclusion (eta HHopf.p x) y) =
    Projective.inclusion (n := 1) (m := 2) (by decide) y := lower_eq y

end Disk

theorem cone : HopfSpec.cone := by
  intro p hp x
  rw [projection_unique hp]
  let e : Disk.Cx x ≃ₜ cp HHopf.p x := Disk.homeo x
  have he : e (Disk.Cx x).point = (cp HHopf.p x).point := Disk.homeo_lower x (HHopf.p x)
  let q : BasedMap (cp HHopf.p x) (Disk.Cx x) := ⟨⟨e.symm,e.symm.continuous⟩,
    e.symm_apply_eq.mpr he.symm⟩
  let r : BasedMap (Disk.Cx x) (cp HHopf.p x) := ⟨⟨e,e.continuous⟩,he⟩
  have qr : (q.comp r).hom = ContinuousMap.id _ := ContinuousMap.ext e.symm_apply_apply
  have rq : (r.comp q).hom = ContinuousMap.id _ := ContinuousMap.ext e.apply_symm_apply
  refine ⟨q,r,?_,?_,fun y => e.symm_apply_eq.mpr (Disk.homeo_lower x y).symm,?_⟩
  · rw [qr]
    exact ContinuousMap.HomotopicRel.refl _
  · rw [rq]
    exact ContinuousMap.HomotopicRel.refl _
  intro μ
  obtain ⟨v,hv,hg,hs⟩ := positive.2 μ
  have bij (k : ℕ) : Function.Bijective (pull r k) :=
    ((ordinaryCohomologyFunctor ℤ ℤ (k : ℤ)).mapIso
      (TopCat.isoOfHomeo e).op).toLinearEquiv.bijective
  refine ⟨pull r 2 v,?_,?_,?_⟩
  · simpa only [Function.comp_def,map_zsmul] using (bij 2).comp hg
  · erw [squarePull]
    simpa only [Gen,Function.comp_def,map_zsmul] using! (bij 4).comp hs
  · have hv' : pull q 2 (pull r 2 v) = v := by
      rw [pullComp]
      unfold pull
      rw [rq]
      exact ConcreteCategory.congr_hom
        ((ordinaryCohomologyFunctor ℤ ℤ (2 : ℤ)).map_id (Opposite.op (cp HHopf.p x).space)) v
    rw [hv']
    exact hv

namespace Degrees
open P202Specs.SingularChains P202Specs.UniversalCoefficientsCohomology

abbrev T := C1_1.Spec.Sphere 3
abbrev W := TopCat.of T
abbrev M := (HDiskClass.Spec.H 3).obj W
abbrev ev := evaluation ℤ ℤ (ordinaryComplex ℤ ℤ W) (3 : ℤ)

lemma evalBijective : Function.Bijective ev := by
  let C := ordinaryComplex ℤ ℤ W
  have h := (P202.SingularDegreeZero.reducedPositiveIso ℤ ℤ W 2 (by decide)).isZero_iff.mp
    ((P202.SpheresDisks.sphereHomology ℤ ℤ 3 2).2 (by decide))
  have : Subsingleton (C.homology (previousDegree 3)) := ModuleCat.subsingleton_of_isZero h
  have : Module.Free ℤ (C.homology (previousDegree 3)) := Module.Free.of_subsingleton _ _
  let j := previousDegree 3
  let P := AlgebraicExt.resolutionFamily ℤ (C.homology j)
  have : Subsingleton (actualExt ℤ ℤ C j) :=
    P103.Ch11.VanishingAndFlatness.ext_projective ℤ (C.homology j) ℤ
      Module.Projective.of_free P.val P.property 0
  obtain ⟨_,_,_,ex,surj,_⟩ := (P202.UniversalCoefficientsCohomology.all_degrees ℤ ℤ).1 W 3
  refine ⟨(injective_iff_map_eq_zero ev).mpr ?_,surj⟩
  intro a ha
  obtain ⟨b,rfl⟩ := (ex a).mp ha
  rw [show b = 0 from Subsingleton.elim _ _,map_zero]

lemma dualGenerator (d : M ≃ₗ[ℤ] ℤ) :
    ∃ a : H ℤ W 3, Gen a ∧ ev a = d.toLinearMap := by
  obtain ⟨a,ha⟩ := evalBijective.2 d.toLinearMap
  refine ⟨a,⟨?_,?_⟩,ha⟩
  · intro i j e
    have h := congrArg (fun z => ev z (d.symm 1)) e
    dsimp only at h
    erw [map_zsmul,map_zsmul,ha] at h
    simp only [LinearMap.smul_apply, LinearEquiv.coe_coe] at h
    change i • d (d.symm 1) = j • d (d.symm 1) at h
    simpa using h
  · intro b
    refine ⟨ev b (d.symm 1),evalBijective.1 ?_⟩
    rw [map_zsmul,ha]
    ext z
    have hz : z = d z • d.symm 1 := by apply d.injective; simp
    change ev b (d.symm 1) • d z = ev b z
    conv => rhs; rw [hz,map_zsmul]
    exact mul_comm _ _


lemma degreeOnSphere (d : M ≃ₗ[ℤ] ℤ) (a : H ℤ W 3) (ha : Gen a)
    (hd : ev a = d.toLinearMap) (f : C(T,T)) (k : ℤ) :
    hPullback ℤ (TopCat.ofHom f) 3 a = k • a ↔
      d ((HDiskClass.Spec.H 3).map (TopCat.ofHom f) (d.symm 1)) = k := by
  obtain ⟨m,hm⟩ := ha.2 (hPullback ℤ (TopCat.ofHom f) 3 a)
  have hn := ProjectiveRing.DualLine.nat_eval (TopCat.ofHom f) 3 a (d.symm 1)
  change ev (hPullback ℤ (TopCat.ofHom f) 3 a) (d.symm 1) =
    ev a ((HDiskClass.Spec.H 3).map (TopCat.ofHom f) (d.symm 1)) at hn
  erw [← hm,map_zsmul,hd] at hn
  change m • d (d.symm 1) = d ((HDiskClass.Spec.H 3).map (TopCat.ofHom f) (d.symm 1)) at hn
  rw [d.apply_symm_apply,zsmul_eq_mul,Int.cast_id,mul_one] at hn
  rw [← hm,← hn]
  exact ha.1.eq_iff

def conjugate {x : S} (e : S ≃ₜ T) (g : BasedMap (source x) (source x)) :
    PointedMap T T (e x) (e x) :=
  ⟨(e : C(S,T)).comp (g.hom.comp (e.symm : C(T,S))),
    congrArg e ((congrArg g.hom (e.symm_apply_apply x)).trans g.point_eq)⟩

lemma transportDegree {x : S} (e : S ≃ₜ T) (d : M ≃ₗ[ℤ] ℤ)
    (g : BasedMap (source x) (source x)) (k : ℤ) :
    Degree g k ↔ d ((HDiskClass.Spec.H 3).map (TopCat.ofHom (conjugate e g).map)
      (d.symm 1)) = k := by
  obtain ⟨a,ha,hd⟩ := dualGenerator d
  let j : BasedMap (source x) (based T (e x)) := ⟨(e : C(S,T)),rfl⟩
  let c : BasedMap (based T (e x)) (based T (e x)) :=
    ⟨(conjugate e g).map,(conjugate e g).point⟩
  have hj : Function.Bijective (pull j 3) :=
    ((ordinaryCohomologyFunctor ℤ ℤ (3 : ℤ)).mapIso (TopCat.isoOfHomeo (X := TopCat.of S) (Y := W) e).op).toLinearEquiv.bijective
  have hgen : Gen (pull j 3 a) := by
    simpa only [Gen,Function.comp_def,map_zsmul] using! hj.comp ha
  have comm : c.comp j = j.comp g := by
    apply BasedMap.ext
    intro z
    exact congrArg (fun w => e (g w)) (e.symm_apply_apply z)
  refine Iff.trans ?_ (degreeOnSphere d a ha hd (conjugate e g).map k)
  change Degree g k ↔ pull c 3 a = k • a
  have hc : pull j 3 (pull c 3 a) = pull g 3 (pull j 3 a) := by
    rw [pullComp,comm,pullComp]
  constructor
  · intro h
    apply hj.1
    rw [hc,map_zsmul,h]
  · intro h b
    obtain ⟨i,rfl⟩ := hgen.2 b
    change pull g 3 (i • pull j 3 a) = k • (i • pull j 3 a)
    rw [map_zsmul,← hc,h,map_zsmul,smul_comm]


abbrev induced {x : S} (g : BasedMap (source x) (source x)) :=
  higherInduced 2 (⟨g.hom,g.point_eq⟩ : PointedMap S S x x)

lemma represent (x : S) (e : S ≃ₜ T) (q : CubeMap 3 (e x))
    (hq : C2_6.Spec.presentation (n := 1) q)
    (u : HigherPi 3 S x)
    (hu : higherInduced 2 (⟨(e : C(S,T)),rfl⟩ : PointedMap S T x (e x)) u = cubeClass q)
    (v : HigherPi 3 S x) : ∃ g : BasedMap (source x) (source x), induced g u = v := by
  let j : PointedMap S T x (e x) := ⟨(e : C(S,T)),rfl⟩
  obtain ⟨U,hU,_,su,_⟩ := HCubeSphere.descent 2 (e x) q.val hq.1 hq.2.1 hq.2.2 S x
  obtain ⟨b,hb⟩ := su v
  refine ⟨⟨b.map.comp (e : C(S,T)), b.point⟩,?_⟩
  change higherInduced 2 (b.comp j) u = v
  rw [P202.Topology.higherInduced_comp,MonoidHom.comp_apply]
  change higherInduced 2 j u = _ at hu
  rw [hu,← hb]
  exact congrArg cubeClass (show cubeMap b q = U b from Subtype.ext (hU b).symm)

lemma sourceDegree (x : S) :
    (∃ a : H ℤ (TopCat.of S) 3, Gen a) ∧
    ∃ u : HigherPi 3 S x, Function.Bijective (fun k : ℤ => u ^ k) ∧
      (∀ k, ∃ g : BasedMap (source x) (source x), Degree g k) ∧
      ∀ (g : BasedMap (source x) (source x)) k, Degree g k ↔ induced g u = u ^ k := by
  obtain ⟨e⟩ := HHopf.sphere3
  obtain ⟨q,hq⟩ := (C2_6.degree 1 (e x)).1
  obtain ⟨d,D,hd,hD⟩ := (C2_6.degree 1 (e x)).2 q hq
  let j : PointedMap S T x (e x) := ⟨(e : C(S,T)),rfl⟩
  let E := higherInduced 2 j
  have hE : Function.Bijective E :=
    (P202.Topology.homeomorph_weakHomotopyEquivalence e).2 2 x
  obtain ⟨u,hu⟩ := hE.2 (cubeClass q)
  let val := fun v : HigherPi 3 S x => D (Additive.ofMul (E v))
  have hv : Function.Bijective val := D.bijective.comp (Additive.ofMul.bijective.comp hE)
  have h (k : ℤ) : val (u ^ k) = k := by
    unfold val
    rw [map_zpow,hu,ofMul_zpow,map_zsmul,hd]
    simp
  have test (g : BasedMap (source x) (source x)) (k : ℤ) :
      Degree g k ↔ induced g u = u ^ k := by
    have eq : E (induced g u) = higherInduced 2 (conjugate e g) (cubeClass q) := by
      rw [← hu]
      let G : PointedMap S S x x := ⟨g.hom,g.point_eq⟩
      have he : j.comp G = (conjugate e g).comp j := by
        suffices ∀ a b : PointedMap S T x (e x), a.map = b.map → a = b by
          apply this
          apply ContinuousMap.ext
          intro z
          exact congrArg (fun w => e (g w)) (e.symm_apply_apply z).symm
        rintro ⟨_,_⟩ ⟨_,_⟩ h'
        cases h'
        rfl
      change ((higherInduced 2 j).comp (higherInduced 2 G)) u =
        ((higherInduced 2 (conjugate e g)).comp (higherInduced 2 j)) u
      rw [← P202.Topology.higherInduced_comp,he,P202.Topology.higherInduced_comp]
    rw [transportDegree e d,← hD]
    conv => rhs; rw [← hv.1.eq_iff,h]
    unfold val
    rw [eq]
    rfl
  refine ⟨?_,u,⟨fun i l hil => (h i).symm.trans ((congrArg val hil).trans (h l)),
    fun a => ⟨val a,hv.1 (h (val a))⟩⟩,?_,test⟩
  · obtain ⟨a,ha,_⟩ := dualGenerator d
    let b := ((ordinaryCohomologyFunctor ℤ ℤ (3 : ℤ)).mapIso
      (TopCat.isoOfHomeo (X := TopCat.of S) (Y := W) e).op).toLinearEquiv
    refine ⟨b a,?_⟩
    simpa only [Gen,Function.comp_def,map_zsmul] using! b.bijective.comp ha
  · intro k
    obtain ⟨g,hg⟩ := represent x e q hq u hu (u ^ k)
    exact ⟨g,(test g k).mpr hg⟩

end Degrees
open Degrees

theorem classification : HopfSpec.classification := by
  intro p hp x
  obtain ⟨gen,u,hu,realize,test⟩ := sourceDegree x
  have hi := inducedBijective hp x
  refine ⟨gen,u,hu,?_,realize,test,?_⟩
  · simpa only [Function.comp_def,map_zpow] using hi.comp hu
  intro f
  obtain ⟨g,hg⟩ := factorization hp f
  obtain ⟨k,hk⟩ := hu.2 (induced g u)
  refine ⟨k,⟨g,(test g k).mpr hk.symm,hg⟩,?_⟩
  rintro l ⟨b,hl,hb⟩
  apply hu.1
  change u ^ l = u ^ k
  change u ^ k = induced g u at hk
  rw [hk,← (test b l).mp hl]
  apply hi.1
  let P := C1_8.Spec.proj p x
  let G : PointedMap S S x x := ⟨g.hom,g.point_eq⟩
  let B' : PointedMap S S x x := ⟨b.hom,b.point_eq⟩
  have eq := P202.Topology.higherBasedHomotopy 2 S L x (p x)
    (P.comp B') (P.comp G) (hb.symm.trans hg)
  rw [P202.Topology.higherInduced_comp,P202.Topology.higherInduced_comp] at eq
  exact DFunLike.congr_fun eq u

namespace Inv
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open P202Specs.CohomologyPairs P202Specs.RelativeSingularChains P202Specs.ChainLES
open OrdinarySpec Ordinary
variable {X Y : BasedSpace.{0}}
abbrev D (n : ℕ) := (contra.{0,0} ℤ) ⋙ homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℤ) (n : ℤ)
abbrev R (X : BasedSpace.{0}) (n : ℕ) := (D n).obj (op (red X))
abbrev inc (X : BasedSpace.{0}) (n : ℕ) := (D n).map (projection sing (pt X)).op
abbrev act (f : BasedMap X Y) (n : ℕ) := (D n).map (push f).op

lemma isoFirst {S : ShortComplex (CochainComplex (ModuleCat ℤ) ℤ)}
    (h : S.ShortExact) (n : ℤ) (a : IsZero (S.X₃.homology (n-1)))
    (b : IsZero (S.X₃.homology n)) : IsIso (homologyMap S.f n) := by
  have : Mono (homologyMap S.f n) := (h.homology_exact₁ (n-1) n (by simp)).mono_g
    (a.eq_of_src _ _)
  have : Epi (homologyMap S.f n) := (h.homology_exact₂ n).epi_f (b.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

lemma isoLast {S : ShortComplex (CochainComplex (ModuleCat ℤ) ℤ)}
    (h : S.ShortExact) (n : ℤ) (a : IsZero (S.X₁.homology n))
    (b : IsZero (S.X₁.homology (n+1))) : IsIso (homologyMap S.g n) := by
  have : Mono (homologyMap S.g n) := (h.homology_exact₂ n).mono_g (a.eq_of_src _ _)
  have : Epi (homologyMap S.g n) := (h.homology_exact₃ n (n+1) (by simp)).epi_f
    (b.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

abbrev absH (Z : TopCat.{0}) (n : ℕ) := (ordinaryCohomologyFunctor ℤ ℤ (n : ℤ)).obj (op Z)

lemma cpZero {Z : TopCat.{0}} {m : ℕ} (e : Z ≃ₜ P202.ComplexProjective.Space m)
    (n : ℕ) (h : ¬ ∃ i ≤ m, n = 2*i) : IsZero (absH Z n) :=
  ((ordinaryCohomologyFunctor ℤ ℤ (n : ℤ)).mapIso
    (TopCat.isoOfHomeo (X := Z) (Y := TopCat.of (P202.ComplexProjective.Space m)) e).op).isZero_iff.mp
      ((P202.ComplexProjectiveRing.groups m n).2 h)

lemma incIso (X : BasedSpace.{0}) (n : ℕ) (hn : 2 ≤ n) : IsIso (inc X n) := by
  let Z := (pt X).sub
  letI : Subsingleton Z := inferInstanceAs (Subsingleton (↥({X.point} : Set X)))
  letI : Nonempty Z := ⟨⟨X.point,rfl⟩⟩
  obtain ⟨p⟩ := P202.ComplexProjective.pointCase
  let b : Z ≃ₜ PUnit := ⟨⟨fun _ => PUnit.unit,fun _ => Classical.choice ‹Nonempty Z›,fun _ => Subsingleton.elim _ _,fun _ => Subsingleton.elim _ _⟩,continuous_const,continuous_const⟩
  let e := b.trans p.symm
  apply isoFirst (shortExact_of_degreewise_shortExact _
    (P202.CohomologyPairs.short_exact ℤ ℤ (pt X))) (n : ℤ)
  · rw [← Nat.cast_pred (by omega : 0 < n)]
    exact cpZero (Z := Z) e (n-1) (by rintro ⟨i,hi,he⟩; omega)
  · exact cpZero (Z := Z) e n (by rintro ⟨i,hi,he⟩; omega)

lemma nat (f : BasedMap X Y) (n : ℕ) :
    act f n ≫ inc X n = inc Y n ≫ (ordinaryCohomologyFunctor ℤ ℤ (n : ℤ)).map
      (TopCat.ofHom f.hom).op := by
  change (D n).map _ ≫ (D n).map _ = (D n).map _ ≫ (D n).map (sing.map (TopCat.ofHom f.hom)).op
  rw [← Functor.map_comp,← Functor.map_comp,← op_comp,← op_comp]
  exact (D n).congr_map (congrArg Quiver.Hom.op (projection_map sing
    (P := pt X) (Q := pt Y) ⟨TopCat.ofHom f.hom,by rintro _ rfl; exact f.point_eq⟩))

lemma bij {n : ℕ} (hn : 2 ≤ n) (f : BasedMap X Y)
    (hi : IsIso (act f n)) : Function.Bijective (pull f n) := by
  have := incIso X n hn
  have := incIso Y n hn
  have h : IsIso (act f n ≫ inc X n) := by infer_instance
  rw [nat] at h
  let t := (ordinaryCohomologyFunctor ℤ ℤ (n : ℤ)).map (TopCat.ofHom f.hom).op
  have := IsIso.of_isIso_comp_left (inc Y n) t
  exact (asIso t).toLinearEquiv.bijective

abbrev Q (f : BasedMap X Y) := (coneSeq f).X₃

lemma projectionIso (f : BasedMap X Y) (C : Spaces.basedCells X) (n : ℕ) :
    IsIso ((D n).map (coneProjection f).op) := by
  letI := C.val
  obtain ⟨d,hd⟩ := coneGood f C
  obtain ⟨e,he⟩ := coneCokernel f (coneClosed f).isEmbedding
  rw [← he,op_comp,Functor.map_comp]
  have h := (collapseIso f d hd ℤ).2
  have : IsIso ((D n).map (relativeMap sing (collapseMap f)).op) := by
    change IsIso (homologyMap ((contra ℤ).map (relativeMap sing (collapseMap f)).op) (n : ℤ))
    infer_instance
  infer_instance

lemma zeroL (p : C(S,L)) (x : S) (n : ℕ) (hn : 2 < n) :
    IsZero (R (target p x) n) := by
  have := incIso (target p x) n (by omega)
  exact (asIso (inc (target p x) n)).isZero_iff.mpr
    (cpZero (Z := (target p x).space) (complexEquiv 1).symm n (by rintro ⟨i,hi,h⟩; omega))

lemma top {p : C(S,L)} {x : S} (C : Spaces.basedCells (source x))
    (f : BasedMap (source x) (target p x)) :
    Function.Bijective (pull (Cofiber.boundary f) 4) := by
  apply bij (by decide)
  unfold act
  rw [← coneProjection_eq,op_comp,Functor.map_comp]
  have := projectionIso f C 4
  have : IsIso ((D 4).map (coneSeq f).g.op) := isoFirst
    (shortExact_of_degreewise_shortExact _ (coneExact f ℤ).2.1) 4
    (zeroL p x 3 (by decide)) (zeroL p x 4 (by decide))
  infer_instance

lemma transportScalar {A B : ModuleCat ℤ} (f : A ⟶ A) (g : B ⟶ B) (e : A ⟶ B) [IsIso e]
    (eq : f ≫ e = e ≫ g) (k : ℤ) :
    (∀ a, f a = k • a) ↔ ∀ b, g b = k • b := by
  have he : Function.Bijective e := (asIso e).toLinearEquiv.bijective
  have h (a : A) : e (f a) = g (e a) := ConcreteCategory.congr_hom eq a
  constructor
  · intro ha b
    obtain ⟨a,rfl⟩ := he.2 b
    rw [← h,ha,map_zsmul]
  · intro hb a
    apply he.1
    rw [h,hb,map_zsmul]

lemma scalar (f : BasedMap X X) (k : ℤ) (n : ℕ) (hn : 2 ≤ n) :
    (∀ a, act f n a = k • a) ↔ ∀ a, pull f n a = k • a := by
  have := incIso X n hn
  exact transportScalar (act f n) _ (inc X n) (nat f n) k

lemma suspScalar (C : Spaces.basedCells X) (f : BasedMap X X) (k : ℤ)
    (h : ∀ a, pull f 3 a = k • a) : ∀ a, pull (suspMap f) 4 a = k • a := by
  let i := BasedMap.id X
  obtain ⟨_,φ,_,_,hφ,_,comm⟩ := coneMaps i i f f (fun _ => rfl)
  have sq := comm _ _ _ _ (Ordinary.coneBoundary i) (Ordinary.coneBoundary i)
    (coneProjection_eq i) (coneProjection_eq i)
  obtain ⟨_,hs,his⟩ := suspensionIso X ⟨C⟩ ℤ
  let δ := connecting hs 3 4 (by simp)
  have : IsIso δ := (his 3).2
  have hδ : δ ≫ (D 4).map φ.τ₃.op = act f 3 ≫ δ := by
    unfold act; erw [← hφ]
    exact (P202.ChainLES.naturality (((contra ℤ).mapShortComplex).map
      ((ShortComplex.opFunctor _).map φ.op)) hs hs).2.2 3 4 (by simp)
  have hq : (D 4).map (coneProjection i).op ≫ (D 4).map φ.τ₃.op =
      act (suspMap f) 4 ≫ (D 4).map (coneProjection i).op := by
    unfold act
    rw [← Functor.map_comp,← Functor.map_comp,← op_comp,← op_comp,sq]
  have := projectionIso i C 4
  have h1 := (transportScalar (act f 3) ((D 4).map φ.τ₃.op) δ hδ.symm k).mp
    ((scalar f k 3 (by decide)).mpr h)
  exact (scalar _ _ _ (by decide : 2 ≤ 4)).mp ((transportScalar (act (suspMap f) 4)
    ((D 4).map φ.τ₃.op) ((D 4).map (coneProjection i).op) hq.symm k).mpr h1)

open P202Specs.SingularChains P202Specs.UniversalCoefficientsCohomology

lemma sphereZero (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 2) :
    IsZero (absH (TopCat.of S) n) := by
  let Z := TopCat.of S
  let C := ordinaryComplex ℤ ℤ Z
  have zero (i : ℕ) (hi : 0 < i) (hi' : i ≤ 2) : IsZero (C.homology (i : ℤ)) := by
    obtain ⟨e⟩ := HHopf.sphere3
    let E := TopCat.isoOfHomeo (X := Z) (Y := P202Specs.SpheresDisks.sphere 3) e
    exact ((P202Specs.SingularChains.homologyFunctor ℤ ℤ (i : ℤ)).mapIso E).isZero_iff.mpr
      ((P202.SingularDegreeZero.reducedPositiveIso ℤ ℤ _ i hi).isZero_iff.mp
        ((P202.SpheresDisks.sphereHomology ℤ ℤ 3 i).2 (by omega)))
  let j := previousDegree n
  have : Module.Free ℤ (C.homology j) := by
    unfold j
    interval_cases n
    · obtain ⟨e⟩ := P202.SingularDegreeZero.degreeZero ℤ ℤ Z
      exact Module.Free.of_equiv e.symm
    · change Module.Free ℤ (C.homology ((1 : ℕ) : ℤ))
      have := ModuleCat.subsingleton_of_isZero (zero 1 (by decide) (by decide))
      exact Module.Free.of_subsingleton _ _
  let P := AlgebraicExt.resolutionFamily ℤ (C.homology j)
  have : Subsingleton (actualExt ℤ ℤ C j) :=
    P103.Ch11.VanishingAndFlatness.ext_projective ℤ (C.homology j) ℤ
      Module.Projective.of_free P.val P.property 0
  obtain ⟨_,_,_,ex,_⟩ := (P202.UniversalCoefficientsCohomology.all_degrees ℤ ℤ).1 Z n
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have := ModuleCat.subsingleton_of_isZero (zero n hn hn')
  have h (a : absH Z n) : a = 0 := by
    obtain ⟨b,rfl⟩ := (ex a).mp (by ext z; rw [Subsingleton.elim z 0,map_zero]; rfl)
    rw [show b = 0 from Subsingleton.elim _ _,map_zero]
  exact ⟨fun a b => (h a).trans (h b).symm⟩

lemma redZero (x : S) (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 2) :
    IsZero (R (source x) n) := by
  let A := source x
  let P := pt A
  let K := cochainSequence ℤ ℤ P
  have h : K.ShortExact := shortExact_of_degreewise_shortExact _
    (P202.CohomologyPairs.short_exact ℤ ℤ P)
  let j := (n : ℤ)-1
  let F := ordinaryCohomologyFunctor ℤ ℤ j
  let c : P.space ⟶ P.sub := TopCat.ofHom (ContinuousMap.const _ ⟨x,rfl⟩)
  have he : P.inclusion ≫ c = 𝟙 P.sub := by
    ext y
    exact y.property.symm
  have : Epi (homologyMap K.g j) := by
    change Epi (F.map P.inclusion.op)
    have e : F.map c.op ≫ F.map P.inclusion.op = 𝟙 _ := by
      rw [← F.map_comp,← op_comp,he,op_id,F.map_id]
    exact epi_of_epi_fac e
  have hj : (ComplexShape.up ℤ).Rel j (n : ℤ) := by simp [j]
  have hm : Mono (inc A n) := (h.homology_exact₁ j n hj).mono_g
    ((h.homology_exact₃ j n hj).epi_f_iff.mp (by assumption))
  exact IsZero.of_mono (inc A n) (sphereZero n hn hn')

lemma bottom {x : S} (C : Spaces.basedCells (source x)) (f : BasedMap (source x) Y) :
    Function.Bijective (pull (coneInclusion f) 2) := by
  have zero (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 2) :
      IsZero ((D (n+1)).obj (op (Q f))) := by
    have := projectionIso f C (n+1)
    let i := BasedMap.id (source x)
    have := projectionIso i C (n+1)
    obtain ⟨_,hs,his⟩ := suspensionIso (source x) ⟨C⟩ ℤ
    let δ := connecting hs (n : ℤ) (n+1) (by simp)
    have : IsIso δ := (his n).2
    exact (asIso ((D (n+1)).map (coneProjection f).op)).isZero_iff.mp
      ((asIso ((D (n+1)).map (coneProjection i).op)).isZero_iff.mpr
        ((asIso δ).isZero_iff.mp (redZero x n hn hn')))
  apply bij (by decide)
  exact isoLast (shortExact_of_degreewise_shortExact _ (coneExact f ℤ).2.1) 2
    (zero 1 (by decide) (by decide)) (zero 2 (by decide) (by decide))

section
open scoped RealInnerProductSpace
open P202.Cellular Set Topology
lemma moveCells {U : Type} [TopologicalSpace U] [CWStructure U]
    (e : U ≃ₜ S) (a : Cell U 0) (z : OpenDisk 0) :
    Nonempty (Spaces.basedCells (source (e (interiorMap U 0 a z)))) := by
  letI : CellStructure S := ⟨Cell U,fun n c => (e : C(U,S)).comp (characteristic U n c)⟩
  have mem (n) (c : Cell U n) (u : U) : e u ∈ openCell S n c ↔ u ∈ openCell U n c := by
    exact ⟨fun ⟨v,h⟩ => ⟨v,e.injective h⟩,fun ⟨v,h⟩ => ⟨v,congrArg e h⟩⟩
  suffices h : ∃ C : CWStructure S, C.toCellStructure = (inferInstance : CellStructure S) by
    obtain ⟨C,hC⟩ := h
    refine ⟨C,?_⟩
    change ∃ i : @Cell S _ C.toCellStructure 0, _ ∈ @openCell S _ C.toCellStructure 0 i
    rw [hC]
    exact ⟨a,z,rfl⟩
  refine ⟨P202.Topology.cwStructureOfWeak (X := S) ?_ ?_ ?_ ?_ ?_ ?_,rfl⟩
  · exact fun n c => e.isEmbedding.comp (CWStructure.interior_embedding n (X := U) c)
  · intro i hi j hj h
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,rfl⟩ := e.surjective x
    exact disjoint_left.mp (CWStructure.disjoint_interiors (X := U) hi hj h)
      ((mem _ _ _).mp hx) ((mem _ _ _).mp hy)
  · apply eq_univ_of_forall
    intro x
    obtain ⟨u,rfl⟩ := e.surjective x
    have hu := (CWStructure.cover (X := U)).symm ▸ (mem_univ u)
    simp only [mem_iUnion] at hu ⊢
    obtain ⟨n,c,h⟩ := hu
    exact ⟨n,c,(mem _ _ _).mpr h⟩
  · intro n c x hx
    have h := CWStructure.boundary_lands (X := U) n c hx
    simp only [skeletonLT,mem_iUnion] at h ⊢
    obtain ⟨m,hm,b,hb⟩ := h
    exact ⟨m,hm,b,(mem m b _).mpr hb⟩
  · intro n c
    obtain ⟨F,hF⟩ := CWStructure.closure_finite (X := U) n c
    refine ⟨F,?_⟩
    rintro _ ⟨v,rfl⟩
    have h := hF (show characteristic U n c v ∈ closedCell U n c from ⟨v,rfl⟩)
    simp only [mem_iUnion] at h ⊢
    obtain ⟨d,hd,h⟩ := h
    exact ⟨d,hd,(mem _ _ _).mpr h⟩
  · intro B
    rw [← e.isClosed_preimage, CWStructure.weak_topology (X := U)]
    rfl

lemma cells (x : S) : Nonempty (Spaces.basedCells (source x)) := by
  obtain ⟨e⟩ := HHopf.sphere3
  obtain ⟨C,_,hz,ht⟩ := C4_7.sphereCells (r := 2) e
  letI := C
  obtain ⟨t⟩ := ht
  have h := CWStructure.boundary_lands (X := S) 3 t.default
    (mem_univ (Spaces.sphere 2).point)
  simp only [skeletonLT,mem_iUnion] at h
  obtain ⟨n,hn,c,_⟩ := h
  have hn0 : n = 0 := by
    by_contra h
    exact (hz n h (by omega)).false c
  subst n
  let z : OpenDisk 0 := ⟨0,by simp⟩
  let b := interiorMap S 0 c z
  let R := (ℝ ∙ ((e b).val - (e x).val))ᗮ.reflection
  let r : C1_1.Spec.Sphere 3 ≃ₜ C1_1.Spec.Sphere 3 := R.toHomeomorph.subtype (fun v => by
    change v ∈ Metric.sphere _ _ ↔ R v ∈ Metric.sphere _ _
    simp)
  have hr : r (e b) = e x := Subtype.ext (Submodule.reflection_sub
    ((norm_eq_of_mem_sphere (e b)).trans (norm_eq_of_mem_sphere (e x)).symm))
  have g := moveCells ((e.trans r).trans e.symm) c z
  change Nonempty (Spaces.basedCells (source (e.symm (r (e b))))) at g
  rwa [hr,e.symm_apply_apply] at g
end

open scoped unitInterval
private abbrev clip := Set.projIcc (0 : ℝ) 1 zero_le_one
private lemma clipZero : clip 0 = 0 := Set.projIcc_val _ (0 : I)
private lemma clipOne : clip 1 = 1 := Set.projIcc_val _ (1 : I)

lemma coneComparison (f p : BasedMap X Y) (g : BasedMap X X)
    (h : f.hom.HomotopicRel (p.comp g).hom {X.point}) :
    ∃ c : BasedMap (mappingCone f) (mappingCone p),
      c.comp (coneInclusion f) = coneInclusion p ∧
      ∀ b, pull ((Cofiber.boundary p).comp c) 4 b =
        pull ((suspMap g).comp (Cofiber.boundary f)) 4 b := by
  obtain ⟨H⟩ := h
  let v (t : I) (a : X) := if 2*(t:ℝ) ≤ 1 then
    coneInclusion p (H (clip (2*(t:ℝ)),a)) else
      coneCylinder p (clip (2*(t:ℝ)-1),g a)
  have vc : Continuous (fun z : I × X => v z.1 z.2) := by
    unfold v
    apply Continuous.if_le
    · exact (coneInclusion p).hom.continuous.comp (H.continuous.comp
        ((continuous_projIcc.comp (by fun_prop)).prodMk continuous_snd))
    · exact (coneCylinder p).continuous.comp ((continuous_projIcc.comp (by fun_prop)).prodMk
        (g.hom.continuous.comp continuous_snd))
    · fun_prop
    · fun_prop
    · rintro ⟨t,a⟩ he
      change 2*(t:ℝ) = 1 at he
      dsimp only
      rw [he,clipOne,sub_self,clipZero,coneCylinder_zero,H.apply_one]
      rfl
  let c := Cofiber.glue f (coneInclusion p) ⟨_,vc⟩
    (by intro a; change v 0 a = _; simp [v])
    (by intro a; change v 1 a = _; norm_num [v])
    (by
      intro t
      change v t X.point = _
      unfold v
      split
      · rw [H.eq_fst _ (Set.mem_singleton X.point),f.point_eq]
        rfl
      · rw [g.point_eq,coneCylinder_point])
  refine ⟨c,rfl,?_⟩
  let r (s t : I) := clip ((1+(s:ℝ))*(t:ℝ)-s)
  let w : C(I × I × X,suspension X) :=
    ⟨fun z => suspMk X (r z.1 z.2.1) (g z.2.2),
      (continuous_suspMk X).comp (((show Continuous clip from continuous_projIcc).comp (by fun_prop)).prodMk
        (g.hom.continuous.comp continuous_snd.snd))⟩
  let F := Cofiber.family f (ContinuousMap.const _ (suspension X).point) w
    (by
      intro s a
      have hr : r s 0 = 0 := Set.projIcc_of_le_left _ (by simp [s.property.1])
      change suspMk X (r s 0) (g a) = _
      rw [hr,Cofiber.susZero]; rfl)
    (by
      intro s a
      have hr : r s 1 = 1 := Set.projIcc_of_right_le _ (by simp)
      change suspMk X (r s 1) (g a) = _
      rw [hr,Cofiber.susOne]; rfl)
    (by
      intro s t
      change suspMk X (r s t) (g X.point) = _
      rw [g.point_eq,Cofiber.susPt]; rfl)
  let u := (suspMap g).comp (Cofiber.boundary f)
  let l := (Cofiber.boundary p).comp c
  have h0 (z) : F (0,z) = u z := by
    induction z using Cofiber.coneInd f with
    | l y => exact (suspMap g).point_eq.symm
    | r t a =>
      change suspMk X (r 0 t) (g a) = suspMk X t (g a)
      have hr : r 0 t = t := by
        change clip ((1+(0:ℝ)) * (t:ℝ) - 0) = t
        rw [add_zero,one_mul,sub_zero]
        exact Set.projIcc_val _ t
      rw [hr]
  have h1 (z) : F (1,z) = l z := by
    induction z using Cofiber.coneInd f with
    | l y => rfl
    | r t a =>
      change suspMk X (r 1 t) (g a) = Cofiber.boundary p (v t a)
      unfold v
      split
      · rename_i ht
        have hr : r 1 t = 0 := Set.projIcc_of_le_left _ (by
          change (1+(1:ℝ)) * (t:ℝ) - 1 ≤ 0; linarith)
        rw [hr,Cofiber.susZero]; rfl
      · have hr : r 1 t = clip (2*(t:ℝ)-1) := by norm_num [r]
        rw [hr]; rfl
  let J : u.hom.Homotopy l.hom := ⟨F,h0,h1⟩
  intro b
  exact ConcreteCategory.congr_hom ((P202.CohomologyPairs.homotopy_invariant ℤ ℤ).1
    (f := TopCat.ofHom u.hom) (g := TopCat.ofHom l.hom) J 4).symm b

lemma generator (f : BasedMap X Y) (n : ℕ) (a : H ℤ Y.space n)
    (hf : Function.Bijective (pull f n)) :
    Gen (pull f n a) ↔ Gen a := by
  have eq : (fun k : ℤ => k • pull f n a) = (pull f n) ∘ (fun k : ℤ => k • a) :=
    funext fun k => (map_zsmul _ k a).symm
  unfold Gen
  rw [eq]
  exact hf.of_comp_iff' _

end Inv

theorem invariant : HopfSpec.invariant := by
  intro p hp x μ
  obtain ⟨C⟩ := Inv.cells x
  obtain ⟨_,_,_,_,_,hv⟩ := cone p hp x
  obtain ⟨a,ha,hs,_⟩ := hv μ
  let P := eta p x
  obtain ⟨b,hb⟩ := (Inv.top C P).2 (square μ a)
  have gen : Gen b := (Inv.generator _ 4 b (Inv.top C P)).mp (hb.symm ▸ hs)
  refine ⟨b,gen,?_⟩
  intro g k hg f h
  obtain ⟨c,hi,hc⟩ := Inv.coneComparison f P g h
  have lower : pull (coneInclusion f) 2 (pull c 2 a) = pull (coneInclusion P) 2 a := by
    rw [pullComp,hi]
  have gl : Gen (pull (coneInclusion f) 2 (pull c 2 a)) := by
    rw [lower]
    exact (Inv.generator _ _ _ (Inv.bottom C P)).mpr ha
  refine ⟨Cofiber.boundary f,pull c 2 a,Ordinary.coneBoundary f,
    (Inv.generator _ _ _ (Inv.bottom C f)).mp gl,gl,
    (Inv.generator _ _ _ (Inv.top C f)).mpr gen,?_⟩
  have hk := Inv.suspScalar C g k hg b
  erw [squarePull,← hb,pullComp,hc,← pullComp,hk,map_zsmul]

end IndexGeometry.TOP05.Hopf
