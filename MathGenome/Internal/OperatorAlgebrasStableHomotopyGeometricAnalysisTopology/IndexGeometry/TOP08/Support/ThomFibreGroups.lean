import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThomFibreGroups
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularDegrees
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Topology
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.GoodPairQuotient
open JointGeometry.Spectra.Specs P202.Cellular P202Specs.CellularChains P202.Homology
open IndexGeometry.TOP05 IndexGeometry.TOP08.ThomFamily
open scoped unitInterval
universe u
namespace IndexGeometry.TOP08.ThomFibreGroups
open private sectionOfRetract from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false


private lemma retractZero {K L : OrdinarySpec.Ch.{u}} (f : K ⟶ L) (g : L ⟶ K)
    (n : ℤ) (h : homologyMap (f ≫ g) n = homologyMap (𝟙 K) n)
    (hz : IsZero (L.homology n)) : IsZero (K.homology n) := by
  rw [homologyMap_comp, homologyMap_id, hz.eq_of_tgt (homologyMap f n) 0, zero_comp] at h
  rw [IsZero.iff_id_eq_zero]
  exact h.symm

-- Only the composite on A is needed. The homotopy fixes the cone vertex.
private lemma transfer {A B : TopCat.{u}} (a : C(A,pt.{u})) (b : C(B,pt.{u}))
    (e : ContinuousMap.HomotopyEquiv A B) (n : ℤ)
    (F : ThomFamilySpec.functorial.{u}) (T : ThomFamilySpec.homotopy.{u})
    (hz : IsZero (R (space b) n)) : IsZero (R (space a) n) := by
  let s : Square a b := ⟨e.toFun,.id _,fun _ => Subsingleton.elim _ _⟩
  let t : Square b a := ⟨e.invFun,.id _,fun _ => Subsingleton.elim _ _⟩
  obtain ⟨L⟩ := e.left_inv
  obtain ⟨H⟩ := T (t.comp s) (identity a) L (.refl (.id _))
    (fun _ _ => Subsingleton.elim _ _)
  let P := Ordinary.pt (space a)
  let m (f : BasedMap (space a) (space a)) : P ⟶ P :=
    ⟨TopCat.ofHom f.hom, by rintro _ (rfl : _ = (space a).point); exact f.point_eq⟩
  have hh : P202Specs.PrismHomotopy.PairHomotopy (m (t.comp s).map) (m (identity a).map) :=
    ⟨H.toHomotopy, by
      rintro i ⟨x,hx⟩
      exact (H.eq_fst i hx).trans (by change x = (space a).point at hx; rw [hx]; exact BasedMap.point_eq _)⟩
  obtain ⟨_,_,h,_⟩ := JointTopology.Singular.relative ℤ ℤ hh
  apply retractZero (OrdinarySpec.push s.map) (OrdinarySpec.push t.map) n _ hz
  rw [Ordinary.push_comp, ← F.2 s t]
  have he := h.symm.homologyMap_eq n
  change homologyMap (OrdinarySpec.push (t.comp s).map) n =
    homologyMap (OrdinarySpec.push (identity a).map) n at he
  rw [F.1 a] at he
  refine he.trans ?_
  change homologyMap ((relativeFunctor OrdinarySpec.sing).map (𝟙 P)) n = _
  rw [CategoryTheory.Functor.map_id]
  rfl

private lemma quotientZero (D : Data.{u}) (n : ℤ)
    (h : IsZero (relativeHomology ℤ ℤ D.pair n)) :
    IsZero (relativeHomology ℤ ℤ (quotientPair D.pair) n) := by
  let g := quotientPairMap D.pair
  have hn : QuasiIso (relativeMap (chainFunctor ℤ ℤ) g) := by
    rw [quasiIso_iff]
    intro j
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
      (P202.GoodPairQuotient.relative_quotient_isIso_conditional
        P202.Excision.isomorphism P202.Excision.naturality ℤ D j)
  have hq : QuasiIso ((P202.CohomologyExcisionMV.relativeExtensionIso ℤ D.pair).hom ≫
      relativeMap OrdinarySpec.sing g) := by
    rw [P202.CohomologyExcisionMV.relativeExtensionIso_natural ℤ g]
    infer_instance
  have hi : QuasiIso (relativeMap OrdinarySpec.sing g) :=
    (quasiIso_iff_comp_left _ _).mp hq
  exact (asIso (homologyMap (relativeMap OrdinarySpec.sing g) n)).isZero_iff.mp h

private lemma discreteZero (X : BasedSpace.{u}) [DiscreteTopology X]
    (n : ℤ) (hn : n ≠ 0) : IsZero (R X n) := by
  let P := Ordinary.pt X
  let s : P.space ⟶ P.sub := TopCat.ofHom (ContinuousMap.const _ ⟨X.point,rfl⟩)
  obtain ⟨r,hr,_⟩ := sectionOfRetract P s (by
    ext x
    exact (show x.val = X.point from x.property).symm)
  exact retractZero r (projection OrdinarySpec.sing P) n (by rw [hr])
    (P202.SingularDegreeZero.totallyDisconnectedHomology ℤ ℤ X.space n hn)

private lemma pairRetract (X : BasedSpace.{u}) (Q : Pair.{u})
    (f : Ordinary.pt X ⟶ Q) (g : Q ⟶ Ordinary.pt X)
    (h : ∀ x, g.map (f.map x) = x) (n : ℤ)
    (hz : IsZero (relativeHomology ℤ ℤ Q n)) : IsZero (R X n) := by
  have he : f ≫ g = 𝟙 _ := by
    apply PairMap.ext
    exact TopCat.hom_ext (ContinuousMap.ext h)
  let F := relativeFunctor OrdinarySpec.sing
  apply retractZero (F.map f) (F.map g) n _ hz
  rw [← F.map_comp, he, F.map_id]

private abbrev S (k : ℕ) := ULift.{u} (Sphere k)
private abbrev D (k : ℕ) := ULift.{u} (Disk k)
private abbrev arrow (k : ℕ) : C(TopCat.of (S.{u} k),pt.{u}) := .const _ PUnit.unit
private abbrev c (k : ℕ) := plusMap (arrow.{u} k)
private abbrev Z (k : ℕ) := space (arrow.{u} k)
variable {k : ℕ}

private lemma snorm (x : S.{u} k) : ‖x.down.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using x.down.property

private def rad (k : ℕ) : C(I × S.{u} k,D.{u} k) where
  toFun p := ULift.up ⟨(p.1 : ℝ) • p.2.down.val, by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg p.1.property.1,
      snorm, mul_one]
    exact p.1.property.2⟩
  continuous_toFun := continuous_uliftUp.comp
    (((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd))).subtype_mk _)

private lemma rnorm (t : I) (x : S.{u} k) :
    ‖(rad k (t,x)).down.val‖ = (t : ℝ) := by
  change ‖(t : ℝ) • x.down.val‖ = _
  rw [norm_smul, Real.norm_of_nonneg t.property.1, snorm, mul_one]

-- Compactness is used only for the lifted sphere model.
private lemma radQuot (b : S.{u} k) : IsQuotientMap (rad.{u} k) := by
  apply (rad k).continuous.isClosedMap.isQuotientMap (rad k).continuous
  rintro ⟨⟨x,hx⟩⟩
  rw [Metric.mem_closedBall,dist_zero_right] at hx
  by_cases h : x = 0
  · refine ⟨(0,b), ULift.ext (Subtype.ext ?_)⟩
    exact (zero_smul ℝ b.down.val).trans h.symm
  have hn := norm_ne_zero_iff.mpr h
  let y : S.{u} k := ULift.up ⟨‖x‖⁻¹ • x, by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hn]⟩
  exact ⟨(⟨‖x‖,norm_nonneg _,hx⟩,y), ULift.ext (Subtype.ext (smul_inv_smul₀ hn x))⟩

private def cyl (k : ℕ) : C(I × S.{u} k,Z.{u} k) :=
  ⟨fun p => coneCylinder (c k) (p.1,Sum.inl p.2),
   (coneCylinder _).continuous.comp (continuous_fst.prodMk (continuous_inl.comp continuous_snd))⟩

private lemma factors (k : ℕ) : Function.FactorsThrough (cyl.{u} k) (rad k) := by
  rintro ⟨t,x⟩ ⟨s,y⟩ h
  have e : t = s := Subtype.ext ((rnorm t x).symm.trans
    ((congrArg (fun z : D k => ‖z.down.val‖) h).trans (rnorm s y)))
  subst s
  by_cases ht : (t : ℝ) = 0
  · have et : t = 0 := Subtype.ext ht
    subst t
    exact (coneCylinder_zero (c k) (Sum.inl x)).trans
      (coneCylinder_zero (c k) (Sum.inl y)).symm
  have hxy : (t : ℝ) • x.down.val = (t : ℝ) • y.down.val :=
    congrArg (fun z : D k => z.down.val) h
  have : x = y := by
    apply ULift.ext
    apply Subtype.ext
    simpa only [inv_smul_smul₀ ht] using congrArg ((t : ℝ)⁻¹ • ·) hxy
  rw [this]

-- Descend the cylinder to the disk. Its boundary goes to the cone vertex.
private def fill (b : S.{u} k) := (radQuot b).lift (cyl k) (factors k)

private lemma fill_rad (b x : S.{u} k) (t : I) :
    fill b (rad k (t,x)) = coneCylinder (c k) (t,Sum.inl x) :=
  DFunLike.congr_fun ((radQuot b).lift_comp (cyl k) (factors k)) (t,x)

private lemma fill_edge (b : S.{u} k) (x : D.{u} k) (h : ‖x.down.val‖ = 1) :
    fill b x = (Z k).point := by
  obtain ⟨⟨t,y⟩,rfl⟩ := (radQuot b).surjective x
  have he : t = 1 := Subtype.ext ((rnorm t y).symm.trans h)
  subst t
  rw [fill_rad, coneCylinder_one]
  rfl

private def descend {Y : Type u} [TopologicalSpace Y] (y q : Y)
    (p : C(I × S.{u} k,Y)) (h₀ : ∀ x, p (0,x) = y) (h₁ : ∀ x, p (1,x) = q) :
    C(Z.{u} k,Y) := by
  let l : C(Spaces.plus pt.{u}, Y) :=
    ⟨Sum.elim (fun _ => y) (fun _ => q), continuous_const.sumElim continuous_const⟩
  let r : C(I × Spaces.plus (TopCat.of (S.{u} k)), Y) :=
    ⟨(Sum.elim p (fun _ => q)) ∘ Homeomorph.prodSumDistrib,
     (p.continuous.sumElim continuous_const).comp Homeomorph.prodSumDistrib.continuous⟩
  refine ⟨Quot.lift (Sum.elim l r) ?_, continuous_quot_lift _ (l.continuous.sumElim r.continuous)⟩
  intro _ _ h
  cases h with
  | bottom x =>
    cases x with
    | inl x => exact h₀ x
    | inr => rfl
  | top x =>
    cases x with
    | inl x => exact h₁ x
    | inr => rfl
  | base => rfl

private lemma emptySphere (h : IsEmpty (S.{u} k)) (n : ℤ) (hn : n ≠ 0) :
    IsZero (R (Z.{u} k) n) := by
  let X := Spaces.plus pt.{u}
  have : DiscreteTopology X := by
    change DiscreteTopology ((PUnit : Type u) ⊕ (PUnit : Type u))
    infer_instance
  let f : C(Z.{u} k,X) := descend (Sum.inl PUnit.unit) X.point (.const _ X.point)
    (fun x => isEmptyElim x) (fun _ => rfl)
  let g := coneInclusion (c.{u} k)
  refine pairRetract _ (Ordinary.pt X) ⟨TopCat.ofHom f,?_⟩ ⟨TopCat.ofHom g.hom,?_⟩ ?_ n
    (discreteZero X n hn)
  · rintro _ (rfl : _ = (Z k).point)
    exact rfl
  · rintro _ (rfl : _ = X.point)
    exact rfl
  · change ∀ x : Z k, g (f x) = x
    refine Cofiber.coneInd (c k) ?_ ?_
    · rintro (⟨⟩|⟨⟩) <;> rfl
    · rintro t (x|⟨⟩)
      · exact isEmptyElim x
      · exact (coneCylinder_point (c k) t).symm

private abbrev Q (k : ℕ) := quotientPair (referenceDiskPair.{u} k)
private abbrev π (k : ℕ) := quotientProjection (referenceDiskPair.{u} k)

private def back (b : S.{u} k) : Q.{u} k ⟶ Ordinary.pt (Z.{u} k) := by
  have hf : ∀ x y : D.{u} k, (collapseSetoid (referenceDiskPair k)).r x y →
      fill b x = fill b y := by
    intro x y h
    rcases h with rfl | ⟨hx,hy⟩
    · rfl
    · exact (fill_edge b x hx).trans (fill_edge b y hy).symm
  refine ⟨TopCat.ofHom ⟨Quotient.lift (fill b) hf, continuous_quot_lift _ (fill b).continuous⟩, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact fill_edge b x hx

-- A retraction of pairs through the good-pair quotient suffices for vanishing.
private lemma sphereZero (b : S.{u} k) (n : ℤ) (hn : n ≠ (k : ℤ)) :
    IsZero (R (Z.{u} k) n) := by
  have hz : IsZero (relativeHomology ℤ ℤ (referenceDiskPair.{u} k) n) := by
    by_cases h : n < 0
    · exact (P202.RelativeSingularChains.ordinary_negative ℤ ℤ _ n h).2
    obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    exact (DiskBridge.referenceDiskHomology ℤ ℤ k j).2 (by omega)
  have hq : IsZero (relativeHomology ℤ ℤ (Q.{u} k) n) :=
    quotientZero (CellularDegrees.Geometry.referenceDiskGoodPairData k b.down) n hz
  let p : C(I × S.{u} k,(Q.{u} k).space) := (π k).hom.comp (rad k)
  have h₀ : ∀ x, p (0,x) = p (0,b) := by
    intro x
    apply congrArg (π k)
    apply ULift.ext
    apply Subtype.ext
    exact (zero_smul ℝ x.down.val).trans (zero_smul ℝ b.down.val).symm
  have h₁ : ∀ x, p (1,x) = p (1,b) := by
    intro x
    exact Quotient.sound (s := collapseSetoid (referenceDiskPair k))
      (show (collapseSetoid (referenceDiskPair k)).r (rad k (1,x)) (rad k (1,b)) from
        Or.inr ⟨rnorm 1 x,rnorm 1 b⟩)
  let f := descend _ _ p h₀ h₁
  refine pairRetract _ (Q k) ⟨TopCat.ofHom f,?_⟩ (back b) ?_ n hq
  · rintro _ (rfl : _ = (Z k).point)
    exact ⟨rad k (1,b),rnorm 1 b,rfl⟩
  · change ∀ x : Z k, (back b).map (f x) = x
    refine Cofiber.coneInd (c k) ?_ ?_
    · rintro (⟨⟩|⟨⟩)
      · exact (fill_rad b b 0).trans (coneCylinder_zero (c k) _)
      · exact fill_edge b _ (rnorm 1 b)
    · rintro t (x|⟨⟩)
      · exact fill_rad b x t
      · exact (fill_edge b _ (rnorm 1 b)).trans (coneCylinder_point (c k) t).symm

/-- Reduced integral homology of the fibre Thom space vanishes off rank k. -/
theorem fibreVanishing : ThomFibreGroupsSpec.fibreVanishing.{u} := by
  rintro F T k A ⟨e⟩ a n hn
  apply transfer a (arrow.{u} k) (e.trans Homeomorph.ulift.symm.toHomotopyEquiv) n F T
  cases k with
  | zero =>
    have h : IsEmpty (S.{u} 0) := by
      refine ⟨fun x => ?_⟩
      have hx := snorm x
      rw [Subsingleton.elim x.down.val 0,norm_zero] at hx
      exact zero_ne_one hx
    exact emptySphere h n (by simpa using hn)
  | succ j =>
    obtain ⟨x,hx⟩ : (Sphere (j+1)).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    exact sphereZero (ULift.up ⟨x,hx⟩) n hn

end IndexGeometry.TOP08.ThomFibreGroups
