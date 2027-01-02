import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result7_8
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_11
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_5
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Localization
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_16
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open MonoidalCategory JointTopology.Homotopy
open scoped nonZeroDivisors TensorProduct unitInterval
universe u
namespace IndexGeometry.TOP05
namespace RationalSphere
open TriangleSpec TelescopeSpec LocalizationSpec TheoriesSpec OrthogonalSpec IndexGeometry.TOP05.Sequential
open RationalSpec
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

open private sphereIdentityLoop_fibers sphereIdentityLoop_surj_or_point sphereStageCW sphereStageCW_space from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

open P202Specs.Topology
lemma stageHomeo (n : ℕ) :
    Nonempty (sphereSpectrum.{u}.stage (n+1) ≃ₜ C1_1.Spec.Sphere (n+1)) := by
  obtain ⟨p,q,hq,hb,hf,_⟩ := C1_1.spheres.{0} n
  let a := sphereIdentityLoop.{u} (n+1)
  have ht : T2Space (sphereSpectrum.{u}.stage (n+1)) := by
    rw [← sphereStageCW_space]
    exact (sphereStageCW _).hausdorff
  have ha : Function.Surjective a.val := by
    intro x
    rcases sphereIdentityLoop_surj_or_point (n+1) x with rfl|h
    · exact ⟨fun _ => 0, GenLoop.boundary a _ ⟨0,Or.inl rfl⟩⟩
    exact h
  have H := a.val.continuous.isClosedMap.isQuotientMap a.val.continuous ha
  have st : Function.FactorsThrough q a.val := by
    intro v w h
    rcases sphereIdentityLoop_fibers _ _ _ h with rfl|⟨hv,hw⟩
    · rfl
    exact ((hb _).mpr hv).trans ((hb _).mpr hw).symm
  let g := H.lift q st
  have hg (v) : g (a v) = q v := DFunLike.congr_fun (H.lift_comp q st) v
  have bij : Function.Bijective g := by
    constructor
    · intro x y
      obtain ⟨v,rfl⟩ := ha x
      obtain ⟨w,rfl⟩ := ha y
      change g (a v) = g (a w) → a v = a w
      rw [hg,hg]
      intro h
      rcases hf v w h with rfl|hv
      · rfl
      exact (GenLoop.boundary a _ ((hb _).mp hv)).trans
        (GenLoop.boundary a _ ((hb _).mp (h.symm.trans hv))).symm
    · intro x
      obtain ⟨v,rfl⟩ := hq.surjective x
      exact ⟨_,hg v⟩
  let := Function.Surjective.compactSpace a.val.continuous ha
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g bij) g.continuous⟩

def movePi {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (r : ℕ) (e : X ≃ₜ Y) (x : X) :
    HigherPi (r+1) X x ≃* HigherPi (r+1) Y (e x) := by
  let f : PointedMap X Y x (e x) := ⟨⟨e,e.continuous⟩,rfl⟩
  let g : PointedMap Y X (e x) x := ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_apply x⟩
  refine MulEquiv.ofBijective (higherInduced r f) (Function.bijective_iff_has_inverse.mpr
    ⟨higherInduced r g,?_,?_⟩)
  · intro z
    obtain ⟨b,rfl⟩ := P202.Topology.cubeClass_surjective z
    exact congrArg cubeClass (show cubeMap g (cubeMap f b) = b from
      Subtype.ext (ContinuousMap.ext fun _ => e.symm_apply_apply _))
  · intro z
    obtain ⟨b,rfl⟩ := P202.Topology.cubeClass_surjective z
    exact congrArg cubeClass (show cubeMap f (cubeMap g b) = b from
      Subtype.ext (ContinuousMap.ext fun _ => e.apply_symm_apply _))

lemma stageZero (n k : ℕ) (ho : ¬ Even (n+1)) (hn : 2 ≤ n+1) (hk : n+1 < k+2) :
    Subsingleton (Additive (Spaces.pi (k+2) (sphereSpectrum.{u}.stage (n+1))) ⊗[ℤ] ℚ) := by
  obtain ⟨e⟩ := stageHomeo.{u} n
  let X := sphereSpectrum.{u}.stage (n+1)
  let a : Spaces.pi (k+2) X ≃* HigherPi (k+2) X X.point := MulOpposite.opMulEquiv
  let b := (a.trans (movePi (k+1) e X.point)).toAdditive
  have h := ((C5_16.sphereHomotopy _ hn (e X.point)).2 k).2 (ne_of_gt hk)
    (fun he => (ho he).elim)
  exact (TensorProduct.congr b.toIntLinearEquiv (LinearEquiv.refl ℤ ℚ)).injective.subsingleton


/-- Odd stages are cofinal. Every representative may be moved to one,
so no stable range bound is needed. -/
lemma positive (j : ℤ) (hj : 0 < j) :
    Subsingleton (stablePi sphereSpectrum.{u} j ⊗[ℤ] ℚ) := by
  let D := stablePiDiagram sphereSpectrum.{u} j
  let : PreservesFilteredColimitsOfSize.{0,0} (forget AddCommGrpCat.{u}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits.{u,u} _
  suffices h : ∀ z : stablePi sphereSpectrum.{u} j ⊗[ℤ] ℚ, z = 0 from ⟨fun x y => (h x).trans (h y).symm⟩
  intro z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [ha,hb,add_zero]
  | tmul x q =>
    obtain ⟨i,y,rfl⟩ := Concrete.colimit_exists_rep D x
    let m := i + i + tailStart j + 3
    have hm : i ≤ m := by unfold m; omega
    have hs : Subsingleton (D.obj m ⊗[ℤ] ℚ) := by
      change Subsingleton (Additive (Spaces.pi (excessDegree j + m + 2)
        (sphereSpectrum.{u}.stage (tailStart j + m))) ⊗[ℤ] ℚ)
      have h : tailStart j + m = (tailStart j + i + 1)*2 + 1 := by unfold m; omega
      rw [h]
      apply stageZero
      · rintro ⟨w,hw⟩; omega
      · omega
      · unfold excessDegree tailStart m; unfold tailStart; omega
    let f := homOfLE hm
    rw [← colimit.w_apply D f y]
    let g := TensorProduct.map (colimit.ι D m).hom.toIntLinearMap
      (LinearMap.id (R := ℤ) (M := ℚ))
    change g (D.map f y ⊗ₜ[ℤ] q) = 0
    rw [Subsingleton.elim (D.map f y ⊗ₜ[ℤ] q) 0,map_zero]

lemma rationalIso {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (a : X ≃+ ℚ) (b : Y ≃+ ℚ) (f : X →+ Y) (x : X)
    (ha : a x = 1) (hb : b (f x) = 1) : Function.Bijective f := by
  let g := b.toAddMonoidHom.comp (f.comp a.symm.toAddMonoidHom)
  have hg : g 1 = 1 := by
    change b (f (a.symm 1)) = 1
    rw [← ha,a.symm_apply_apply,hb,ha]
  have he : ∀ q : ℚ, g q = q := fun q => by
    simpa [hg] using map_rat_smul g q (1 : ℚ)
  have h : f = (a.trans b.symm).toAddMonoidHom := by
    ext z
    apply b.injective
    simpa [g] using he (a z)
  rw [h]
  exact (a.trans b.symm).bijective


open Triangles (sphereSeq unitClass πfac)
local instance : L.{u}.IsLocalization convenientStableEquivalence :=
  inferInstanceAs (convenientStableEquivalence.Q.IsLocalization convenientStableEquivalence)

variable [Preadditive H.{u}]
lemma formula (hg : groups.{u} ℤ⁰ ℚ) {X A : H.{u}} (i : X ⟶ A)
    (hi : Inverts ℤ⁰ i) (j : ℤ) :
    ∃ d : ((π j).obj X ⊗[ℤ] ℚ) ≃+ (π j).obj A,
      ∀ x, d (x ⊗ₜ[ℤ] 1) = (π j).map i x := by
  obtain ⟨P,⟨α⟩,h,_⟩ := hg j
  obtain ⟨e,he⟩ := h i hi
  let a : π j ≅ P := Localization.liftNatIso L convenientStableEquivalence
    (L ⋙ π j) (L ⋙ P) _ _ (πfac j ≪≫ α.symm)
  let b := TensorProduct.congr (a.app X).addCommGroupIsoToAddEquiv.toIntLinearEquiv
    (LinearEquiv.refl ℤ ℚ)
  refine ⟨b.toAddEquiv.trans (e.trans (a.app A).symm.addCommGroupIsoToAddEquiv),?_⟩
  intro x
  change a.inv.app A (e (a.hom.app X x ⊗ₜ[ℤ] 1)) = _
  rw [he,← ConcreteCategory.comp_apply,a.inv.naturality,← ConcreteCategory.comp_apply,← Category.assoc,Iso.hom_inv_id_app,Category.id_comp]

lemma degreeZero (hg : groups.{u} ℤ⁰ ℚ) {A : H.{u}} (i : L.obj sphereSeq ⟶ A)
    (hi : Inverts ℤ⁰ i) (d : stablePi sphereSpectrum.{u} 0 ≃+ ℤ) (hd : d sphereUnit = 1) :
    ∃ a : (π 0).obj A ≃+ ℚ, a ((π 0).map i unitClass) = 1 := by
  obtain ⟨e,he⟩ := formula hg i hi 0
  let k := (coord sphereSeq 0).trans d
  have hk : k unitClass = 1 := by
    change d (coord sphereSeq 0 ((coord sphereSeq 0).symm sphereUnit)) = 1
    rw [AddEquiv.apply_symm_apply,hd]
  let t := TensorProduct.congr k.toIntLinearEquiv (LinearEquiv.refl ℤ ℚ)
  refine ⟨e.symm.trans (t.trans (TensorProduct.lid ℤ ℚ)).toAddEquiv,?_⟩
  rw [← he]
  simp [t,hk]

lemma vanishing (hg : groups.{u} ℤ⁰ ℚ) {A : H.{u}} (i : L.obj sphereSeq ⟶ A)
    (hi : Inverts ℤ⁰ i) (neg : JointGeometry.StableExact.Specs.Expected.sphereNegative.{u})
    (j : ℤ) (hj : j ≠ 0) : Subsingleton ((π j).obj A) := by
  obtain ⟨e,_⟩ := formula hg i hi j
  let b := TensorProduct.congr (coord sphereSeq j).toIntLinearEquiv (LinearEquiv.refl ℤ ℚ)
  suffices Subsingleton (stableGroup sphereSeq.{u} j ⊗[ℤ] ℚ) from
    (e.symm.trans b.toAddEquiv).injective.subsingleton
  rcases lt_or_gt_of_ne hj with h|h
  · have hn := neg j h
    suffices z : ∀ x : stablePi sphereSpectrum.{u} j ⊗[ℤ] ℚ, x = 0 from
      ⟨fun x y => (z x).trans (z y).symm⟩
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul x q => rw [hn.elim x 0,TensorProduct.zero_tmul]
    | add _ _ hx hy => rw [hx,hy,add_zero]
  exact positive j h

lemma rationalLocal (det : detection.{u} ℤ⁰) (E : ConvenientSpectrum.{u})
    (κ : stableGroup E 0 ≃+ B.{u})
    (hv : ∀ j : ℤ, j ≠ 0 → Subsingleton (stableGroup E j)) :
    Local ℤ⁰ (L.obj E) := by
  apply det π (fun j => ⟨πfac j⟩)
  intro j n hn
  by_cases hj : j = 0
  · subst j
    let b := ((coord E 0).trans κ).trans AddEquiv.ulift
    have hn' : (n : ℚ) ≠ 0 := by
      have h : (n : ℤ) ≠ 0 := by simpa using hn
      exact_mod_cast h
    have ht : (fun x : (π 0).obj (L.obj E) => n • x) =
        b.symm ∘ (fun q : ℚ => (n : ℚ) * q) ∘ b := by
      funext x
      simp [← nsmul_eq_mul]
    rw [ht]
    exact b.symm.bijective.comp ((Equiv.mulLeft₀ (n : ℚ) hn').bijective.comp b.bijective)
  have := hv j hj
  have := (coord E j).injective.subsingleton
  exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun y => ⟨y,Subsingleton.elim _ _⟩⟩

lemma normalized {A : H.{u}} (i : L.obj sphereSeq ⟶ A) (hu : Universal ℤ⁰ i)
    (a : (π 0).obj A ≃+ ℚ) (ha : a ((π 0).map i unitClass) = 1)
    (hv : ∀ j : ℤ, j ≠ 0 → Subsingleton ((π j).obj A))
    (E : ConvenientSpectrum.{u}) (hΩ : isOmegaSpectrum E)
    (κ : stableGroup E 0 ≃+ B.{u}) (hl : Local ℤ⁰ (L.obj E))
    (he : ∀ j : ℤ, j ≠ 0 → Subsingleton (stableGroup E j)) :
    ∃ η : L.obj sphereSeq ⟶ L.obj E,
      κ (coord E 0 ((π 0).map η unitClass)) = 1 ∧
      ∃ e : A ≅ L.obj E, i ≫ e.hom = η := by
  obtain ⟨η,hη⟩ := (Triangles.evalOmega E hΩ).2 ((coord E 0).symm (κ.symm 1))
  have hk : κ (coord E 0 ((π 0).map η unitClass)) = 1 := by
    change (π 0).map η unitClass = _ at hη
    rw [hη, AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
  obtain ⟨f,hf⟩ := (hu.2 _ hl).2 η
  change i ≫ f = η at hf
  have h (j : ℤ) : IsIso ((π j).map f) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    by_cases hj : j = 0
    · subst j
      apply rationalIso a (((coord E 0).trans κ).trans AddEquiv.ulift)
        ((π 0).map f).hom _ ha
      change (κ (coord E 0 ((π 0).map f ((π 0).map i unitClass)))).down = 1
      rw [← ConcreteCategory.comp_apply,← Functor.map_comp,hf,hk]
      rfl
    have := hv j hj
    have := he j hj
    have := (coord E j).injective.subsingleton
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun y => ⟨0,Subsingleton.elim _ _⟩⟩
  have := Telescope.detect f h
  exact ⟨η,hk,asIso f,hf⟩

open OrthogonalComparison HomotopicalAlgebra ConvolutionSpec
open scoped OnePoint
abbrev K : Spaces.Objects.{u} := ⟨sphereSeq.obj.stage 0, sphereSeq.property 0⟩

omit [Preadditive H.{u}] in
lemma strictSphere (p : Presentation.{u}) :
    letI := p.strict
    Nonempty (Enriched.F K 0 ≅ 𝟙_ Sp.{u}) := by
  let := p.strict
  let U := 𝟙_ Sp.{u}
  let D := Enriched.F K.{u} 0
  let t : U.val.level 0 := p.s 0 ⟨unit 0⟩
  let f : BasedMap K.{u}.val (U.val.level 0) :=
    ⟨⟨fun b => if b.down then t else (U.val.level 0).point,
      @continuous_of_discreteTopology (ULift.{u} Bool) _ _ _ _ _⟩,rfl⟩
  let a : Map D U := Enriched.freeEquiv.symm f
  let z := Enriched.generator K.{u} 0 (ULift.up true)
  have az : a.level 0 z = t :=
    congrArg (fun k : BasedMap K.val (U.val.level 0) => k (ULift.up true))
      ((Enriched.freeEquiv (K := K) (a := 0) (X := U)).apply_symm_apply f)
  let b : Map U D := {
    level n := ⟨⟨fun x => D.val.act ((p.s n).symm x).down z,
      (D.property.continuous 0 n).comp
        ((Homeomorph.ulift.continuous.comp (p.s n).symm.continuous).prodMk continuous_const)⟩,by
          change D.val.act ((p.s n).symm ((𝟙_ Sp).val.level n).point).down z = _
          rw [← p.base n,(p.s n).symm_apply_apply]
          exact D.property.infinity _ _ _⟩
    natural := by
      intro m n j x
      obtain ⟨⟨y⟩,rfl⟩ := (p.s m).surjective x
      change D.val.act ((p.s n).symm ((𝟙_ Sp).val.act j (p.s m ⟨y⟩))).down z =
        D.val.act j (D.val.act ((p.s m).symm (p.s m ⟨y⟩)).down z)
      rw [p.action,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
      exact D.property.composition j y z }
  refine ⟨⟨a,b,?_,?_⟩⟩
  · apply Enriched.freeEquiv.injective
    apply BasedMap.ext
    rintro ⟨_|_⟩
    · exact ((b.level 0).comp ((a.level 0).comp (Enriched.generator K 0))).point_eq.trans
        (Enriched.generator K 0).point_eq.symm
    · change b.level 0 (a.level 0 z) = z
      rw [az]
      change D.val.act ((p.s 0).symm (p.s 0 ⟨unit 0⟩)).down z = z
      rw [Homeomorph.symm_apply_apply]
      exact D.property.identity _ _
  · apply Map.ext
    funext n
    apply BasedMap.ext
    intro x
    obtain ⟨⟨j⟩,rfl⟩ := (p.s n).surjective x
    change a.level n (D.val.act ((p.s n).symm (p.s n ⟨j⟩)).down z) = p.s n ⟨j⟩
    rw [Homeomorph.symm_apply_apply,a.natural,az]
    exact (p.action 0 n j (unit 0)).trans (congrArg (fun i => p.s n ⟨i⟩) (OrthogonalSpec.compose_unit j))

omit [Preadditive H.{u}] in
lemma derivedSphere (p : Presentation.{u}) :
    letI := p.derived
    Nonempty (p.comparison.functor.obj (L.obj sphereSeq) ≅ 𝟙_ Ho) := by
  let := p.model
  let := p.strict
  let := p.closedCof
  let := p.derived
  let := p.braiding
  let := p.descent
  let e := p.comparison
  let s : sphereSeq ≅ restrict (𝟙_ Sp.{u}) :=
    (Enriched.suspensionIso K).some ≪≫ restriction.mapIso (strictSphere p).some
  let t : L.obj sphereSeq ≅ e.inverse.obj (orthQ.obj (𝟙_ Sp.{u})) :=
    L.mapIso s ≪≫ (p.restricts.some.app _).symm
  exact ⟨e.functor.mapIso t ≪≫ e.counitIso.app _ ≪≫
    (Functor.Monoidal.εIso (CofibrantObject.ι ⋙ orthQ.{u})).symm⟩

lemma allSpectra (hg : groups.{u} ℤ⁰ ℚ) (sm : smashing.{u} ℤ⁰)
    {A E : H.{u}} (i : L.obj sphereSeq ⟶ A) (hi : Inverts ℤ⁰ i)
    (a : A ≅ E) (p : Presentation.{u}) : smash (L.obj sphereSeq) A i E p := by
  let := p.model
  let := p.strict
  let := p.sym
  let := (Exactness.closedDay p).some
  let := p.closedCof
  let := p.derived
  let := p.braiding
  let := p.descent
  let F := p.comparison.functor
  obtain ⟨s⟩ := derivedSphere p
  refine ⟨⟨s⟩,⟨(tensoringLeft Ho).mapIso (F.mapIso a)⟩,?_⟩
  intro X
  let T := smashBy p.comparison.symm (F.obj X)
  let e : X ≅ T.obj (L.obj sphereSeq) :=
    p.comparison.unitIso.app X ≪≫
      p.comparison.inverse.mapIso ((ρ_ (F.obj X)).symm ≪≫ (tensorLeft (F.obj X)).mapIso s.symm)
  obtain ⟨ht,hu⟩ := (sm p.d p.maps p.weak_eq p.cof_eq p.comparison.symm p.restricts
    (Exactness.tensorAdjoint p) i hi).1 (F.obj X)
  refine ⟨e,⟨hu.1,?_⟩,?_⟩
  · intro Y hy
    have b : Function.Bijective (fun f : T.obj (L.obj sphereSeq) ⟶ Y => e.hom ≫ f) :=
      ⟨fun _ _ h => (cancel_epi e.hom).mp h,fun f => ⟨e.inv ≫ f,e.hom_inv_id_assoc f⟩⟩
    simpa only [Function.comp_def,Category.assoc] using b.comp (hu.2 Y hy)
  · intro j
    obtain ⟨d,hd⟩ := formula hg (T.map i) ht j
    let b := TensorProduct.congr ((π j).mapIso e).addCommGroupIsoToAddEquiv.toIntLinearEquiv
      (LinearEquiv.refl ℤ ℚ)
    refine ⟨b.toAddEquiv.trans d,?_⟩
    intro x
    change d ((π j).map e.hom x ⊗ₜ[ℤ] 1) = (π j).map (e.hom ≫ T.map i) x
    rw [hd,Functor.map_comp,ConcreteCategory.comp_apply]

end RationalSphere
open RationalSpec RationalSphere TriangleSpec TelescopeSpec LocalizationSpec
open Triangles (sphereSeq unitClass)
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem rationalLocalization : RationalSpec.result.{u} := by
  obtain ⟨hp,pr,_,_,_,_,_,ord⟩ := ordinaryCoefficients.{u}
  obtain ⟨h,ho,hκ,hv,_,hom⟩ := ord B.{u}
  refine ⟨hp,pr,?_⟩
  intro p
  obtain ⟨deg,⟨basicQ,hg,det,sm⟩,_⟩ := DegreeLocalization.result.{u}
  refine ⟨deg,det,sm,sphereSeq,rfl,h,hom,hκ,basicQ.1 _,?_⟩
  intro A i hi
  obtain ⟨neg,d,hd,_⟩ := Moore.sphereMoore.{u}.2.1
  obtain ⟨a,ha⟩ := degreeZero hg i hi d hd
  have hz := vanishing hg i hi neg
  have ext := fun κ => normalized i (basicQ.2 i hi) a ha hz (HQ h) ho κ
    (rationalLocal det (HQ h) κ hv) hv
  obtain ⟨_,_,e,_⟩ := ext hκ.some
  exact ⟨⟨a,ha⟩,hz,ext,allSpectra hg sm i hi e⟩

end IndexGeometry.TOP05
