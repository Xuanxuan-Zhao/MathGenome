import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Thom
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C4_6
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.EulerPoincare
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.SpheresDisks

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open CategoryTheory JointTopology BOrientationSpec BundleOrientationSpec
  ThomSpec ThomClassSpec LocalSystems
open Top03Specs.LocalSingular (vertex)
open scoped TensorProduct
namespace IndexGeometry.TOP05.OrdinaryThom
open OrdinaryThomSpec
universe w

theorem thomLaws : OrdinaryThomSpec.thomLaws.{w} :=
  ⟨ThomIso.integral, ThomIso.zeroProduct, ThomIso.restriction, ThomIso.disk,
    ThomSum.cover, ThomSum.sum, EulerLaws.unit⟩

theorem eulerLaws : OrdinaryThomSpec.eulerLaws.{w} :=
  ⟨Euler.restriction, Euler.images, Euler.zero, EulerLaws.natural,
    EulerLaws.zeroPull, EulerLaws.sum⟩

theorem lines : OrdinaryThomSpec.lines :=
  ⟨Characteristic.realLine, Characteristic.complexLine⟩

section
open P202Specs.RelativeSingularChains ThomIso
variable {R : Type} [CommRing R] (P : Pair.{w}) {A B : System.{0,0} R P.space}

private def change (t : A ≅ B) :=
  (Compare.unitIso (X := P.space) A).inv ≫ t.hom

private lemma cancel (t : A ≅ B) (n : ℕ) :
    Function.LeftInverse (onH (𝟙 P) (change P t.symm) n)
      (onH (𝟙 P) (change P t) n) := by
  intro z
  obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  apply congrArg Submodule.Quotient.mk
    (show onCycles (𝟙 P) (change P t.symm) n (onCycles (𝟙 P) (change P t) n c) = c from ?_)
  apply Subtype.ext
  apply Subtype.ext
  funext s
  change (t.app ⟨vertex s 0⟩).inv ((t.app ⟨vertex s 0⟩).hom (c.val.val s)) = _
  exact Iso.hom_inv_id_apply _ _

private def transportH (t : A ≅ B) (n : ℕ) : localH R P A n ≃ₗ[R] localH R P B n :=
  { onH (𝟙 P) (change P t) n with
    invFun := onH (𝟙 P) (change P t.symm) n
    left_inv := cancel P t n
    right_inv := cancel P t.symm n }

variable {X : Type w} [TopologicalSpace X]
private def unitor (L : System.{0,0} R X) :
    tensor (X := TopCat.of X) (constLine R X) L ≅ L :=
  NatIso.ofComponents (fun x => (TensorProduct.lid R (L.obj x)).toModuleIso) (by
    intro x y p
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    apply LinearMap.ext
    intro r
    apply LinearMap.ext
    intro z
    change TensorProduct.lid R _ (TensorProduct.map _ _ (r ⊗ₜ[R] z)) =
      L.map p (TensorProduct.lid R _ (r ⊗ₜ[R] z))
    rw [TensorProduct.map_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul, map_smul]
    rfl)
end

section
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)

private lemma ordinaryOfIso (hr : 0 < V.rank) (e : Lift V)
    (he : ∀ x, LiftCompatible V x (e x)) (a : ThomSumSpec.Z V O)
    (ha : ThomSumSpec.Thom V O a) (R : Type) [CommRing R]
    (p : ∀ x, H V x → Prop) (t : line V O R ≅ constLine R X)
    (ht : ∀ x z, p x z → t.hom.app ⟨x⟩ (image V O R x z) = (1 : R)) :
    Ordinary V O a R p := by
  obtain ⟨b,hb,h⟩ := ThomIso.product.{0,0,w} V O hr e he a (ha e he) R
  let P := punctured V
  let f := FundamentalGroupoid.map (projection V).hom
  let i : twist V R O.system ≅ constLine R V.Total := Functor.isoWhiskerLeft f t
  let j : ThomIsoSpec.target V O R (constLine R X) ≅ constLine R V.Total :=
    Functor.isoWhiskerLeft f (unitor (line V O R) ≪≫ t)
  refine ⟨t,b,ThomIso.onCycles (𝟙 P) (change P i) _ b,ht,hb,fun _ => rfl,?_⟩
  intro q
  obtain ⟨E,hE⟩ := h (constLine R X) q
  refine ⟨E.trans (transportH P j _),?_⟩
  intro c
  obtain ⟨d,hd,ed⟩ := hE c
  refine ⟨ThomIso.onCycles (𝟙 P) (change P j) _ d,?_,?_⟩
  · rw [LinearEquiv.trans_apply, ed]
    rfl
  · intro s
    exact congrArg (fun z => t.hom.app ⟨(vertex s 0).1⟩
      (TensorProduct.lid R _ z)) (congrFun hd s)

private def integralLine (u : constLine ℤ X ≅ O.system) :
    constLine ℤ X ≅ line V O ℤ :=
  BundleOrientation.trivialize _ (fun x =>
    BundleOrientation.extendBasis ℤ (Int.castRingHom ℤ) (M := O.system.obj x)
      (u.app x).toLinearEquiv) (by
    intro x y p
    change EulerSpec.scalarMap ℤ _ (O.system.map p (u.hom.app x (1 : ℤ))) =
      EulerSpec.scalarMap ℤ _ (u.hom.app y (1 : ℤ))
    exact congrArg (EulerSpec.scalarMap ℤ _)
      (ConcreteCategory.congr_hom (u.hom.naturality p) (1 : ℤ)).symm)
end

theorem positiveRank : OrdinaryThomSpec.positiveRank.{w} := by
  intro X _ V hr
  refine ⟨BOrientation.assembly V,?_⟩
  intro O
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ (ThomClass.thomClass V O hr)
  have hn : ThomSumSpec.Thom V O a := by
    intro e he
    rw [ha]
    exact ThomClass.normalized_thomClass V O hr e he
  let e := ThomClass.canonicalLift V
  have he : ∀ x, LiftCompatible V x (e x) :=
    fun x => (BundleOrientation.bridge V x).1.choose_spec
  refine ⟨e,a,he,hn,?_,?_⟩
  · obtain ⟨t,ht⟩ := BundleOrientation.modTwo V O
    exact ordinaryOfIso V O hr e he a hn _ _ t ht
  · intro g hg
    obtain ⟨u,hu⟩ := (BundleOrientation.orientation V O g hg).2
    let i := integralLine V O u
    refine ordinaryOfIso V O hr e he a hn _ _ i.symm ?_
    rintro x z (rfl : z = g x)
    have h : i.hom.app ⟨x⟩ (1 : ℤ) = image V O ℤ x (g x) :=
      congrArg (EulerSpec.scalarMap ℤ _) (hu x)
    rw [← h]
    exact Iso.hom_inv_id_apply (i.app ⟨x⟩) _

open P202Specs.SingularChains P202Specs.EulerPoincare P202Specs.SpheresDisks
open P202.SingularDegreeZero P202.SpheresDisks

private lemma sixEuler (fin : HomologyFiniteType ℚ Six) : topologicalEuler Six fin = 2 := by
  have hz (n : ℕ) (hp : 0 < n) (hn : n ≠ 6) :
      Limits.IsZero (homology ℚ ℚ (sphere 6) n) :=
    (reducedPositiveIso ℚ ℚ (sphere 6) n hp).isZero_iff.mp
      ((sphereHomology ℚ ℚ 6 n).2 hn)
  have h₀ : Module.finrank ℚ (homology ℚ ℚ (sphere 6) 0) = 1 := by
    let : PathConnectedSpace (sphere 6) := sphere_pathConnected 5
    obtain ⟨e⟩ := degreeZero ℚ ℚ (sphere 6)
    exact (e.trans (Finsupp.uniqueLinearEquiv ℚ ℚ
      (Classical.arbitrary _))).finrank_eq.trans (Module.finrank_self ℚ)
  have h₆ : Module.finrank ℚ (homology ℚ ℚ (sphere 6) 6) = 1 := by
    obtain ⟨e⟩ := (sphereHomology ℚ ℚ 6 6).1 rfl
    exact ((reducedPositiveIso ℚ ℚ (sphere 6) 6 (by decide)).symm.toLinearEquiv.trans
      e).finrank_eq.trans (Module.finrank_self ℚ)
  unfold topologicalEuler
  rw [P202.Homology.EulerPoincare.finiteSumFormula ℚ Six fin 7
    (fun n hn => hz n (by omega) (by omega))]
  rw [← Finset.sum_subset (s₁ := ({0,6} : Finset ℕ)) (by decide : ({0,6} : Finset ℕ) ⊆ Finset.range 7)]
  · change ∑ n ∈ ({0,6} : Finset ℕ), (-1 : ℤ)^n *
      (Module.finrank ℚ (homology ℚ ℚ (sphere 6) (n : ℤ)) : ℤ) = 2
    norm_num
    change (Module.finrank ℚ (homology ℚ ℚ (sphere 6) 0) : ℤ) +
      (Module.finrank ℚ (homology ℚ ℚ (sphere 6) 6) : ℤ) = 2
    rw [h₀,h₆]
    decide
  · intro n _ hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    have : Subsingleton (homology ℚ ℚ (TopCat.of Six) (n : ℤ)) :=
      ModuleCat.isZero_iff_subsingleton.mp (hz n (by omega) (by omega))
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

theorem sphereSix : OrdinaryThomSpec.sphereSix := by
  intro S o
  let : CompactSpace Six := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨fin,s,q,V,O,g,t,hp,hr,hs,hq,hv,hg,ht,a,z,u,ha,hz,hu,ev⟩ :=
    JointTopology.Bundles.tangentEuler S o (by decide)
  exact ⟨s,q,V,O,g,t,hp,hr,hs,hq,hv,hg,ht,a,z,u,ha,hz,hu,ev.trans (sixEuler fin)⟩


section
open CupCapSpec
variable {Y : TopCat.{w}} {R : Type} [CommRing R]
  {A B : System.{0,0} ℤ Y} {P Q : System.{0,0} R Y}

private lemma mapExact (f : Change A P) (U D : Set Y) (n : ℕ) (a : Cochain A n)
    (h : exactIn A U D n a) : exactIn P U D n (coMap f a) := by
  cases n with
  | zero =>
    change a = 0 at h
    subst a
    change _ = (0 : Cochain P 0)
    funext s
    exact map_zero _
  | succ n =>
    obtain ⟨b,⟨hu,hd⟩,rfl⟩ := h
    refine ⟨coMap f b,⟨?_,?_⟩,ThomIso.coMap_d f n b⟩
    · intro s hs
      unfold coMap
      rw [hu s hs, map_zero]
    · intro s hs
      unfold coMap
      rw [hd s hs, map_zero]

/-- Change both coefficients of an ordered relative product, preserving
the two vanishing conditions on the primitive. In particular this applies
to the two punctured faces in ThomSum.sum and reduction modulo two. -/
theorem changeRelativeProduct (f : Change A P) (g : Change B Q)
    (U D : Set Y) {p q n : ℕ} (h : p+q=n) (a : Cochain A p) (b : Cochain B q)
    (c : Cochain (tensor A B) n) (hc : exactIn (tensor A B) U D n (cup h a b - c)) :
    exactIn (tensor P Q) U D n
      (cup h (coMap f a) (coMap g b) - coMap (EulerLaws.pairChange f g) c) := by
  rw [← EulerLaws.mapCup]
  have eq : coMap (EulerLaws.pairChange f g) (cup h a b - c) =
      coMap (EulerLaws.pairChange f g) (cup h a b) - coMap (EulerLaws.pairChange f g) c := by
    funext s
    exact map_sub ((EulerLaws.pairChange f g).app ⟨vertex s 0⟩) (cup h a b s) (c s)
  rw [← eq]
  exact mapExact _ _ _ _ _ hc
end
end IndexGeometry.TOP05.OrdinaryThom
