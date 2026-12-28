import Mathlib.Algebra.Homology.SingleHomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWTopology
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLayer
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Homology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C4_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.EZ
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFreeCone

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.SpheresDisks
open P202Specs.AlexanderWhitney P202Specs.ShuffleModel P202.Cellular
open scoped TensorProduct
universe u
namespace JointTopology.Homotopy.HLayer
open HCG HReplacements.Spec C4_2.Spec
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open private upgrade from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.EZ

theorem generators : Spec.generators := by
  intro p
  let P := diskPair p
  let K := relC P
  obtain ⟨e⟩ := (JointTopology.Singular.diskHomology ℤ ℤ p p).1 rfl
  obtain ⟨x,hx⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ (p : ℤ))).mp
    inferInstance (e.symm 1)
  let π := (projection (ordinaryFunctor ℤ ℤ) P).f (p : ℤ)
  obtain ⟨y,hy⟩ := (ModuleCat.epi_iff_surjective π).mp inferInstance (K.iCycles _ x)
  let i := ordinaryNonnegativeIso ℤ ℤ (disk p) p
  refine ⟨i.hom y, x, ?_, e, ?_⟩
  · change K.iCycles _ x = π (i.inv (i.hom y))
    rw [← ModuleCat.comp_apply, i.hom_inv_id]
    exact hy.symm
  · rw [hx, e.apply_symm_apply]

section Geometry
variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [CWStructure B]
  (s : C(E,B)) (p : ℕ) (a : Cell B p)

def appendSpoke (z : Disk p) (x : fiber s p a) : mappingPath s :=
  (forgetK (move s (spoke p a z) x)).val

theorem endpoint_appendSpoke (z : Disk p) (x : fiber s p a) :
    pathProj s (appendSpoke s p a z x) = characteristic B p a z :=
  (forgetK (move s (spoke p a z) x)).property

theorem continuous_appendSpoke :
    Continuous fun y : (diskProduct p (fiber s p a)).space =>
      appendSpoke s p a y.1.down y.2 := by
  let := HCGMaps.generatedProduct (hofib s (characteristic B p a (origin p))) (↥(Disk p))
  have h : Continuous fun y : fiber s p a × ↥(Disk p) => appendSpoke s p a y.2 y.1 := by
    refine C4_2.continuousMove s (X := hofib s (characteristic B p a (origin p)) × ↥(Disk p))
      (b := fun _ => characteristic B p a (origin p)) (g := fun y => spoke p a y.2) (fun y => y.1)
      (continuous_subtype_val.comp (HReplacements.continuous_forgetK.comp continuous_fst)) ?_
    exact (characteristic B p a).continuous.comp
      (((continuous_subtype_val.comp continuous_snd).smul
        (continuous_subtype_val.comp continuous_fst.snd)).subtype_mk _)
  exact h.comp (continuous_snd.prodMk (continuous_uliftDown.comp continuous_fst))

def diskMap : diskProduct p (fiber s p a) ⟶ layer s p where
  map := TopCat.ofHom ⟨fun y => ⟨appendSpoke s p a y.1.down y.2, by
    rw [endpoint_appendSpoke]
    exact (diskToSkeleton B CWStructure.boundary_lands p a y.1.down).property⟩,
    by apply Continuous.subtype_mk; exact continuous_appendSpoke s p a⟩
  mapsTo := by
    intro y hy
    change pathProj s (appendSpoke s p a y.1.down y.2) ∈ skeletonLT B p
    rw [endpoint_appendSpoke]
    have hz : y.1.down.val ∈ Sphere p := by
      rw [Metric.mem_sphere, dist_zero_right]
      exact hy
    exact CWStructure.boundary_lands p a (Set.mem_univ ⟨_,hz⟩)

theorem diskMap_formula : TransportFormula s p a (diskMap s p a) := fun _ _ => rfl

end Geometry

theorem shifted_projective (p : ℕ) (X : TopCat.{u}) (n : ℤ) :
    Projective ((shifted p X).X n) := by
  change Projective ((absC X).X (n-p))
  by_cases h : n - (p : ℤ) < 0
  · exact (P202.SingularChains.ordinary_negative_chains ℤ ℤ X _ h).projective
  obtain ⟨q,hq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n - (p : ℤ))
  rw [hq]
  exact Projective.of_iso (ordinaryNonnegativeIso ℤ ℤ X q).symm
    (ModuleCat.projective_of_free (Finsupp.basisSingleOne :
      Module.Basis (Simplex X q) ℤ (Chains ℤ X q)))

theorem shifted_negative (p : ℕ) (X : TopCat.{u}) (n : ℤ) (hn : n < 0) :
    IsZero ((shifted p X).X n) :=
  P202.SingularChains.ordinary_negative_chains ℤ ℤ X (n-p) (by omega)

theorem shiftedSum_equivalence {I : Type u} (p : ℕ) (X : I → TopCat.{u}) (P : Pair.{u})
    (f : (∐ fun i => shifted p (X i)) ⟶ relC P) [QuasiIso f] :
    homotopyEquivalences _ _ f := by
  let F := fun i => shifted p (X i)
  let e (n : ℤ) := PreservesCoproduct.iso (eval (ModuleCat.{u} ℤ) (.down ℤ) n) F
  have hproj (n : ℤ) : Projective ((∐ F).X n) := by
    let h (i : I) : Projective ((F i).X n) := shifted_projective p (X i) n
    exact Projective.of_iso (e n).symm
      (inferInstanceAs (Projective (∐ fun i => (F i).X n)))
  have hneg (n : ℤ) (hn : n < 0) : IsZero ((∐ F).X n) := by
    refine IsZero.of_iso ?_ (e n)
    rw [IsZero.iff_id_eq_zero]
    apply Sigma.hom_ext
    intro i
    exact (shifted_negative p (X i) n hn).eq_of_src _ _
  let hrel (n : ℤ) := P202.RelativeCupProduct.ordinary_relative_projective ℤ P n
  exact upgrade ℤ hneg
    (fun n hn => (P202.RelativeSingularChains.ordinary_negative ℤ ℤ P n hn).1) f

open P202Specs.RelativeCupProduct

/-- When only one factor is relative there is no small-chain issue, even
for a closed disk boundary. The two quotient presentations are isomorphic. -/
theorem singleSide_iso (P : TwoSubspaces.{u}) (h : P.right ⊆ P.left) :
    IsIso (sumToUnion ℤ P) := by
  let K := ordinaryFunctor.{0,0,u} ℤ ℤ
  let j : P.unionPair ⟶ P.leftPair := ⟨𝟙 _, Set.union_subset (Set.Subset.refl _) h⟩
  have hj : inclusion K P.unionPair = K.map j.restrict ≫ inclusion K P.leftPair := by
    simpa [j] using inclusion_square K j
  have hz : inclusion K P.leftPair ≫ sumProjection ℤ P = 0 := by
    have ho := cokernel.condition (sumInclusion ℤ P)
    simpa only [K, sumProjection, sumInclusion, biprod.inl_desc_assoc, comp_zero] using
      congrArg (fun g => (biprod.inl : _ ⟶ _ ⊞ _) ≫ g) ho
  let b : ordinary ℤ ℤ P.unionPair ⟶ sumQuotient ℤ P :=
    cokernel.desc (inclusion K P.unionPair) (sumProjection ℤ P) (by
      rw [hj, Category.assoc, hz, comp_zero])
  have hb : projection K P.unionPair ≫ b = sumProjection ℤ P := cokernel.π_desc _ _ _
  have ha : sumProjection ℤ P ≫ sumToUnion ℤ P = projection K P.unionPair :=
    cokernel.π_desc _ _ _
  refine ⟨b, ?_, ?_⟩
  · apply (cancel_epi (sumProjection ℤ P)).mp
    rw [← Category.assoc, ha, hb, Category.comp_id]
  · apply (cancel_epi (projection K P.unionPair)).mp
    rw [← Category.assoc, hb, ha, Category.comp_id]

theorem diskBoundary_iso (p : ℕ) (X : TopCat.{u}) :
    IsIso (sumToUnion ℤ (EZSpec.sides (bigDisk p) X {z | ‖z.down.val‖ = 1} ∅)) :=
  singleSide_iso _ (fun _ h => False.elim h)

def DiskQuasi : Prop :=
  ∀ (p : ℕ) (X : TopCat.{u}) (η : Chains ℤ (disk p) p),
    Fundamental p η → ∃ f : shifted p X ⟶ relC (diskProduct p X),
      CrossFormula p X η f ∧ QuasiIso f

theorem products_of_quasi (h : DiskQuasi.{u}) : Spec.products.{u} := by
  intro p X η hη
  obtain ⟨f,hf,hq⟩ := h p X η hη
  let proj := shifted_projective p X
  let rel := P202.RelativeCupProduct.ordinary_relative_projective ℤ (diskProduct p X)
  obtain ⟨e,he⟩ := upgrade ℤ (shifted_negative p X)
    (fun n hn => (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (diskProduct p X) n hn).1) f
  exact ⟨e, he.symm ▸ hf⟩

section Sums
variable {I : Type u} {F G : I → Cplx.{u}} {D : Cplx.{u}}

theorem sumHomotopy {f g : ∐ F ⟶ D}
    (h : ∀ a, Homotopy (Sigma.ι F a ≫ f) (Sigma.ι F a ≫ g)) :
    Nonempty (Homotopy f g) := by
  let E := eval (ModuleCat.{u} ℤ) (.down ℤ)
  let k (i j : ℤ) : (∐ F).X i ⟶ D.X j :=
    inv (sigmaComparison (E i) F) ≫ Sigma.desc (fun a => (h a).hom i j)
  have hk (a : I) (i j : ℤ) : (Sigma.ι F a).f i ≫ k i j = (h a).hom i j := by
    change (E i).map (Sigma.ι F a) ≫ _ = _
    unfold k
    rw [← Category.assoc, map_ι_comp_inv_sigmaComparison, Sigma.ι_comp_desc]
  refine ⟨⟨k, ?_, ?_⟩⟩
  · intro i j hij
    unfold k
    simp [fun a => (h a).zero i j hij]
    apply Sigma.hom_ext; intro a; simp
  · intro i
    apply (cancel_epi (sigmaComparison (E i) F)).mp
    apply Sigma.hom_ext
    intro a
    rw [ι_comp_sigmaComparison_assoc, ι_comp_sigmaComparison_assoc]
    change (Sigma.ι F a).f i ≫ _ = (Sigma.ι F a).f i ≫ _
    rw [Preadditive.comp_add, Preadditive.comp_add, ← dNext_comp_left, ← prevD_comp_left]
    simp_rw [hk]
    exact (h a).comm i

def sumMap (f : ∀ a, F a ⟶ G a) : ∐ F ⟶ ∐ G := Sigma.desc fun a => f a ≫ Sigma.ι G a

theorem sumRetract (f : ∀ a, F a ⟶ G a) (g : ∀ a, G a ⟶ F a)
    (h : ∀ a, Homotopy (f a ≫ g a) (𝟙 _)) :
    Nonempty (Homotopy (sumMap f ≫ sumMap g) (𝟙 _)) := by
  apply sumHomotopy
  intro a
  unfold sumMap
  rw [Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc, ← Category.assoc, Category.comp_id]
  exact (h a).compRightId _

def sumEquivalence (e : ∀ i, HomotopyEquiv (F i) (G i)) :
    HomotopyEquiv (∐ F) (∐ G) where
  hom := sumMap (fun i => (e i).hom)
  inv := sumMap (fun i => (e i).inv)
  homotopyHomInvId := (sumRetract _ _ (fun i => (e i).homotopyHomInvId)).some
  homotopyInvHomId := (sumRetract _ _ (fun i => (e i).homotopyInvHomId)).some

end Sums

def GeometricQuasi : Prop :=
  ∀ {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [CWStructure B]
    (s : C(E,B)) (p : ℕ),
    QuasiIso (Sigma.desc fun a => relativeMap (ordinaryFunctor ℤ ℤ) (diskMap s p a))

theorem comparison_of_quasi (hd : DiskQuasi.{u}) (hg : GeometricQuasi.{u}) :
    Spec.comparison.{u} := by
  intro E B _ _ _ s p η hη
  choose e he using fun a => products_of_quasi hd p (fiber s p a) (η a) (hη a)
  refine ⟨diskMap s p, fun a => (e a).hom, fun a => ⟨diskMap_formula s p a, he a⟩, ?_⟩
  let r := fun a => relativeMap (ordinaryFunctor ℤ ℤ) (diskMap s p a)
  let w := sumEquivalence (F := fun a => shifted p (fiber s p a))
    (G := fun a => relC (diskProduct p (fiber s p a))) e
  have h : Sigma.desc (fun a => (e a).hom ≫ r a) = w.hom ≫ Sigma.desc r := by
    apply Sigma.hom_ext
    intro a
    simp [w, sumEquivalence, sumMap]
  rw [h]
  have hw := w.quasiIso_hom
  have hr : QuasiIso (Sigma.desc r) := hg s p
  exact shiftedSum_equivalence p (fiber s p) (layer s p) _

section Collar
open P202.Topology P202Specs.Excision
variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [CWStructure B]
  (s : C(E,B)) (p : ℕ)

theorem radius_exists (B : Type u) [TopologicalSpace B] [CWStructure B] (p : ℕ) :
    ∃ r : C(skeletonLT B (p+1), ℝ),
      (∀ x, r (oldSkeletonInclusion B p x) = 1) ∧
      ∀ a z, r (diskToSkeleton B CWStructure.boundary_lands p a z) = ‖z.val‖ := by
  exact (attachmentPushout p (ContinuousMap.const _ (1 : ℝ))
    (fun _ => ⟨fun z => ‖z.val‖, continuous_subtype_val.norm⟩) (by
      intro a z
      change ‖z.val‖ = 1
      simpa only [Metric.mem_sphere, dist_zero_right] using z.property)).exists

def layerRadius : C((layer s p).space, ℝ) :=
  (radius_exists B p).choose.comp ⟨fun x => ⟨pathProj s x.val, x.property⟩,
    ((HReplacements.continuous_pathProj s).comp continuous_subtype_val).subtype_mk _⟩

theorem layerRadius_old {x : (layer s p).space} (hx : x ∈ (layer s p).subspace) :
    layerRadius s p x = 1 :=
  (radius_exists B p).choose_spec.1 ⟨pathProj s x.val,hx⟩

def diskRadius (X : TopCat.{u}) : C((diskProduct p X).space, ℝ) :=
  ⟨fun y => ‖y.1.down.val‖,
    (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_fst)).norm⟩

theorem radius_diskMap (a : Cell B p) (x : (diskProduct p (fiber s p a)).space) :
    layerRadius s p ((diskMap s p a).map x) = diskRadius p (fiber s p a) x := by
  refine Eq.trans ?_ ((radius_exists B p).choose_spec.2 a x.1.down)
  apply congrArg (radius_exists B p).choose
  exact Subtype.ext (endpoint_appendSpoke s p a x.1.down x.2)

def collarData (X : TopCat.{u}) (r : C(X,ℝ)) : Data.{u} where
  pair := ⟨X, {x | 1/2 < r x}⟩
  removed := {x | r x = 1}
  subset := by
    intro x hx
    change r x = 1 at hx
    change 1/2 < r x
    rw [hx]; norm_num
  closure_subset := by
    change closure {x | r x = 1} ⊆ interior {x | 1/2 < r x}
    rw [(isClosed_eq r.continuous continuous_const).closure_eq,
      (isOpen_lt continuous_const r.continuous).interior_eq]
    intro x hx
    change r x = 1 at hx
    change 1/2 < r x
    rw [hx]; norm_num

abbrev large (r : C((layer s p).space,ℝ)) := collarData _ r

def enlargeLayer : layer s p ⟶ (large s p (layerRadius s p)).pair :=
  ⟨𝟙 _, fun _ hx => (large s p (layerRadius s p)).subset (layerRadius_old s p hx)⟩

abbrev diskData (X : TopCat.{u}) := collarData _ (diskRadius p X)

def enlargeDisk (X : TopCat.{u}) : diskProduct p X ⟶ (diskData p X).pair :=
  ⟨𝟙 _, fun _ hx => (diskData p X).subset hx⟩

def collarMap (a : Cell B p) :
    P202Specs.Excision.Map (diskData p (fiber s p a)) (large s p (layerRadius s p)) where
  pairMap := ⟨(diskMap s p a).map, by
    intro x hx
    change 1/2 < layerRadius s p ((diskMap s p a).map x)
    rw [radius_diskMap]
    exact hx⟩
  outside := by
    intro x hx
    change layerRadius s p ((diskMap s p a).map x) ≠ 1
    rw [radius_diskMap]
    exact hx

theorem enlarge_square (a : Cell B p) :
    diskMap s p a ≫ enlargeLayer s p =
      enlargeDisk p (fiber s p a) ≫ (collarMap s p a).pairMap := PairMap.ext _ _ rfl

theorem excise_collar (X : TopCat.{u}) (r : C(X,ℝ)) :
    QuasiIso (relativeMap (ordinaryFunctor ℤ ℤ) (collarData X r).inclusion) :=
  JointTopology.Singular.ordinaryExcision ℤ _

end Collar

abbrev relFunctor := relativeFunctor (ordinaryFunctor.{0,0,u} ℤ ℤ)

theorem rel_equivalence {P Q : Pair.{u}} (f : P ⟶ Q)
    (hf : QuasiIso (relFunctor.map f)) :
    ∃ e : HomotopyEquiv (relC P) (relC Q), e.hom = relFunctor.map f := by
  let hp := P202.RelativeCupProduct.ordinary_relative_projective ℤ P
  let hq := P202.RelativeCupProduct.ordinary_relative_projective ℤ Q
  exact upgrade ℤ
    (fun n hn => (P202.RelativeSingularChains.ordinary_negative ℤ ℤ P n hn).1)
    (fun n hn => (P202.RelativeSingularChains.ordinary_negative ℤ ℤ Q n hn).1)
    (relFunctor.map f)

def splits {I : Type u} {P : I → Pair.{u}} {Q : Pair.{u}} (f : ∀ i, P i ⟶ Q) :=
  QuasiIso (Sigma.desc fun i => relFunctor.map (f i))

theorem splits_square {I : Type u} {P R : I → Pair.{u}} {Q S : Pair.{u}}
    (f : ∀ i, P i ⟶ Q) (g : ∀ i, R i ⟶ S) (u : ∀ i, P i ⟶ R i) (v : Q ⟶ S)
    (sq : ∀ i, f i ≫ v = u i ≫ g i)
    (hu : ∀ i, QuasiIso (relFunctor.map (u i))) (hv : QuasiIso (relFunctor.map v)) :
    splits f ↔ splits g := by
  choose e he using fun i => rel_equivalence (u i) (hu i)
  let w := sumEquivalence (F := fun i => relC (P i)) (G := fun i => relC (R i)) e
  have hw := w.quasiIso_hom
  have eq : (Sigma.desc fun i => relFunctor.map (f i)) ≫ relFunctor.map v =
      w.hom ≫ (Sigma.desc fun i => relFunctor.map (g i)) := by
    apply Sigma.hom_ext
    intro i
    simp only [w, sumEquivalence, sumMap, Sigma.ι_comp_desc_assoc, Category.assoc,
      Sigma.ι_comp_desc, he, ← Functor.map_comp, sq]
  unfold splits
  rw [← quasiIso_iff_comp_right _ (relFunctor.map v), eq, quasiIso_iff_comp_left]
  exact Iff.rfl

section Reduction
variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [CWStructure B]
  (s : C(E,B)) (p : ℕ)

theorem geometric_iff_excised
    (hd : ∀ a, QuasiIso (relFunctor.map (enlargeDisk p (fiber s p a))))
    (hl : QuasiIso (relFunctor.map (enlargeLayer s p))) :
    splits (diskMap s p) ↔ splits (fun a => (collarMap s p a).excised) := by
  rw [splits_square (diskMap s p) (fun a => (collarMap s p a).pairMap)
    _ _ (enlarge_square s p) hd hl]
  exact (splits_square (fun a => (collarMap s p a).excised)
    (fun a => (collarMap s p a).pairMap) _ _
    (fun a => (collarMap s p a).square.symm)
    (fun a => excise_collar _ (diskRadius p (fiber s p a)))
    (excise_collar _ (layerRadius s p))).symm

end Reduction

open P202Specs.PrismHomotopy
open scoped unitInterval

theorem relative_inverse {P Q : Pair.{u}} (f : P ⟶ Q) (g : Q ⟶ P)
    (h : PairHomotopy (𝟙 P) (f ≫ g)) (k : PairHomotopy (𝟙 Q) (g ≫ f)) :
    QuasiIso (relFunctor.map f) := by
  obtain ⟨_,_,a,_,_⟩ := JointTopology.Singular.relative ℤ ℤ h
  obtain ⟨_,_,b,_,_⟩ := JointTopology.Singular.relative ℤ ℤ k
  have aux {A B : Pair.{u}} {v : A ⟶ B} {w : B ⟶ A}
      (l : Homotopy (relFunctor.map (v ≫ w)) (relFunctor.map (𝟙 A))) :
      Homotopy (relFunctor.map v ≫ relFunctor.map w) (𝟙 _) := by
    rw [← relFunctor.map_comp, ← relFunctor.map_id]
    exact l
  exact (show HomotopyEquiv (relC P) (relC Q) from
    ⟨relFunctor.map f, relFunctor.map g, aux a, aux b⟩).quasiIso_hom

section Radial
variable {p : ℕ}

def denom (t : I) (z : Disk p) := max ‖z.val‖ (1 - (t : ℝ)/2)

lemma denom_pos (t : I) (z : Disk p) : 0 < denom t z :=
  lt_of_lt_of_le (by linarith [t.property.2] : 0 < 1 - (t : ℝ)/2) (le_max_right _ _)

lemma denom_le (t : I) (z : Disk p) : denom t z ≤ 1 := by
  apply max_le
  · simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
  · linarith [t.property.1]

def expand (t : I) (z : Disk p) : Disk p :=
  ⟨(denom t z)⁻¹ • z.val, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (denom_pos t z)), inv_mul_le_iff₀ (denom_pos t z), mul_one]
    exact le_max_left _ _⟩

theorem continuous_expand (p : ℕ) :
    Continuous fun w : I × ↥(Disk p) => expand w.1 w.2 := by
  have hd : Continuous fun w : I × ↥(Disk p) => denom w.1 w.2 := by unfold denom; fun_prop
  exact ((hd.inv₀ (fun w => (denom_pos w.1 w.2).ne')).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem expand_zero (z : Disk p) : expand 0 z = z := by
  have h : ‖z.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
  exact Subtype.ext (by simp [expand, denom, max_eq_right h])

theorem expand_boundary (t : I) (z : Disk p) (h : ‖z.val‖ = 1) : expand t z = z := by
  have e : denom t z = 1 := le_antisymm (denom_le t z) (h ▸ le_max_left _ _)
  exact Subtype.ext (by simp [expand, e])

theorem expand_outer (z : Disk p) (h : 1/2 < ‖z.val‖) : ‖(expand 1 z).val‖ = 1 := by
  have e : denom 1 z = ‖z.val‖ := max_eq_left (by norm_num; linarith)
  have hp := denom_pos 1 z
  change ‖(denom 1 z)⁻¹ • z.val‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), e, inv_mul_cancel₀ (by linarith : ‖z.val‖ ≠ 0)]

theorem expand_mono (t : I) (z : Disk p) : ‖z.val‖ ≤ ‖(expand t z).val‖ := by
  simp only [expand, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (denom_pos t z))]
  rw [le_inv_mul_iff₀ (denom_pos t z)]
  exact mul_le_of_le_one_left (norm_nonneg _) (denom_le t z)

end Radial

section DiskCollar
variable (p : ℕ) (X : TopCat.{u})

def diskMotion : C(I × (diskProduct p X).space, (diskProduct p X).space) :=
  ⟨fun y => (ULift.up (expand y.1 y.2.1.down), y.2.2),
    (continuous_uliftUp.comp ((continuous_expand p).comp
      (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd.fst)))).prodMk
      continuous_snd.snd⟩

def shrinkDisk : (diskData p X).pair ⟶ diskProduct p X where
  map := TopCat.ofHom ⟨fun x => diskMotion p X (1,x),
    (diskMotion p X).continuous.comp (continuous_const.prodMk continuous_id)⟩
  mapsTo := fun x h => expand_outer x.1.down h

theorem enlargeDisk_quasi : QuasiIso (relFunctor.map (enlargeDisk p X)) := by
  have h (x : (diskProduct p X).space) : diskMotion p X (0,x) = x := by
    exact Prod.ext (congrArg ULift.up (expand_zero x.1.down)) rfl
  apply relative_inverse (enlargeDisk p X) (shrinkDisk p X)
  · refine ⟨⟨diskMotion p X,h,fun _ => rfl⟩, ?_⟩
    intro t x
    change ‖(expand t x.val.1.down).val‖ = 1
    rw [expand_boundary t x.val.1.down x.property]
    exact x.property
  · refine ⟨⟨diskMotion p X,h,fun _ => rfl⟩, ?_⟩
    intro t x
    exact lt_of_lt_of_le (show 1/2 < ‖x.val.1.down.val‖ from x.property)
      (expand_mono t x.val.1.down)

end DiskCollar

open private skeletonPair from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWTopology

lemma generatedClosed {X : Type u} [TopologicalSpace X] [CompactlyGeneratedSpace X]
    {A : Set X} (ha : IsClosed A) : CompactlyGeneratedSpace A := by
  apply uCompactlyGeneratedSpace_of_isClosed
  intro S h
  have hc : IsClosed ((Subtype.val : A → X) '' S) := by
    apply UCompactlyGeneratedSpace.isClosed
    intro T f
    let D := f ⁻¹' A
    have hd : IsClosed D := ha.preimage f.continuous
    let : CompactSpace D := isCompact_iff_compactSpace.mp hd.isCompact
    let g : C(D,A) := ⟨fun x => ⟨f x.val,x.property⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have eq : f ⁻¹' (Subtype.val '' S) = (Subtype.val : D → T) '' (g ⁻¹' S) := by
      ext t
      constructor
      · rintro ⟨x,hx,he⟩
        refine ⟨⟨t, show f t ∈ A by rw [← he]; exact x.property⟩, ?_, rfl⟩
        rw [Set.mem_preimage]
        apply Set.mem_of_eq_of_mem _ (show x ∈ S from hx)
        exact Subtype.ext he.symm
      · rintro ⟨x,hx,rfl⟩
        exact ⟨g x,hx,rfl⟩
    rw [eq]
    exact hd.isClosedMap_subtype_val _ (h (CompHaus.of D) g)
  simpa using hc.preimage (continuous_subtype_val (p := fun x => x ∈ A))

section BaseMotion
open P202.Topology
variable (B : Type u) [TopologicalSpace B] [CWStructure B] (p : ℕ)

abbrev stageDisk := diskToSkeleton B CWStructure.boundary_lands p

theorem baseMotion_exists :
    ∃ H : C(skeletonLT B (p+1), C(I, skeletonLT B (p+1))),
      (∀ x t, H (oldSkeletonInclusion B p x) t = oldSkeletonInclusion B p x) ∧
      ∀ a z t, H (stageDisk B p a z) t = stageDisk B p a (expand t z) := by
  let old : C(skeletonLT B p, C(I, skeletonLT B (p+1))) :=
    (⟨fun x => oldSkeletonInclusion B p x.1,
      (continuous_subtype_val.comp continuous_fst).subtype_mk _⟩ :
      C(↥(skeletonLT B p) × I,skeletonLT B (p+1))).curry
  let disks (a : Cell B p) : C(Disk p, C(I,skeletonLT B (p+1))) :=
    (⟨fun x => stageDisk B p a (expand x.2 x.1),
      ((characteristic B p a).continuous.comp
        ((continuous_expand p).comp continuous_swap)).subtype_mk _⟩ :
      C(↥(Disk p) × I,skeletonLT B (p+1))).curry
  obtain ⟨H,hH,_⟩ := attachmentPushout p old disks (by
    intro a z
    ext t
    change characteristic B p a (expand t (boundaryInclusion p z)) = _
    rw [expand_boundary t _ (by simpa only [boundaryInclusion, Metric.mem_sphere,
      dist_zero_right] using z.property)]
    rfl)
  exact ⟨H, fun x t => congrArg (fun f => f t) (hH.1 x),
    fun a z t => congrArg (fun f => f t) (hH.2 a z)⟩

abbrev baseMotion := (baseMotion_exists B p).choose
abbrev stageRadius := (radius_exists B p).choose

theorem stage_cases (x : skeletonLT B (p+1)) :
    (∃ y, x = oldSkeletonInclusion B p y) ∨ ∃ a z, x = stageDisk B p a z := by
  obtain ⟨y,rfl⟩ := (CWStructure.attachment_quotient p).surjective x
  rcases y with y|⟨a,z⟩
  · exact Or.inl ⟨y,rfl⟩
  · exact Or.inr ⟨a,z,rfl⟩

theorem baseMotion_zero (x : skeletonLT B (p+1)) : baseMotion B p x 0 = x := by
  rcases stage_cases B p x with ⟨y,rfl⟩|⟨a,z,rfl⟩
  · exact (baseMotion_exists B p).choose_spec.1 y 0
  · exact ((baseMotion_exists B p).choose_spec.2 a z 0).trans
      (congrArg (stageDisk B p a) (expand_zero z))

theorem baseMotion_mono (x : skeletonLT B (p+1)) (t : I) :
    stageRadius B p x ≤ stageRadius B p (baseMotion B p x t) := by
  rcases stage_cases B p x with ⟨y,rfl⟩|⟨a,z,rfl⟩
  · rw [show baseMotion B p _ t = _ from (baseMotion_exists B p).choose_spec.1 y t]
  · unfold baseMotion stageRadius
    rw [(baseMotion_exists B p).choose_spec.2, stageDisk,
      (radius_exists B p).choose_spec.2, (radius_exists B p).choose_spec.2]
    exact expand_mono t z

theorem baseMotion_outer (x : skeletonLT B (p+1)) (h : 1/2 < stageRadius B p x) :
    (baseMotion B p x 1).val ∈ skeletonLT B p := by
  rcases stage_cases B p x with ⟨y,rfl⟩|⟨a,z,rfl⟩
  · rw [show baseMotion B p _ 1 = _ from (baseMotion_exists B p).choose_spec.1 y 1]
    exact y.property
  · unfold baseMotion
    rw [(baseMotion_exists B p).choose_spec.2]
    have hz : ‖z.val‖ > 1/2 := h.trans_eq ((radius_exists B p).choose_spec.2 a z)
    have hw : (expand 1 z).val ∈ Sphere p := by
      rw [Metric.mem_sphere, dist_zero_right]
      exact expand_outer z hz
    exact CWStructure.boundary_lands p a (Set.mem_univ ⟨_,hw⟩)

end BaseMotion

section Lift
open HReplacements (continuous_forgetK continuous_toK continuous_pathProj continuous_pathSource)
variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [CWStructure B]
  (s : C(E,B)) (p : ℕ)

theorem layerGenerated : CompactlyGeneratedSpace (layer s p).space := by
  have hc : IsClosed (skeletonLT B (p+1)) := by
    obtain ⟨L,hL⟩ := skeletonPair B (p+1)
    rw [← hL]
    exact P202.Topology.subcomplexClosed L
  exact generatedClosed (hc.preimage (continuous_pathProj s))

def stageProj : C((layer s p).space, skeletonLT B (p+1)) :=
  ⟨fun x => ⟨pathProj s x.val,x.property⟩,
    ((continuous_pathProj s).comp continuous_subtype_val).subtype_mk _⟩

theorem layerMotion_exists :
    ∃ L : C(I × (layer s p).space, (layer s p).space),
      (∀ x, L (0,x) = x) ∧ ∀ t x,
        stageProj s p (L (t,x)) = baseMotion B p (stageProj s p x) t := by
  let A := (layer s p).space
  let hgen : CompactlyGeneratedSpace A := layerGenerated s p
  let a : C(A,HCG.Spec.pathSpace B) :=
    ⟨fun x => (forgetK x.val).val.2,
      (continuous_subtype_val.comp (continuous_forgetK.comp continuous_subtype_val)).snd⟩
  let b : C(A × I,B) := ⟨fun x => (baseMotion B p (stageProj s p x.1) x.2).val,
    continuous_subtype_val.comp (((baseMotion B p).continuous.comp
      ((stageProj s p).continuous.comp continuous_fst)).eval continuous_snd)⟩
  obtain ⟨F,h0,rule⟩ := HCGMaps.append a b (fun x =>
    congrArg Subtype.val (baseMotion_zero B p (stageProj s p x)).symm)
  have hs (y : A × I) : forgetK (F y) 0 = s (pathSource s y.1.val) :=
    ((rule y.1 y.2 0).1 0 (by simp)).trans (forgetK y.1.val).property
  let := HCGMaps.generatedProduct A I
  let m : C(A × I, mappingPath s) :=
    ⟨fun y => forgetK.symm ⟨(pathSource s y.1.val,F y),hs y⟩,
      continuous_toK (Continuous.subtype_mk
        (((continuous_pathSource s).comp (continuous_subtype_val.comp continuous_fst)).prodMk
          F.continuous) _)⟩
  have he (y : A × I) : pathProj s (m y) = b y := (rule y.1 y.2 1).2 y.2 (by simp)
  let l : C(A × I,A) := ⟨fun y => ⟨m y, by
    rw [he]
    exact (baseMotion B p (stageProj s p y.1) y.2).property⟩,
    by apply Continuous.subtype_mk; exact m.continuous⟩
  refine ⟨⟨fun y => l (y.2,y.1), l.continuous.comp continuous_swap⟩, ?_,
    fun t x => Subtype.ext (he (x,t))⟩
  intro x
  exact Subtype.ext (forgetK.injective (Subtype.ext (Prod.ext rfl (h0 x))))

theorem enlargeLayer_quasi : QuasiIso (relFunctor.map (enlargeLayer s p)) := by
  obtain ⟨L,h0,he⟩ := layerMotion_exists s p
  let g : (large s p (layerRadius s p)).pair ⟶ layer s p :=
    ⟨TopCat.ofHom ⟨fun x => L (1,x), L.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      by
        intro x hx
        change (stageProj s p (L (1,x))).val ∈ skeletonLT B p
        rw [he]
        exact baseMotion_outer B p (stageProj s p x) hx⟩
  apply relative_inverse (enlargeLayer s p) g
  · refine ⟨⟨L,h0,fun _ => rfl⟩, ?_⟩
    intro t x
    change (stageProj s p (L (t,x.val))).val ∈ skeletonLT B p
    rw [he]
    let y : skeletonLT B p := ⟨pathProj s x.val.val,x.property⟩
    exact Set.mem_of_eq_of_mem (congrArg Subtype.val
      ((baseMotion_exists B p).choose_spec.1 y t)) y.property
  · refine ⟨⟨L,h0,fun _ => rfl⟩, ?_⟩
    intro t x
    change 1/2 < stageRadius B p (stageProj s p (L (t,x.val)))
    rw [he]
    exact lt_of_lt_of_le x.property (baseMotion_mono B p (stageProj s p x.val) t)

end Lift

section Additivity
variable {J : Type u}
abbrev KZ := ordinaryFunctor.{0,0,u} ℤ ℤ

theorem sum_absolute {X : J → TopCat.{u}} {Y : TopCat.{u}} (f : ∀ i, X i ⟶ Y)
    (ho : ∀ i, IsOpenMap (f i))
    (hb : Function.Bijective (fun x : Σ i, X i => f x.1 x.2)) :
    IsIso (Sigma.desc fun i => KZ.map (f i)) := by
  let e : TopCat.of (Σ i, X i) ≅ Y := TopCat.isoOfHomeo
    ((Equiv.ofBijective _ hb).toHomeomorphOfContinuousOpen
      (continuous_sigma_iff.mpr (fun i => (f i).hom.continuous)) (isOpenMap_sigma.mpr ho))
  obtain ⟨h⟩ := JointTopology.Singular.ordinaryChainAdditivity ℤ J X ℤ
  let l := (coproductIsCoproduct (fun i => absC (X i))).coconePointUniqueUpToIso h
  have eq : (Sigma.desc fun i => KZ.map (f i)) = l.hom ≫ KZ.map e.hom := by
    apply Sigma.hom_ext
    intro i
    have hi : Sigma.ι _ i ≫ l.hom = KZ.map (TopCat.sigmaι X i) :=
      IsColimit.comp_coconePointUniqueUpToIso_hom _ _ (Discrete.mk i)
    erw [Sigma.ι_comp_desc, ← Category.assoc, hi, ← KZ.map_comp]
    rfl
  rw [eq]
  infer_instance

theorem sum_relative {P : J → Pair.{u}} {Q : Pair.{u}} (f : ∀ i, P i ⟶ Q)
    (hx : IsIso (Sigma.desc fun i => KZ.map (f i).map))
    (ha : IsIso (Sigma.desc fun i => KZ.map (f i).restrict)) :
    IsIso (Sigma.desc fun i => relFunctor.map (f i)) := by
  let d := Sigma.desc fun i => KZ.map (f i).map
  let a := Sigma.desc fun i => KZ.map (f i).restrict
  let b := Sigma.desc fun i => relFunctor.map (f i)
  let v := Sigma.desc fun i => projection KZ (P i) ≫ Sigma.ι (fun i => relFunctor.obj (P i)) i
  let t := inv d ≫ v
  have ht (i : J) : KZ.map (f i).map ≫ t =
      projection KZ (P i) ≫ Sigma.ι (fun i => relFunctor.obj (P i)) i := by
    have hi : Sigma.ι _ i ≫ d = KZ.map (f i).map := Sigma.ι_comp_desc _ _
    rw [← hi, Category.assoc, show d ≫ t = v by simp [t], Sigma.ι_comp_desc]
  have hz : inclusion KZ Q ≫ t = 0 := by
    apply (cancel_epi a).mp
    apply Sigma.hom_ext
    intro i
    unfold a
    rw [Sigma.ι_comp_desc_assoc, ← Category.assoc, ← inclusion_square, Category.assoc, ht]
    simp [projection, inclusion]
  let w := cokernel.desc (inclusion KZ Q) t hz
  have hw : projection KZ Q ≫ w = t := cokernel.π_desc _ _ _
  refine ⟨w, ?_, ?_⟩
  · apply Sigma.hom_ext
    intro i
    apply (cancel_epi (projection KZ (P i))).mp
    rw [Sigma.ι_comp_desc_assoc, ← Category.assoc]
    change (projection KZ (P i) ≫ relativeMap KZ (f i)) ≫ w = _
    rw [projection_map, Category.assoc, hw, ht, Category.comp_id]
  · apply (cancel_epi (projection KZ Q)).mp
    erw [← Category.assoc, hw, Category.comp_id]
    apply (cancel_epi d).mp
    apply Sigma.hom_ext
    intro i
    unfold d
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, ← Category.assoc, ht,
      Category.assoc, Sigma.ι_comp_desc]
    exact projection_map KZ (f i)

end Additivity

section Partition
variable {J : Type u} (Q : Pair.{u}) (U : J → Set Q.space)

def piece (i : J) : Pair.{u} := ⟨TopCat.of (U i), Subtype.val ⁻¹' Q.subspace⟩

def pieceIn (i : J) : piece Q U i ⟶ Q :=
  ⟨TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩,fun _ h => h⟩

theorem pieces_split (ho : ∀ i, IsOpen (U i)) (hu : ∀ x, ∃! i, x ∈ U i) :
    splits (pieceIn Q U) := by
  have hi : IsIso (Sigma.desc fun i => relFunctor.map (pieceIn Q U i)) := by
    apply sum_relative
    · apply sum_absolute _ (fun i => (ho i).isOpenMap_subtype_val)
      constructor
      · rintro ⟨i,x⟩ ⟨j,y⟩ h
        change x.val = y.val at h
        have hij := (hu x.val).unique (show x.val ∈ U i from x.property)
          (show x.val ∈ U j by rw [h]; exact y.property)
        subst j
        cases Subtype.ext h
        rfl
      · intro x
        obtain ⟨i,h,_⟩ := hu x
        exact ⟨⟨i,⟨x,h⟩⟩,rfl⟩
    · apply sum_absolute
      · intro i
        let e : (piece Q U i).sub ≃ₜ {x : Q.sub // x.val ∈ U i} :=
          { toFun := fun x => ⟨⟨x.val.val,x.property⟩,x.val.property⟩
            invFun := fun y => ⟨⟨y.val.val,y.property⟩,y.val.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := by apply Continuous.subtype_mk; apply Continuous.subtype_mk; fun_prop
            continuous_invFun := by apply Continuous.subtype_mk; apply Continuous.subtype_mk; fun_prop }
        exact ((ho i).preimage (continuous_subtype_val (p := fun x => x ∈ Q.subspace))).isOpenMap_subtype_val.comp e.isOpenMap
      · constructor
        · rintro ⟨i,x⟩ ⟨j,y⟩ h
          have he : x.val.val = y.val.val := congrArg Subtype.val h
          have hij := (hu x.val.val).unique (show x.val.val ∈ U i from x.val.property)
            (show x.val.val ∈ U j by rw [he]; exact y.val.property)
          subst j
          have e : x = y := Subtype.ext (Subtype.ext he)
          cases e
          rfl
        · intro x
          obtain ⟨i,h,_⟩ := hu x.val
          exact ⟨⟨i,⟨⟨x.val,h⟩,x.property⟩⟩,rfl⟩
  unfold splits
  infer_instance

end Partition

section Interiors
open P202.Topology
variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [CWStructure B]
  (s : C(E,B)) (p : ℕ)

abbrev inside := (large s p (layerRadius s p)).excised
abbrev localDisk (a : Cell B p) := (diskData p (fiber s p a)).excised

def region (a : Cell B p) : Set (inside s p).space :=
  {x | pathProj s x.val.val ∈ openCell B p a}

theorem region_unique (x : (inside s p).space) : ∃! a, x ∈ region s p a := by
  have hn : stageRadius B p (stageProj s p x.val) ≠ 1 := x.property
  rcases stage_cases B p (stageProj s p x.val) with ⟨y,hy⟩ | ⟨a,z,hz⟩
  · rw [hy] at hn
    exact (hn ((radius_exists B p).choose_spec.1 y)).elim
  rw [hz] at hn
  have hlt : ‖z.val‖ < 1 := lt_of_le_of_ne
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using z.property)
    (fun he => hn (((radius_exists B p).choose_spec.2 a z).trans he))
  have ha : pathProj s x.val.val ∈ openCell B p a :=
    ⟨⟨z.val,by simpa only [Metric.mem_ball, dist_zero_right] using hlt⟩,
      congrArg Subtype.val hz.symm⟩
  refine ⟨a, ha, ?_⟩
  intro b hb
  have eq : (⟨p,b⟩ : Σ n, Cell B n) = ⟨p,a⟩ :=
    CWStructure.disjoint_interiors.elim_set (Set.mem_univ _) (Set.mem_univ _) _ hb ha
  exact eq_of_heq (Sigma.mk.inj eq).2

theorem region_open (a : Cell B p) : IsOpen (region s p a) := by
  classical
  let d (b : Cell B p) : C(Disk p,ℝ) :=
    if b = a then ⟨fun z => ‖z.val‖, continuous_subtype_val.norm⟩ else ContinuousMap.const _ 1
  obtain ⟨r,hr,_⟩ := attachmentPushout p (ContinuousMap.const (skeletonLT B p) (1:ℝ)) d (by
    intro b z
    unfold d
    split
    · change ‖z.val‖ = 1
      simpa only [Metric.mem_sphere, dist_zero_right] using z.property
    · rfl)
  have he (x : (inside s p).space) (b : Cell B p) (hx : x ∈ region s p b) :
      r (stageProj s p x.val) < 1 ↔ b = a := by
    obtain ⟨z,hz⟩ := (show pathProj s x.val.val ∈ openCell B p b from hx)
    have h : stageProj s p x.val =
        diskToSkeleton B CWStructure.boundary_lands p b (interiorInclusion p z) :=
      Subtype.ext hz.symm
    rw [h,hr.2]
    unfold d
    split
    · rename_i e
      exact iff_of_true (show ‖z.val‖ < 1 by
        simpa only [Metric.mem_ball, dist_zero_right] using z.property) e
    · rename_i e
      exact iff_of_false (lt_irrefl _) e
  have eq : region s p a = {x : (inside s p).space | r (stageProj s p x.val) < 1} := by
    ext x
    obtain ⟨b,hb,_⟩ := region_unique s p x
    exact ⟨fun h => (he x a h).mpr rfl, fun h => (he x b hb).mp h ▸ hb⟩
  rw [eq]
  exact isOpen_lt (r.continuous.comp ((stageProj s p).continuous.comp continuous_subtype_val))
    continuous_const

abbrev localPiece (a : Cell B p) := piece (inside s p) (region s p) a

def localMap (a : Cell B p) : localDisk s p a ⟶ localPiece s p a where
  map := TopCat.ofHom ⟨fun x => ⟨(collarMap s p a).excised.map x, by
    let z := x.val.1.down
    have hlt : ‖z.val‖ < 1 := lt_of_le_of_ne
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using z.property) x.property
    exact ⟨⟨z.val,by simpa only [Metric.mem_ball, dist_zero_right] using hlt⟩,
      (endpoint_appendSpoke s p a z x.val.2).symm⟩⟩,
    by apply Continuous.subtype_mk; exact (collarMap s p a).excised.map.hom.continuous⟩
  mapsTo := fun _ hx => (collarMap s p a).excised.mapsTo hx

theorem geometric_of_local (h : ∀ a, QuasiIso (relFunctor.map (localMap s p a))) :
    splits (diskMap s p) := by
  apply (geometric_iff_excised s p (fun a => enlargeDisk_quasi p (fiber s p a))
    (enlargeLayer_quasi s p)).mpr
  apply (splits_square (fun a => (collarMap s p a).excised)
    (pieceIn (inside s p) (region s p)) (localMap s p) (𝟙 _)
    (fun _ => PairMap.ext _ _ rfl) h (by rw [relFunctor.map_id]; infer_instance)).mpr
  exact pieces_split _ _ (region_open s p) (region_unique s p)

end Interiors

lemma generatedOpen {X : Type u} [TopologicalSpace X] [CompactlyGeneratedSpace X]
    {A : Set X} (ha : IsOpen A) : CompactlyGeneratedSpace A := by
  apply uCompactlyGeneratedSpace_of_isOpen
  intro S h
  have hc : IsOpen ((Subtype.val : A → X) '' S) := by
    apply UCompactlyGeneratedSpace.isOpen
    intro T f
    let D := f ⁻¹' A
    have hd : IsOpen D := ha.preimage f.continuous
    let : LocallyCompactSpace D := hd.locallyCompactSpace
    let g : C(D,A) := ⟨fun x => ⟨f x.val,x.property⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have eq : f ⁻¹' (Subtype.val '' S) = (Subtype.val : D → T) '' (g ⁻¹' S) := by
      ext t
      constructor
      · rintro ⟨x,hx,he⟩
        refine ⟨⟨t, show f t ∈ A by rw [← he]; exact x.property⟩, ?_, rfl⟩
        rw [Set.mem_preimage]
        apply Set.mem_of_eq_of_mem _ (show x ∈ S from hx)
        exact Subtype.ext he.symm
      · rintro ⟨x,hx,rfl⟩
        exact ⟨g x,hx,rfl⟩
    rw [eq]
    apply hd.isOpenMap_subtype_val
    exact UCompactlyGeneratedSpace.isOpen fun K k => h K (g.comp k)
  simpa using hc.preimage (continuous_subtype_val (p := fun x => x ∈ A))

section Trivialization
open HReplacements (continuous_forgetK continuous_pathProj continuous_pathSource)
variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [CWStructure B]
  (s : C(E,B)) (p : ℕ) (a : Cell B p)

theorem localGenerated : CompactlyGeneratedSpace (localPiece s p a).space := by
  let : CompactlyGeneratedSpace (layer s p).space := layerGenerated s p
  have h : CompactlyGeneratedSpace (inside s p).space :=
    generatedOpen (X := (layer s p).space) (isClosed_eq (layerRadius s p).continuous (continuous_const (y := 1))).isOpen_compl
  exact generatedOpen (region_open s p a)

theorem diskGenerated : CompactlyGeneratedSpace (localDisk s p a).space := by
  let X := fiber s p a
  let Y := bigDisk.{u} p
  let : CompactlyGeneratedSpace (X × Y) :=
    HCGMaps.generatedProduct (hofib s (characteristic B p a (origin p))) (ULift.{u} (Disk p))
  have h : CompactlyGeneratedSpace (Y × X) := by
    apply uCompactlyGeneratedSpace_of_continuous_maps
    intro Z _ f test
    have h : Continuous (f ∘ Prod.swap : X × Y → Z) :=
      continuous_from_uCompactlyGeneratedSpace.{u} _ fun K k =>
        test K ⟨_,continuous_swap.comp k.continuous⟩
    exact h.comp continuous_swap
  exact generatedOpen (X := Y × X) (isClosed_eq (diskRadius p X).continuous (continuous_const (y := 1))).isOpen_compl

def coord : C((localPiece s p a).space, Disk p) where
  toFun x := interiorInclusion p ((cellHomeomorph p a).symm
    ⟨pathProj s x.val.val.val,x.property⟩)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_val
    apply (cellHomeomorph p a).symm.continuous.comp
    apply Continuous.subtype_mk
    exact (continuous_pathProj s).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))

theorem coord_eq (x : (localPiece s p a).space) :
    pathProj s x.val.val.val = characteristic B p a (coord s p a x) :=
  congrArg Subtype.val ((cellHomeomorph p a).apply_symm_apply
    ⟨pathProj s x.val.val.val,x.property⟩).symm

theorem coord_radius (x : (localPiece s p a).space) :
    layerRadius s p x.val.val = ‖(coord s p a x).val‖ := by
  refine Eq.trans ?_ ((radius_exists B p).choose_spec.2 a (coord s p a x))
  exact congrArg (stageRadius B p) (Subtype.ext (coord_eq s p a x))

theorem coord_localMap (x : (localDisk s p a).space) :
    coord s p a ((localMap s p a).map x) = x.val.1.down := by
  let z := x.val.1.down
  have h : ‖z.val‖ < 1 := lt_of_le_of_ne
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using z.property) x.property
  let w : OpenDisk p := ⟨z.val,by simpa only [Metric.mem_ball, dist_zero_right] using h⟩
  have e : (⟨pathProj s (appendSpoke s p a z x.val.2),
      ((localMap s p a).map x).property⟩ : openCell B p a) = cellHomeomorph p a w :=
    Subtype.ext (endpoint_appendSpoke s p a z x.val.2)
  exact congrArg (interiorInclusion p) ((congrArg (cellHomeomorph p a).symm e).trans
    ((cellHomeomorph p a).symm_apply_apply w))

def localPoint (x : (localPiece s p a).space) :
    hofib s (characteristic B p a (coord s p a x)) :=
  forgetK.symm ⟨x.val.val.val,coord_eq s p a x⟩

theorem point_cont : Continuous fun x => (forgetK (localPoint s p a x)).val :=
  continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)

theorem jointSpoke {A : Type u} [TopologicalSpace A] {z : A → ↥(Disk p)}
    (hz : Continuous z) :
    C4_2.Joint (fun x => spoke p a (z x)) :=
  (characteristic B p a).continuous.comp
    (((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp (hz.comp continuous_fst))).subtype_mk _)

def localInverse : localPiece s p a ⟶ localDisk s p a where
  map := TopCat.ofHom ⟨fun x => ⟨(ULift.up (coord s p a x),
    move s (spoke p a (coord s p a x)).symm (localPoint s p a x)), by
      change ‖(coord s p a x).val‖ ≠ 1
      rw [← coord_radius]
      exact x.val.property⟩, by
    let := localGenerated s p a
    apply Continuous.subtype_mk
    exact (continuous_uliftUp.comp (coord s p a).continuous).prodMk
      (C4_2.continuousFiber s (C4_2.continuousMove s (localPoint s p a) (point_cont s p a)
        (jointSpoke p a (coord s p a).continuous).rev))⟩
  mapsTo := by
    intro x hx
    change 1/2 < ‖(coord s p a x).val‖
    rw [← coord_radius]
    exact hx

theorem inverse_second (x : (localDisk s p a).space) :
    ((localInverse s p a).map ((localMap s p a).map x)).val.2 =
      move s (spoke p a x.val.1.down).symm (move s (spoke p a x.val.1.down) x.val.2) := by
  have aux (z w : Disk p) (h : z = w)
      (v : hofib s (characteristic B p a z)) (u : hofib s (characteristic B p a w))
      (hv : (forgetK v).val = (forgetK u).val) :
      move s (spoke p a z).symm v = move s (spoke p a w).symm u := by
    subst w
    rw [show v = u from forgetK.injective (Subtype.ext hv)]
  exact aux _ _ (coord_localMap s p a x) (localPoint s p a ((localMap s p a).map x)) _ rfl

theorem disk_homotopy :
    Nonempty (PairHomotopy (𝟙 (localDisk s p a)) (localMap s p a ≫ localInverse s p a)) := by
  let D := (localDisk s p a).space
  let : CompactlyGeneratedSpace D := diskGenerated s p a
  let := HCGMaps.generatedProduct D I
  let b := characteristic B p a (origin p)
  let x : D → hofib s b := fun y => y.val.2
  have hx : Continuous fun y => (forgetK (x y)).val :=
    continuous_subtype_val.comp (continuous_forgetK.comp continuous_subtype_val.snd)
  let z : D → ↥(Disk p) := fun y => y.val.1.down
  have hz : Continuous z := continuous_uliftDown.comp continuous_subtype_val.fst
  have h := (C4_2.jointTrack s x hx).cancel (jointSpoke p a hz)
  let R (y : D) (l : Path (s (pathSource s (forgetK (x y)).val)) b) : D :=
    ⟨(y.val.1,pack s (pathSource s (forgetK (x y)).val) l),y.property⟩
  have hh : ContinuousMap.HomotopicWith (localMap s p a ≫ localInverse s p a).map.hom
      (ContinuousMap.id D) (fun f => ∀ y, (f y).val.1 = y.val.1) := by
    refine C4_2.realize h R ?_ _ _ ?_ (fun _ => rfl)
      (fun y u : D => u.val.1 = y.val.1) (fun _ _ => rfl)
    · intro W hW
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.comp continuous_fst).fst.prodMk
        (C4_2.continuousFiber (X := D × I) s (C4_2.continuousPack (X := D × I) s
          ((continuous_pathSource s).comp (hx.comp continuous_fst)) hW))
    · intro y
      exact Subtype.ext (Prod.ext (congrArg ULift.up (coord_localMap s p a y).symm)
        (inverse_second s p a y).symm)
  obtain ⟨H⟩ := hh
  refine ⟨⟨H.toHomotopy.symm, ?_⟩⟩
  intro t y
  change 1/2 < ‖(H (unitInterval.symm t,y.val)).val.1.down.val‖
  rw [show (H (unitInterval.symm t,y.val)).val.1 = y.val.val.1 from H.prop' _ _]
  exact y.property

def replacePoint (x : (localPiece s p a).space)
    (v : hofib s (characteristic B p a (coord s p a x))) : (localPiece s p a).space := by
  let y := (forgetK v).val
  have hy : pathProj s y = pathProj s x.val.val.val :=
    (show pathProj s y = _ from (forgetK v).property).trans (coord_eq s p a x).symm
  let w : (layer s p).space := ⟨y,by rw [hy]; exact x.val.val.property⟩
  have hw : layerRadius s p w = layerRadius s p x.val.val :=
    congrArg (stageRadius B p) (Subtype.ext hy)
  exact ⟨⟨w,by change layerRadius s p w ≠ 1; rw [hw]; exact x.val.property⟩,
    by change pathProj s y ∈ openCell B p a; rw [hy]; exact x.property⟩

theorem piece_homotopy :
    Nonempty (PairHomotopy (𝟙 (localPiece s p a)) (localInverse s p a ≫ localMap s p a)) := by
  let D := (localPiece s p a).space
  let : CompactlyGeneratedSpace D := localGenerated s p a
  let := HCGMaps.generatedProduct D I
  let x := localPoint s p a
  let b := fun y : D => characteristic B p a (coord s p a y)
  have h := (C4_2.jointTrack s x (point_cont s p a)).cancel
    (jointSpoke p a (coord s p a).continuous).rev
  simp only [Path.symm_symm] at h
  let R (y : D) (l : Path (s (pathSource s (forgetK (x y)).val)) (b y)) : D :=
    replacePoint s p a y (pack s (pathSource s (forgetK (x y)).val) l)
  let r := fun y : D => layerRadius s p y.val.val
  have hh : ContinuousMap.HomotopicWith (localInverse s p a ≫ localMap s p a).map.hom
      (ContinuousMap.id D) (fun f => ∀ y, r (f y) = r y) := by
    refine C4_2.realize h R ?_ _ _ (fun _ => rfl) (fun _ => rfl)
      (fun y u : D => r u = r y) ?_
    · intro W hW
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact C4_2.continuousPack (X := D × I) s
        ((continuous_pathSource s).comp ((point_cont s p a).comp continuous_fst)) hW
    · intro y l
      exact congrArg (stageRadius B p) (Subtype.ext (l.target.trans (coord_eq s p a y).symm))
  obtain ⟨H⟩ := hh
  refine ⟨⟨H.toHomotopy.symm, ?_⟩⟩
  intro t y
  change 1/2 < r (H (unitInterval.symm t,y.val))
  rw [show r (H (unitInterval.symm t,y.val)) = r y.val from H.prop' _ _]
  exact y.property

theorem geometric : GeometricQuasi.{u} := by
  intro E B _ _ _ s p
  apply geometric_of_local s p
  intro a
  exact relative_inverse _ (localInverse s p a) (disk_homotopy s p a).some
    (piece_homotopy s p a).some

end Trivialization

section DiskClass
abbrev integers := ModuleCat.of ℤ ℤ
abbrev concentration (p : ℕ) := (single (ModuleCat ℤ) (.down ℤ) (p : ℤ)).obj integers

theorem disk_exact (p : ℕ) (n : ℤ) (hn : n ≠ p) : (relC (diskPair p)).ExactAt n := by
  rw [exactAt_iff_isZero_homology]
  by_cases h : n < 0
  · exact (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (diskPair p) n h).2
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
  exact (JointTopology.Singular.diskHomology ℤ ℤ p q).2 (by omega)

theorem disk_equivalence (p : ℕ) (η : Chains ℤ (disk p) p) (h : Fundamental p η) :
    ∃ e : HomotopyEquiv (concentration p) (relC (diskPair p)),
      e.hom.f p ((singleObjXSelf (.down ℤ) (p : ℤ) integers).inv 1) =
        projectChain (diskPair p) η := by
  let K := relC (diskPair p)
  let S := concentration p
  let n : ℤ := p
  obtain ⟨x,hx,e,he⟩ := h
  let u : integers ⟶ K.cycles n := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ x)
  let f : S ⟶ K := mkHomFromSingle (K := K) (j := n) (u ≫ K.iCycles n)
    (fun k _ => by rw [Category.assoc, iCycles_d, comp_zero])
  have hf : f.f n = (singleObjXSelf (.down ℤ) n integers).hom ≫ u ≫ K.iCycles n :=
    mkHomFromSingle_f _ _
  have hc : cyclesMap f n = (singleObjCyclesSelfIso (.down ℤ) n integers).hom ≫ u := by
    apply (cancel_mono (K.iCycles n)).mp
    rw [cyclesMap_i, hf, singleObjCyclesSelfIso_hom, Category.assoc, Category.assoc]
  let i : K.homology n ≅ integers := e.toModuleIso
  have hu : u ≫ K.homologyπ n ≫ i.hom = 𝟙 integers := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change e (K.homologyπ n (LinearMap.toSpanSingleton ℤ _ x 1)) = 1
    rw [LinearMap.toSpanSingleton_apply_one]
    exact he
  have hh : homologyMap f n ≫ i.hom = (singleObjHomologySelfIso (.down ℤ) n integers).hom := by
    apply (cancel_epi (S.homologyπ n)).mp
    rw [homologyπ_naturality_assoc, hc, Category.assoc, hu, Category.comp_id,
      homologyπ_singleObjHomologySelfIso_hom]
  have hq : QuasiIso f := by
    rw [quasiIso_iff]
    intro j
    by_cases h : j = n
    · subst j
      rw [quasiIsoAt_iff_isIso_homologyMap]
      have : IsIso (homologyMap f n ≫ i.hom) := by rw [hh]; infer_instance
      exact IsIso.of_isIso_comp_right _ i.hom
    · exact (quasiIsoAt_iff_exactAt f j (exactAt_single_obj _ _ _ _ h)).mpr
        (disk_exact p j h)
  have hp (j : ℤ) : Projective (S.X j) := by
    by_cases h : j = n
    · subst j
      exact Projective.of_iso (singleObjXSelf (.down ℤ) n integers).symm
        (ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ))
    exact (isZero_single_obj_X _ _ _ _ h).projective
  let hk := P202.RelativeCupProduct.ordinary_relative_projective ℤ (diskPair p)
  obtain ⟨w,hw⟩ := upgrade ℤ
    (fun j hj => isZero_single_obj_X (.down ℤ) n integers j (by unfold n; omega))
    (fun j hj => (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (diskPair p) j hj).1) f
  refine ⟨w, ?_⟩
  rw [hw, hf, ← ModuleCat.comp_apply, Iso.inv_hom_id_assoc]
  change K.iCycles n (LinearMap.toSpanSingleton ℤ _ x 1) = _
  rw [LinearMap.toSpanSingleton_apply_one]
  exact hx

end DiskClass

section RelativeEZ
open P202Specs.EilenbergZilber
open private range_factor from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.EZ
abbrev NC := ChainComplex (ModuleCat.{u} ℤ) ℕ
abbrev NZ := chainFunctor.{0,0,u} ℤ ℤ

theorem iso_of_quotient {K L M : NC.{u}} (a : K ⟶ L) (b : L ⟶ M) [Epi b]
    (h : ∀ n, (b.f n).hom.ker = (a.f n).hom.range) :
    ∃ i : cokernel a ≅ M, cokernel.π a ≫ i.hom = b := by
  have hz : a ≫ b = 0 := by
    ext n x
    exact (show a.f n x ∈ (b.f n).hom.ker by rw [h]; exact ⟨x,rfl⟩)
  let d := cokernel.desc a b hz
  have hd : cokernel.π a ≫ d = b := cokernel.π_desc _ _ _
  have hi (n : ℕ) : IsIso (d.f n) := by
    let q := (cokernel.π a).f n
    have eq : q ≫ d.f n = b.f n := congrArg (fun f => f.f n) hd
    have he : Epi (d.f n) := epi_of_epi_fac eq
    have hm : Mono (d.f n) := by
      apply (ModuleCat.mono_iff_ker_eq_bot _).mpr
      apply eq_bot_iff.mpr
      intro y hy
      obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective q).mp inferInstance y
      have hx : x ∈ (b.f n).hom.ker := by rw [← eq]; exact hy
      rw [h] at hx
      have hk : (a.f n).hom.range = q.hom.ker :=
        ((ShortComplex.cokernelSequence_exact a).map
          (HomologicalComplex.eval (ModuleCat ℤ) _ n)).moduleCat_range_eq_ker
      rw [hk] at hx
      exact (show q x = 0 from hx)
    exact isIso_of_mono_of_epi _
  have := HomologicalComplex.Hom.isIso_of_components d
  exact ⟨asIso d, hd⟩

abbrev outsideSphere (p : ℕ) : Set (bigDisk.{u} p) := {z | ‖z.down.val‖ = 1}

theorem productRange_disk (p : ℕ) (X : TopCat.{u}) (n : ℕ) :
    productPair ℤ (bigDisk p) X (outsideSphere p) ∅ n =
      ((inclusion NZ (diskProduct p X)).f n).hom.range := by
  let A := outsideSphere.{u} p
  let D := bigDisk.{u} p
  let P := diskProduct p X
  let j := productMap (subspaceInclusion D A) (𝟙 X)
  let k := productMap (𝟙 D) (subspaceInclusion X ∅)
  apply le_antisymm
  · apply sup_le
    · exact range_factor ℤ j P.inclusion
        (TopCat.ofHom ⟨fun y => ⟨(y.1.val,y.2),y.1.property⟩,
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _⟩) rfl n
    · exact range_factor ℤ k P.inclusion
        (TopCat.ofHom ⟨fun y => ⟨(y.1,y.2.val),False.elim y.2.property⟩,
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩) rfl n
  · exact le_sup_of_le_left (range_factor ℤ P.inclusion j
      (TopCat.ofHom ⟨fun y => (⟨y.val.1,y.property⟩,y.val.2),
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val)⟩) rfl n)

theorem relative_disk_shuffle (p : ℕ) (X : TopCat.{u}) :
    ∃ (D : NC.{u}) (q : tensorComplex ℤ (bigDisk p) X ⟶ D)
      (e : HomotopyEquiv D (nonnegative ℤ ℤ (diskProduct p X))), Epi q ∧
      ∀ n, (q.f n).hom.ker = tensorPair ℤ (bigDisk p) X (outsideSphere p) ∅ n ∧
        q.f n ≫ e.hom.f n = ModuleCat.ofHom (shuffle ℤ (bigDisk p) X n) ≫
          (projection NZ (diskProduct p X)).f n := by
  obtain ⟨C,D,b,q,e,hb,hq,h⟩ :=
    JointTopology.EZ.relativeEquivalence ℤ (bigDisk p) X (outsideSphere p) ∅
  obtain ⟨i,hi⟩ := iso_of_quotient (inclusion NZ (diskProduct p X)) b
    (fun n => (h n).1.trans (productRange_disk p X n))
  refine ⟨D,q,e.symm.trans (HomotopyEquiv.ofIso i.symm),hq,fun n => ⟨(h n).2.1,?_⟩⟩
  have hx : (projection NZ (diskProduct p X)).f n ≫ i.hom.f n = b.f n :=
    congrArg (fun f => f.f n) hi
  change q.f n ≫ e.inv.f n ≫ i.inv.f n = _
  rw [← Category.assoc, (h n).2.2.2, ← hx, Category.assoc, Category.assoc,
    ← comp_f, i.hom_inv_id, id_f, Category.comp_id]

end RelativeEZ

section Grading
open P202Specs.EilenbergZilber

lemma deg (n : ℕ) : (degreeEmbedding 0).f n = (n : ℤ) := zero_add _
abbrev extendZ (D : NC.{u}) := D.extend (degreeEmbedding 0)
abbrev incZ (D : NC.{u}) (n : ℕ) := D.extendXIso (degreeEmbedding 0) (deg n)

def relGrading (P : Pair.{u}) (i : ℤ) :
    (extendZ (nonnegative ℤ ℤ P)).X i ≅ (relC P).X i :=
  match i with
  | .ofNat n => incZ _ n ≪≫ (ordinaryDegreeIso ℤ ℤ P n).symm
  | .negSucc n => (isZero_extend_X _ _ _ (fun i => by rw [deg]; omega)).iso
      (P202.RelativeSingularChains.ordinary_negative ℤ ℤ P _ (by omega)).1

def relExtension (P : Pair.{u}) : extendZ (nonnegative ℤ ℤ P) ≅ relC P :=
  HomologicalComplex.Hom.isoOfComponents (relGrading P) (by
    intro i j hij
    cases j with
    | negSucc n => exact (P202.RelativeSingularChains.ordinary_negative ℤ ℤ P _ (by omega)).1.eq_of_tgt _ _
    | ofNat n =>
      have hi : i = ((n+1 : ℕ) : ℤ) := by change (n : ℤ) + 1 = i at hij; omega
      subst i
      change ((incZ _ (n+1)).hom ≫ (ordinaryDegreeIso ℤ ℤ P (n+1)).inv) ≫
          (relC P).d ((n+1 : ℕ) : ℤ) (n : ℤ) =
        (extendZ (nonnegative ℤ ℤ P)).d ((n+1 : ℕ) : ℤ) (n : ℤ) ≫
          ((incZ _ n).hom ≫ (ordinaryDegreeIso ℤ ℤ P n).inv)
      unfold extendZ incZ
      rw [extend_d_eq _ _ (deg (n+1)) (deg n)]
      apply (cancel_mono (ordinaryDegreeIso ℤ ℤ P n).hom).mp
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
      exact congrArg (_ ≫ ·) (P202.RelativeSingularChains.ordinary_boundary ℤ ℤ P n))

def pureTotal {Y X : TopCat.{u}} {p q : ℕ} (v : Chains ℤ Y p) (z : Chains ℤ X q) :
    Total ℤ Y X (p+q) :=
  Pi.single (M := fun i : Diagonal (p+q) => Summand ℤ Y X i.val.1 i.val.2)
    ⟨(p,q),rfl⟩ (v ⊗ₜ[ℤ] z)

lemma shuffle_pure {Y X : TopCat.{u}} {p q : ℕ} (v : Chains ℤ Y p) (z : Chains ℤ X q) :
    shuffle ℤ Y X (p+q) (pureTotal v z) = shuffleComponent ℤ Y X p q (v ⊗ₜ[ℤ] z) := by
  let k : Diagonal (p+q) := ⟨(p,q),rfl⟩
  unfold shuffle
  rw [LinearMap.sum_apply, Finset.sum_eq_single k]
  · simp only [LinearMap.comp_apply, LinearMap.proj_apply, pureTotal, k,
      Pi.single_eq_same]
    rfl
  · intro i _ hi
    simp [pureTotal, Pi.single_eq_of_ne hi, k] at *
  · simp

def TensorStep : Prop :=
  ∀ (p : ℕ) (X : TopCat.{u}) (η : Chains ℤ (disk p) p), Fundamental p η →
    ∀ (D : NC.{u}) (b : tensorComplex ℤ (bigDisk p) X ⟶ D), Epi b →
      (∀ n, (b.f n).hom.ker = tensorPair ℤ (bigDisk p) X (outsideSphere p) ∅ n) →
      ∃ f : shifted p X ⟶ extendZ D, QuasiIso f ∧
        ∀ (q : ℕ) (z : Chains ℤ X q),
          f.f ((p+q : ℕ) : ℤ) (((absC X).XIsoOfEq
            (show (q : ℤ) = ((p+q : ℕ) : ℤ) - p by omega)).hom (insertChain z)) =
            (incZ D (p+q)).inv (b.f (p+q) (pureTotal (raiseChain p η) z))

theorem diskQuasi_of_tensor (h : TensorStep.{u}) : DiskQuasi.{u} := by
  intro p X η hη
  obtain ⟨D,b,e,hb,he⟩ := relative_disk_shuffle p X
  obtain ⟨f,hf,hz⟩ := h p X η hη D b hb (fun n => (he n).1)
  let P := diskProduct p X
  have := e.quasiIso_hom
  refine ⟨f ≫ extendMap e.hom (degreeEmbedding 0) ≫ (relExtension P).hom, ?_, by infer_instance⟩
  intro q z
  let n := p+q
  rw [comp_f, ModuleCat.comp_apply, hz, comp_f, extendMap_f _ _ (deg (p+q))]
  change (((incZ D n).hom ≫ e.hom.f n ≫ (incZ _ n).inv) ≫
      (incZ _ n).hom ≫ (ordinaryDegreeIso ℤ ℤ P n).inv)
      ((incZ D n).inv (b.f n (pureTotal (raiseChain p η) z))) = _
  rw [← ModuleCat.comp_apply]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [← ModuleCat.comp_apply, ← Category.assoc, (he n).2]
  have hd := P202.RelativeSingularChains.ordinary_degree ℤ ℤ P n
  have hp : (projection NZ P).f n ≫ (ordinaryDegreeIso ℤ ℤ P n).inv =
      (ordinaryNonnegativeIso ℤ ℤ P.space n).inv ≫ (projection KZ P).f n := by
    apply (cancel_mono (ordinaryDegreeIso ℤ ℤ P n).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hd,
      Iso.inv_hom_id_assoc]
  erw [Category.assoc, hp, ModuleCat.comp_apply]
  change ((ordinaryNonnegativeIso ℤ ℤ P.space n).inv ≫ (projection KZ P).f n)
    (shuffle ℤ (bigDisk p) X (p+q) (pureTotal (raiseChain p η) z)) = _
  rw [shuffle_pure]
  rfl

end Grading

section Lowering
/-- Compare the simplices occurring on the left in the total tensor with
the small simplices on which the disk homology calculation is stated. -/
def upSimplex (p n : ℕ) : Simplex (disk p) n ≃ Simplex (bigDisk.{u} p) n :=
  (simplexEquiv (disk p) n).trans
    ((Homeomorph.continuousMapCongr (Homeomorph.refl _)
      Homeomorph.ulift.symm).trans (simplexEquiv (bigDisk.{u} p) n).symm)

def diskChains (p n : ℕ) : Chains ℤ (disk p) n ≃ₗ[ℤ] Chains ℤ (bigDisk.{u} p) n :=
  Finsupp.mapDomain.linearEquiv ℤ ℤ (upSimplex p n)

theorem diskChains_top (p : ℕ) (η : Chains ℤ (disk p) p) :
    diskChains.{u} p p η = raiseChain p η := by
  change Finsupp.mapDomain (upSimplex p p) η = _
  unfold raiseChain
  congr 1

theorem diskChains_boundary (p n : ℕ) (v : Chains ℤ (disk p) (n+1)) :
    boundary ℤ ℤ (bigDisk.{u} p) n (diskChains p (n+1) v) =
    diskChains p n (boundary ℤ ℤ (disk p) n v) := by
  have h (i : Fin (n+2)) (sig : Simplex (disk p) (n+1)) :
      face i (upSimplex.{u} p (n+1) sig) = upSimplex p n (face i sig) := by
    apply (simplexEquiv _ _).injective
    rw [P202.SingularChains.simplexEquiv_face]
    simp only [upSimplex, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  suffices H : (boundary ℤ ℤ (bigDisk.{u} p) n).comp (diskChains p (n+1)).toLinearMap =
      (diskChains p n).toLinearMap.comp (boundary ℤ ℤ (disk p) n) from DFunLike.congr_fun H v
  apply Finsupp.lhom_ext
  intro sig m
  have hs (j : ℕ) (t : Simplex (disk p) j) : diskChains.{u} p j (Finsupp.single t m) =
      Finsupp.single (upSimplex p j t) m := Finsupp.mapDomain_single
  change boundary ℤ ℤ (bigDisk.{u} p) n (diskChains p (n+1) (Finsupp.single sig m)) =
    diskChains p n (boundary ℤ ℤ (disk p) n (Finsupp.single sig m))
  simp only [hs, P202.SingularChains.boundary_single,
    map_sum, map_zsmul, h]

abbrev raisedPair (p : ℕ) : Pair.{u} := ⟨bigDisk p, outsideSphere p⟩

theorem diskChains_range (p n : ℕ) (v : Chains ℤ (disk p) n) :
    diskChains.{u} p n v ∈ ((inclusion NZ (raisedPair p)).f n).hom.range ↔
      v ∈ ((inclusion NZ (diskPair p)).f n).hom.range := by
  rw [show (inclusion NZ (raisedPair.{u} p)) = chainMap ℤ ℤ (raisedPair p).inclusion from rfl,
    show (inclusion NZ (diskPair p)) = chainMap ℤ ℤ (diskPair p).inclusion from rfl,
    ← P202.RelativeSingularChains.outsideProjection_ker,
    ← P202.RelativeSingularChains.outsideProjection_ker, LinearMap.mem_ker, LinearMap.mem_ker]
  have he (sig : Simplex (disk p) n) :
      InSubspace (raisedPair.{u} p) n (upSimplex p n sig) ↔ InSubspace (diskPair p) n sig := by
    unfold InSubspace
    simp only [upSimplex, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  have hval (sig : Simplex (disk p) n) :
      diskChains.{u} p n v (upSimplex p n sig) = v sig :=
    Finsupp.mapDomain_apply_of_injective (upSimplex p n).injective _ _
  constructor
  · intro h
    ext sig
    exact (hval sig.val).symm.trans (DFunLike.congr_fun h
      ⟨_, (he sig.val).not.mpr sig.property⟩)
  · intro h
    ext sig
    obtain ⟨τ,hτ⟩ := (upSimplex.{u} p n).surjective sig.val
    have hx := sig.property
    rw [← hτ] at hx
    change diskChains p n v sig.val = 0
    rw [← hτ,hval]
    exact DFunLike.congr_fun h ⟨τ,(he τ).not.mp hx⟩

end Lowering

def toDisk (p n : ℕ) : Chains ℤ (bigDisk.{u} p) n →ₗ[ℤ] (relC (diskPair p)).X n :=
  ((ordinaryDegreeIso ℤ ℤ (diskPair p) n).inv.hom.comp
    ((projection NZ (diskPair p)).f n).hom).comp (diskChains p n).symm.toLinearMap

theorem toDisk_apply (p n : ℕ) (v : Chains ℤ (disk p) n) :
    toDisk.{u} p n (diskChains p n v) = (ordinaryDegreeIso ℤ ℤ (diskPair p) n).inv
      ((projection NZ (diskPair p)).f n v) := by
  change (ordinaryDegreeIso ℤ ℤ (diskPair p) n).inv ((projection NZ (diskPair p)).f n
    ((diskChains.{u} p n).symm (diskChains p n v))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem toDisk_surj (p n : ℕ) : Function.Surjective (toDisk.{u} p n) :=
  (ModuleCat.epi_iff_surjective (ordinaryDegreeIso ℤ ℤ (diskPair p) n).inv |>.mp
    inferInstance).comp (((ModuleCat.epi_iff_surjective ((projection NZ (diskPair p)).f n)).mp
      inferInstance).comp (diskChains p n).symm.surjective)

theorem toDisk_ker (p n : ℕ) : (toDisk.{u} p n).ker =
    ((inclusion NZ (raisedPair p)).f n).hom.range := by
  have hk : ((inclusion NZ (diskPair p)).f n).hom.range =
      ((projection NZ (diskPair p)).f n).hom.ker :=
    ((ShortComplex.cokernelSequence_exact (inclusion NZ (diskPair p))).map
      (HomologicalComplex.eval (ModuleCat ℤ) _ n)).moduleCat_range_eq_ker
  ext v
  obtain ⟨w,rfl⟩ := (diskChains p n).surjective v
  rw [diskChains_range, hk, LinearMap.mem_ker, LinearMap.mem_ker]
  simp only [toDisk_apply]
  exact map_eq_zero_iff _ ((ModuleCat.mono_iff_injective (ordinaryDegreeIso ℤ ℤ (diskPair p) n).inv).mp inferInstance)

theorem toDisk_top (p : ℕ) (η : Chains ℤ (disk p) p) :
    toDisk.{u} p p (raiseChain p η) = projectChain (diskPair p) η := by
  rw [← diskChains_top]
  simp only [toDisk_apply]
  let P := diskPair p
  have hd := P202.RelativeSingularChains.ordinary_degree ℤ ℤ P p
  have hp : (projection NZ P).f p ≫ (ordinaryDegreeIso ℤ ℤ P p).inv =
      (ordinaryNonnegativeIso ℤ ℤ P.space p).inv ≫ (projection KZ P).f p := by
    apply (cancel_mono (ordinaryDegreeIso ℤ ℤ P p).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hd,
      Iso.inv_hom_id_assoc]
  exact congrArg (fun f => ModuleCat.Hom.hom f η) hp

theorem toDisk_boundary (p n : ℕ) (v : Chains ℤ (bigDisk.{u} p) (n+1)) :
    (relC (diskPair p)).d ((n+1 : ℕ) : ℤ) (n : ℤ) (toDisk p (n+1) v) =
      toDisk p n (boundary ℤ ℤ (bigDisk p) n v) := by
  obtain ⟨w,rfl⟩ := (diskChains p (n+1)).surjective v
  rw [diskChains_boundary]
  simp only [toDisk_apply]
  let P := diskPair p
  have he : (projection NZ P).f (n+1) ≫ (ordinaryDegreeIso ℤ ℤ P (n+1)).inv ≫
      (relC P).d ((n+1 : ℕ) : ℤ) (n : ℤ) =
      (complex ℤ ℤ P.space).d (n+1) n ≫ (projection NZ P).f n ≫
        (ordinaryDegreeIso ℤ ℤ P n).inv := by
    apply (cancel_mono (ordinaryDegreeIso ℤ ℤ P n).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    erw [P202.RelativeSingularChains.ordinary_boundary]
    exact (projection NZ P).comm _ _
  exact congrArg (fun f => ModuleCat.Hom.hom f w) he

theorem comparison_of_tensor (h : TensorStep.{u}) : Spec.comparison.{u} :=
  comparison_of_quasi (diskQuasi_of_tensor h) geometric

theorem products_of_tensor (h : TensorStep.{u}) : Spec.products.{u} :=
  products_of_quasi (diskQuasi_of_tensor h)

end JointTopology.Homotopy.HLayer

/-! The relative tensor comparison. The first factor is a small complex over ℤ.
The right factor and the total complex can be in a larger universe. -/

namespace JointTopology.Homotopy.HLayer
open P202Specs.EilenbergZilber
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def parity (i : ℤ) := (-1 : ℤ)^i.natAbs

lemma parity_succ (i : ℤ) : parity (i+1) = -parity i := by
  unfold parity
  rcases (show (i+1).natAbs = i.natAbs + 1 ∨ i.natAbs = (i+1).natAbs + 1 by omega) with h|h
  · rw [h,pow_succ]; simp
  · rw [h,pow_succ]; simp

/-- Universal property in each degree and the differential on pure tensors. -/
structure GradedTensor (A : Cplx.{0}) (B T : Cplx.{u}) where
  mul : ∀ i j n : ℤ, i+j=n → A.X i →ₗ[ℤ] B.X j →ₗ[ℤ] T.X n
  unique : ∀ n (M : ModuleCat.{u} ℤ) (f g : T.X n ⟶ M),
    (∀ i j h x y, f (mul i j n h x y) = g (mul i j n h x y)) → f = g
  lift : ∀ n (M : ModuleCat.{u} ℤ)
      (l : ∀ i j : ℤ, i+j=n → A.X i →ₗ[ℤ] B.X j →ₗ[ℤ] M),
    ∃ f : T.X n ⟶ M, ∀ i j h x y, f (mul i j n h x y) = l i j h x y
  diff : ∀ (i j n k l m : ℤ) (h : i+j=n) (hi : k+1=i) (hj : l+1=j) (hn : m+1=n)
      (x : A.X i) (y : B.X j),
    T.d n m (mul i j n h x y) =
      mul k j m (by omega) (A.d i k x) y + parity i • mul i l m (by omega) x (B.d j l y)

namespace GradedTensor
variable {A A' : Cplx.{0}} {B T T' : Cplx.{u}} (P : GradedTensor A B T)
  (Q : GradedTensor A' B T')

def act (i : ℤ) (f : ∀ a b : ℤ, a+i=b → (A.X a ⟶ A'.X b))
    (n m : ℤ) (h : n+i=m) : T.X n ⟶ T'.X m :=
  (P.lift n (T'.X m) (fun a b hab =>
    (Q.mul (a+i) b m (by omega)).comp (f a (a+i) rfl).hom)).choose

lemma act_mul (i : ℤ) (f : ∀ a b : ℤ, a+i=b → (A.X a ⟶ A'.X b))
    {n m : ℤ} (h : n+i=m) {a b : ℤ} (hab : a+b=n) (x : A.X a) (y : B.X b)
    (c : ℤ) (hc : a+i=c) :
    P.act Q i f n m h (P.mul a b n hab x y) = Q.mul c b m (by omega) (f a c hc x) y := by
  subst c
  exact (P.lift n (T'.X m) (fun a b hab =>
    (Q.mul (a+i) b m (by omega)).comp (f a (a+i) rfl).hom)).choose_spec a b hab x y

def map (f : A ⟶ A') : T ⟶ T' where
  f n := P.act Q 0 (fun a c h => f.f a ≫ (A'.XIsoOfEq (by omega)).hom) n n (by omega)
  comm' n m h := by
    change m+1=n at h
    apply P.unique
    intro a b hab x y
    simp only [ModuleCat.comp_apply]
    rw [act_mul _ _ _ _ _ _ _ _ a (by omega), Q.diff _ _ _ (a-1) (b-1) _ _ (by omega)
      (by omega) h, P.diff _ _ _ (a-1) (b-1) _ _ (by omega) (by omega) h, map_add, map_zsmul,
      act_mul _ _ _ _ _ _ _ _ (a-1) (by omega), act_mul _ _ _ _ _ _ _ _ a (by omega)]
    simp only [XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id, ← ModuleCat.comp_apply, f.comm]

lemma map_mul (f : A ⟶ A') (a b n : ℤ) (hab : a+b=n) (x : A.X a) (y : B.X b) :
    (P.map Q f).f n (P.mul a b n hab x y) = Q.mul a b n hab (f.f a x) y := by
  unfold map
  dsimp only
  rw [act_mul _ _ _ _ _ _ _ _ a (by omega)]
  simp


theorem retract (f : A ⟶ A') (g : A' ⟶ A) (H : Homotopy (f ≫ g) (𝟙 A)) :
    Nonempty (Homotopy (P.map Q f ≫ Q.map P g) (𝟙 T)) := by
  let k (n m : ℤ) : T.X n ⟶ T.X m :=
    if h : n+1=m then P.act P 1 (fun a b _ => H.hom a b) n m h else 0
  have hk (n m : ℤ) (h : n+1=m) (a b : ℤ) (hab : a+b=n) (x : A.X a) (y : B.X b)
      (c : ℤ) (hc : a+1=c) :
      k n m (P.mul a b n hab x y) = P.mul c b m (by omega) (H.hom a c x) y := by
    rw [show k n m = _ from dite_eq_left h]
    exact P.act_mul P 1 (fun a b _ => H.hom a b) h hab x y c hc
  refine ⟨⟨k, ?_, ?_⟩⟩
  · intro i j h
    exact dite_eq_right h
  intro n
  apply P.unique
  intro a b hab x y
  have ha := H.comm a
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel a (a-1) by simp),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel (a+1) a by simp)] at ha
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel n (n-1) by simp),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel (n+1) n by simp)]
  have hadd {M N : ModuleCat.{u} ℤ} (v w : M ⟶ N) (z : M) : (v+w) z = v z + w z := rfl
  simp only [comp_f, ModuleCat.comp_apply, map_mul, hadd, id_f, ModuleCat.id_apply]
  rw [hk n (n+1) rfl _ _ _ _ _ (a+1) rfl,
    P.diff a b n (a-1) (b-1) (n-1) _ (by omega) (by omega) (by omega),
    P.diff (a+1) b (n+1) a (b-1) n _ rfl (by omega) rfl,
    map_add, map_zsmul, hk _ _ (by omega) _ _ _ _ _ a (by omega),
    hk _ _ (by omega) _ _ _ _ _ (a+1) rfl, parity_succ]
  rw [neg_zsmul]
  have hx := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ha) x
  change g.f a (f.f a x) = H.hom (a-1) a (A.d a (a-1) x) +
    A.d (a+1) a (H.hom a (a+1) x) + x at hx
  rw [hx, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
  abel

def equiv (e : HomotopyEquiv A A') : HomotopyEquiv T T' :=
  ⟨P.map Q e.hom, Q.map P e.inv, (P.retract Q _ _ e.homotopyHomInvId).some,
    (Q.retract P _ _ e.homotopyInvHomId).some⟩

end GradedTensor

section Concentrated
variable (p : ℕ) (X : TopCat.{u})
abbrev unitIso := singleObjXSelf (.down ℤ) (p : ℤ) integers
abbrev unitGen := (unitIso p).inv 1

def unitMul (i j n : ℤ) (h : i+j=n) :
    (concentration p).X i →ₗ[ℤ] (absC X).X j →ₗ[ℤ] (shifted p X).X n :=
  if hi : i = p then
    (LinearMap.toSpanSingleton ℤ _ ((absC X).XIsoOfEq
      (show j=n-p by omega)).hom.hom).comp
        (singleObjXIsoOfEq (.down ℤ) (p : ℤ) integers i hi).hom.hom
  else 0

theorem unitMul_top (j n : ℤ) (h : (p : ℤ)+j=n)
    (x : (concentration p).X p) (y : (absC X).X j) :
    unitMul p X p j n h x y = ((unitIso p).hom x : ℤ) •
      ((absC X).XIsoOfEq (show j=n-p by omega)).hom y := by
  unfold unitMul
  rw [dite_eq_left rfl]
  rfl

theorem unitMul_gen (j n : ℤ) (h : (p : ℤ)+j=n) (y : (absC X).X j) :
    unitMul p X p j n h (unitGen p) y =
      ((absC X).XIsoOfEq (show j=n-p by omega)).hom y := by
  rw [unitMul_top, unitGen, ← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  exact one_zsmul _

def unitTensor : GradedTensor (concentration p) (absC X) (shifted p X) where
  mul := unitMul p X
  unique := by
    intro n M f g h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    have he := h p (n-p) (by omega) (unitGen p) y
    rw [unitMul_gen, XIsoOfEq_rfl, Iso.refl_hom, ModuleCat.id_apply] at he
    exact he
  lift := by
    intro n M l
    refine ⟨ModuleCat.ofHom (l p (n-p) (by omega) (unitGen p)), ?_⟩
    intro i j h x y
    by_cases hi : i = p
    · subst hi
      obtain rfl := (show j=n-p by omega)
      rw [unitMul_top, XIsoOfEq_rfl, Iso.refl_hom, ModuleCat.id_apply]
      have hx : ((unitIso p).hom x : ℤ) • unitGen p = x := by
        apply (ModuleCat.mono_iff_injective (unitIso p).hom).mp inferInstance
        rw [map_zsmul, unitGen, ← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
        exact mul_one _
      change l p (n-p) _ (unitGen p) (_ • y) = _
      rw [map_zsmul]
      have hxx := congrArg (l p (n-p) (by omega)) hx
      rw [map_zsmul] at hxx
      exact DFunLike.congr_fun hxx y
    · have : Subsingleton ((concentration p).X i) :=
        ModuleCat.subsingleton_of_isZero (isZero_single_obj_X _ _ _ _ hi)
      rw [Subsingleton.elim x 0]; simp
  diff := by
    intro i j n k l m h hi hj hn x y
    by_cases e : i = p
    · subst e
      obtain rfl := (show j=n-p by omega)
      obtain rfl := (show l=m-p by omega)
      rw [unitMul_top, unitMul_top, show (concentration p).d p k x = 0 from rfl, map_zero,
        LinearMap.zero_apply, zero_add, XIsoOfEq_rfl, XIsoOfEq_rfl]
      change (-1 : ℤ)^p • (absC X).d (n-p) (m-p) (((unitIso p).hom x : ℤ) • y) =
        (-1 : ℤ)^p • (((unitIso p).hom x : ℤ) • (absC X).d (n-p) (m-p) y)
      rw [map_zsmul]
    · have : Subsingleton ((concentration p).X i) :=
        ModuleCat.subsingleton_of_isZero (isZero_single_obj_X _ _ _ _ e)
      rw [Subsingleton.elim x 0]; simp; rw [zsmul_zero]

end Concentrated

section Presentation
open P202.EZTensorHomotopy

lemma total_ext {Y X : TopCat.{u}} {n : ℕ} {M : ModuleCat.{u} ℤ}
    (f g : Total ℤ Y X n →ₗ[ℤ] M)
    (h : ∀ (d : Diagonal n) (x : Chains ℤ Y d.val.1) (y : Chains ℤ X d.val.2),
      f (Pi.single d (x ⊗ₜ[ℤ] y)) = g (Pi.single d (x ⊗ₜ[ℤ] y))) : f = g := by
  apply LinearMap.pi_ext
  intro d z
  let l := LinearMap.single ℤ (fun i : Diagonal n => Summand ℤ Y X i.val.1 i.val.2) d
  exact DFunLike.congr_fun (show f.comp l = g.comp l from TensorProduct.ext' (h d)) z

variable {p : ℕ} {X : TopCat.{u}} {D : NC.{u}}

structure DiskQuotient (p : ℕ) (X : TopCat.{u}) (D : NC.{u}) where
  b : tensorComplex ℤ (bigDisk p) X ⟶ D
  epi : Epi b
  ker : ∀ n, (b.f n).hom.ker = tensorPair ℤ (bigDisk p) X (outsideSphere p) ∅ n

namespace DiskQuotient
variable (W : DiskQuotient p X D)

def out (n : ℕ) : Total ℤ (bigDisk p) X n →ₗ[ℤ] (extendZ D).X n :=
  ((W.b.f n) ≫ (incZ D n).inv).hom

lemma out_surj (n : ℕ) : Function.Surjective (W.out n) := by
  have := W.epi
  exact (ModuleCat.epi_iff_surjective (W.b.f n ≫ (incZ D n).inv)).mp inferInstance

lemma out_ker (n : ℕ) : (W.out n).ker =
    tensorPair ℤ (bigDisk p) X (outsideSphere p) ∅ n := by
  rw [← W.ker]
  ext z
  change (incZ D n).inv (W.b.f n z) = 0 ↔ W.b.f n z = 0
  exact map_eq_zero_iff _ ((ModuleCat.mono_iff_injective (incZ D n).inv).mp inferInstance)

def curryRight {R : Type} [CommRing R] {M N L U : Type u} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup L] [AddCommGroup U] [Module R M] [Module R N] [Module R L] [Module R U]
    (r : M ⊗[R] N →ₗ[R] L) (g : U →ₗ[R] N) : M →ₗ[R] U →ₗ[R] L :=
  (TensorProduct.curry r).compl₂ g

def raw (n : ℕ) (d : Diagonal n) : Chains ℤ (bigDisk p) d.val.1 →ₗ[ℤ]
    (absC X).X d.val.2 →ₗ[ℤ] (extendZ D).X n :=
  let l := LinearMap.single ℤ (fun i : Diagonal n =>
    Summand ℤ (bigDisk p) X i.val.1 i.val.2) d
  curryRight ((W.out n).comp l) (ordinaryNonnegativeIso ℤ ℤ X d.val.2).hom.hom
lemma raw_ker (n : ℕ) (d : Diagonal n) :
    (toDisk.{u} p d.val.1).ker ≤ (W.raw n d).ker := by
  rw [toDisk_ker]
  rintro _ ⟨v,rfl⟩
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro y
  let z := (ordinaryNonnegativeIso ℤ ℤ X d.val.2).hom y
  let j := subspaceInclusion (bigDisk.{u} p) (outsideSphere p)
  suffices he : Pi.single d (push ℤ j d.val.1 v ⊗ₜ[ℤ] z) ∈ (W.out n).ker from he
  rw [W.out_ker]
  apply le_sup_left (a := (totalMap ℤ j (𝟙 X) n).range)
  refine ⟨Pi.single d (v ⊗ₜ[ℤ] z), ?_⟩
  rw [totalMap_single, TensorProduct.map_tmul]
  have hid : push ℤ (𝟙 X) d.val.2 z = z := by
    unfold push
    rw [P202.SingularChains.chainMap_id]; rfl
  rw [hid]

def pairN (n : ℕ) (d : Diagonal n) : (relC (diskPair p)).X d.val.1 →ₗ[ℤ]
    (absC X).X d.val.2 →ₗ[ℤ] (extendZ D).X n :=
  LinearMap.liftOfSurjective (toDisk_surj p d.val.1) ⟨_, W.raw_ker n d⟩

lemma pairN_apply (n : ℕ) (d : Diagonal n) (v : Chains ℤ (bigDisk.{u} p) d.val.1)
    (z : Chains ℤ X d.val.2) :
    W.pairN n d (toDisk p _ v) (insertChain z) = W.out n (Pi.single d (v ⊗ₜ[ℤ] z)) := by
  unfold pairN
  rw [LinearMap.equivOfSurjective_apply]
  change W.out n (Pi.single d (v ⊗ₜ[ℤ] (ordinaryNonnegativeIso ℤ ℤ X d.val.2).hom
    ((ordinaryNonnegativeIso ℤ ℤ X d.val.2).inv z))) = _
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id]; rfl


abbrev diskC (p : ℕ) := relC (diskPair p)

def pair (i j n : ℤ) (h : i+j=n) :
    (diskC p).X i →ₗ[ℤ] (absC X).X j →ₗ[ℤ] (extendZ D).X n :=
  match i,j,n with
  | .ofNat a, .ofNat b, .ofNat m => W.pairN m ⟨(a,b),by change (a : ℤ) + b = m at h; omega⟩
  | _,_,_ => 0

lemma pair_apply (a b n : ℕ) (h : a+b=n) (v : Chains ℤ (bigDisk.{u} p) a)
    (z : Chains ℤ X b) :
    W.pair a b n (by omega) (toDisk p a v) (insertChain z) =
    W.out n (Pi.single (⟨(a,b),h⟩ : Diagonal n) (v ⊗ₜ[ℤ] z)) :=
  W.pairN_apply n ⟨(a,b),h⟩ v z

lemma uniq (n : ℤ) (M : ModuleCat.{u} ℤ) (f g : (extendZ D).X n ⟶ M)
    (h : ∀ i j h x y, f (W.pair i j n h x y) = g (W.pair i j n h x y)) : f = g := by
  cases n with
  | negSucc n =>
    exact (isZero_extend_X D (degreeEmbedding 0) _ (fun i => by rw [deg]; omega)).eq_of_src _ _
  | ofNat n =>
    have he : f.hom.comp (W.out n) = g.hom.comp (W.out n) := by
      apply total_ext
      rintro ⟨⟨a,b⟩,hab⟩ v z
      change a+b=n at hab
      have hh := h a b (by change (a : ℤ)+b = (n : ℤ); omega) (toDisk.{u} p a v) (insertChain z)
      erw [pair_apply _ _ _ _ hab] at hh
      exact hh
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := W.out_surj n x
    exact DFunLike.congr_fun he v

def bilinearPre {A : Type} {C L U V : Type u}
    [AddCommGroup A] [AddCommGroup C] [AddCommGroup L] [AddCommGroup U] [AddCommGroup V]
    [Module ℤ A] [Module ℤ C] [Module ℤ L] [Module ℤ U] [Module ℤ V]
    (f : A →+ C →ₗ[ℤ] L) (g : U →ₗ[ℤ] A) (k : V →ₗ[ℤ] C) :
    U ⊗[ℤ] V →ₗ[ℤ] L := by
  let l : U →+ V →+ L :=
    { toFun := fun u => ((f (g u)).comp k).toAddMonoidHom
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  let t := TensorProduct.liftAddHom (R := ℤ) l (by
    intro r x y
    exact (congrArg (fun u => l u y) (int_smul_eq_zsmul (inferInstance : Module ℤ U) r x)).trans
      ((DFunLike.congr_fun (map_zsmul l r x) y).trans
        ((map_zsmul (l x) r y).symm.trans (congrArg (l x)
          (int_smul_eq_zsmul (inferInstance : Module ℤ V) r y).symm))))
  refine { t with map_smul' := ?_ }
  intro c z
  exact (congrArg t (int_smul_eq_zsmul inferInstance c z)).trans
    ((map_zsmul t c z).trans (int_smul_eq_zsmul inferInstance c (t z)).symm)

variable {M : ModuleCat.{u} ℤ} {n : ℕ}
abbrev Family (p : ℕ) (X : TopCat.{u}) (n : ℤ) (M : ModuleCat.{u} ℤ) :=
  ∀ i j : ℤ, i+j=n → (diskC p).X i →ₗ[ℤ] (absC X).X j →ₗ[ℤ] M

def component (L : Family p X n M) (d : Diagonal n) :
    Summand ℤ (bigDisk p) X d.val.1 d.val.2 →ₗ[ℤ] M :=
  bilinearPre (L d.val.1 d.val.2 (by have := d.property; omega)).toAddMonoidHom
    (toDisk p d.val.1) (ordinaryNonnegativeIso ℤ ℤ X d.val.2).inv.hom

def assemble (L : Family p X n M) : Total ℤ (bigDisk p) X n →ₗ[ℤ] M :=
  ∑ d : Diagonal n, (component L d).comp (LinearMap.proj d)

lemma assemble_single (L : Family p X n M) (d : Diagonal n)
    (v : Chains ℤ (bigDisk.{u} p) d.val.1) (z : Chains ℤ X d.val.2) :
    assemble L (Pi.single d (v ⊗ₜ[ℤ] z)) =
      L d.val.1 d.val.2 (by have := d.property; omega) (toDisk p _ v) (insertChain z) := by
  unfold assemble
  rw [LinearMap.sum_apply, Finset.sum_eq_single d]
  · rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same]
    rfl
  · intro i _ hi
    rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hi, map_zero]
  · simp

lemma assemble_ker (L : Family p X n M) :
    (W.out n).ker ≤ (assemble L).ker := by
  rw [W.out_ker]
  apply sup_le
  · let j := subspaceInclusion (bigDisk.{u} p) (outsideSphere p)
    have h : (assemble L).comp (totalMap ℤ j (𝟙 X) n) = 0 := by
      apply total_ext
      intro d v z
      rw [LinearMap.comp_apply, totalMap_single, TensorProduct.map_tmul, assemble_single]
      have hz : toDisk p d.val.1 (push ℤ j d.val.1 v) = 0 := by
        rw [← LinearMap.mem_ker, toDisk_ker]
        exact ⟨v,rfl⟩
      rw [hz,map_zero]; rfl
    rintro _ ⟨v,rfl⟩
    exact DFunLike.congr_fun h v
  · let j := subspaceInclusion X (∅ : Set X)
    have h : (assemble L).comp (totalMap ℤ (𝟙 (bigDisk p)) j n) = 0 := by
      apply total_ext
      intro d v z
      have hz : z = 0 := by
        ext t
        exact False.elim ((simplexEquiv (TopCat.of (∅ : Set X)) d.val.2 t
          (Convexity.StdSimplex.single 0)).property)
      rw [hz]; simp
    rintro _ ⟨v,rfl⟩
    exact DFunLike.congr_fun h v


lemma disk_zero {i : ℤ} (hi : i < 0) (x : (diskC p).X i) : x = 0 :=
  (ModuleCat.subsingleton_of_isZero
    (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (diskPair p) i hi).1).elim _ _

lemma abs_zero {j : ℤ} (hj : j < 0) (y : (absC X).X j) : y = 0 :=
  (ModuleCat.subsingleton_of_isZero
    (P202.SingularChains.ordinary_negative_chains ℤ ℤ X j hj)).elim _ _

lemma insert_surj (X : TopCat.{u}) (j : ℕ) :
    Function.Surjective (insertChain (X := X) (q := j)) :=
  (ModuleCat.epi_iff_surjective (ordinaryNonnegativeIso ℤ ℤ X j).inv).mp inferInstance

lemma lift (n : ℤ) (M : ModuleCat.{u} ℤ) (L : Family p X n M) :
    ∃ f : (extendZ D).X n ⟶ M, ∀ i j h x y, f (W.pair i j n h x y) = L i j h x y := by
  by_cases hn : n < 0
  · refine ⟨0, ?_⟩
    intro i j h x y
    rcases (show i < 0 ∨ j < 0 by omega) with hi|hj
    · rw [disk_zero hi x]; simp
    · rw [abs_zero hj y]; simp
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
  let t := LinearMap.liftOfSurjective (W.out_surj n) ⟨assemble L, W.assemble_ker L⟩
  refine ⟨ModuleCat.ofHom t, ?_⟩
  intro i j h x y
  by_cases hi : i < 0
  · rw [disk_zero hi x]; simp
  by_cases hj : j < 0
  · rw [abs_zero hj y]; simp
  obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
  obtain ⟨v,rfl⟩ := toDisk_surj.{u} p i x
  obtain ⟨z,rfl⟩ := insert_surj X j y
  have e : i+j=n := by omega
  rw [W.pair_apply i j n e]
  exact (LinearMap.equivOfSurjective_apply (W.out_surj n) (W.assemble_ker L)).trans
    (assemble_single L ⟨(i,j),e⟩ v z)

lemma out_d (n : ℕ) (v : Total ℤ (bigDisk p) X (n+1)) :
    (extendZ D).d ((n+1 : ℕ) : ℤ) n (W.out (n+1) v) =
      W.out n (totalBoundary ℤ (bigDisk p) X n v) := by
  have h : (W.b.f (n+1) ≫ (incZ D (n+1)).inv) ≫
      (extendZ D).d ((n+1 : ℕ) : ℤ) n =
      (tensorComplex ℤ (bigDisk p) X).d (n+1) n ≫ W.b.f n ≫ (incZ D n).inv := by
    unfold extendZ incZ
    rw [extend_d_eq _ _ (deg (n+1)) (deg n), Category.assoc,
      Iso.inv_hom_id_assoc, ← Category.assoc, W.b.comm, Category.assoc]
  simp only [tensorComplex, ChainComplex.of_d] at h
  exact congrArg (fun f => f.hom v) h

lemma insert_d (X : TopCat.{u}) (n : ℕ) (v : Chains ℤ X (n+1)) :
    (absC X).d ((n+1 : ℕ) : ℤ) n (insertChain v) =
      insertChain (boundary ℤ ℤ X n v) := by
  have h : (ordinaryNonnegativeIso ℤ ℤ X (n+1)).inv ≫
      (absC X).d ((n+1 : ℕ) : ℤ) n =
      (complex ℤ ℤ X).d (n+1) n ≫ (ordinaryNonnegativeIso ℤ ℤ X n).inv := by
    apply (cancel_mono (ordinaryNonnegativeIso ℤ ℤ X n).hom).mp
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact P202.SingularChains.ordinary_boundary ℤ ℤ X n
  exact congrArg (fun f => f.hom v) h

end DiskQuotient
end Presentation

namespace DiskQuotient
open P202.ShuffleBoundary (totalBoundary_single_positive totalBoundary_single_zero_left
  totalBoundary_single_zero_right)
variable {p : ℕ} {X : TopCat.{u}} {D : NC.{u}} (W : DiskQuotient p X D)

lemma pair_diff (i j n k l m : ℤ) (h : i+j=n) (hi : k+1=i) (hj : l+1=j) (hn : m+1=n)
    (x : (diskC p).X i) (y : (absC X).X j) :
    (extendZ D).d n m (W.pair i j n h x y) =
      W.pair k j m (by omega) ((diskC p).d i k x) y +
      parity i • W.pair i l m (by omega) x ((absC X).d j l y) := by
  by_cases ha : i < 0
  · rw [disk_zero ha x]; simp only [map_zero, LinearMap.zero_apply, zsmul_zero, add_zero]
  by_cases hb : j < 0
  · rw [abs_zero hb y]; simp only [map_zero, zsmul_zero, add_zero]
  obtain ⟨a,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
  obtain ⟨b,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
  obtain ⟨v,rfl⟩ := toDisk_surj.{u} p a x
  obtain ⟨z,rfl⟩ := insert_surj X b y
  rcases a with _|a <;> rcases b with _|b
  · have he := isZero_extend_X D (degreeEmbedding 0) m (fun i => by rw [deg]; omega)
    exact (ModuleCat.subsingleton_of_isZero he).elim _ _
  · obtain rfl := (show n = ((b+1 : ℕ) : ℤ) by omega)
    obtain rfl := (show m = (b : ℤ) by omega)
    obtain rfl := (show l = (b : ℤ) by omega)
    rw [disk_zero (show k < 0 by omega) ((diskC p).d (0 : ℕ) k (toDisk.{u} p 0 v)), map_zero, LinearMap.zero_apply, zero_add,
      W.pair_apply 0 (b+1) (b+1) (by omega), W.out_d, totalBoundary_single_zero_left,
      insert_d, W.pair_apply 0 b b (by omega), show parity (0 : ℕ) = 1 by rfl, one_zsmul]
    rfl
  · obtain rfl := (show n = ((a+1 : ℕ) : ℤ) by omega)
    obtain rfl := (show m = (a : ℤ) by omega)
    obtain rfl := (show k = (a : ℤ) by omega)
    rw [abs_zero (show l < 0 by omega) ((absC X).d (0 : ℕ) l (insertChain z)), map_zero, zsmul_zero, add_zero,
      W.pair_apply (a+1) 0 (a+1) rfl, W.out_d, totalBoundary_single_zero_right,
      toDisk_boundary, W.pair_apply a 0 a rfl]
    rfl
  · obtain rfl := (show n = ((a+b+1+1 : ℕ) : ℤ) by omega)
    obtain rfl := (show m = ((a+b+1 : ℕ) : ℤ) by omega)
    obtain rfl := (show k = (a : ℤ) by omega)
    obtain rfl := (show l = (b : ℤ) by omega)
    rw [W.pair_apply (a+1) (b+1) (a+b+1+1) (by omega), W.out_d,
      totalBoundary_single_positive, map_add, map_zsmul,
      toDisk_boundary, insert_d, W.pair_apply a (b+1) (a+b+1) (by omega),
      W.pair_apply (a+1) b (a+b+1) (by omega)]
    rfl

def presentation : GradedTensor (diskC p) (absC X) (extendZ D) :=
  ⟨W.pair, W.uniq, W.lift, W.pair_diff⟩

end DiskQuotient

theorem tensorStep : TensorStep.{u} := by
  intro p X η hη D b hb hk
  obtain ⟨e,he⟩ := disk_equivalence p η hη
  let W : DiskQuotient p X D := ⟨b,hb,hk⟩
  let w := (unitTensor p X).equiv W.presentation e
  refine ⟨w.hom, w.quasiIso_hom, ?_⟩
  intro q z
  have h : (p : ℤ) + q = ((p+q : ℕ) : ℤ) := by omega
  have hx := (unitTensor p X).map_mul W.presentation e.hom p q _ h (unitGen p) (insertChain z)
  change w.hom.f _ (unitMul p X _ _ _ h (unitGen p) (insertChain z)) =
    W.pair _ _ _ h (e.hom.f p (unitGen p)) (insertChain z) at hx
  rw [unitMul_gen, show e.hom.f p (unitGen p) = _ from he, ← toDisk_top.{u},
    W.pair_apply p q (p+q) rfl] at hx
  exact hx

theorem products : Spec.products.{u} := products_of_tensor tensorStep
theorem comparison : Spec.comparison.{u} := comparison_of_tensor tensorStep

end JointTopology.Homotopy.HLayer
