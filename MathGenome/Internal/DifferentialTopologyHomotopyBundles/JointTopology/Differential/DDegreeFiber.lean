import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDegreeFiber
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C2_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C2_2
import Mathlib.Topology.DiscreteSubset

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory
open P202Specs.LocalOrientation P202Specs.CompactOrientation
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open JointTopology.DiskSpec JointTopology.ChartSignSpec JointTopology.LocalDegree
namespace JointTopology.DegreeFiber
universe u
variable (R : Type u) [CommRing R] {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (f : C(X,Y)) (y : Y)

def fiberMap : supportedPair X (f ⁻¹' {y}) ⟶ localPair Y y :=
  ⟨TopCat.ofHom f, fun _ h => h⟩

lemma exists_coefficient [T1Space X] [T1Space Y] (hr : Regular n f y)
    (x : f ⁻¹' {y}) (a : LocalGroup R X x.val n) (b : LocalGroup R Y y n)
    (hb : IsGenerator R b) : ∃ c, Coefficient R f y x a b c := by
  obtain ⟨p,q,A,hA⟩ := hr x
  obtain ⟨B,h,k,hk⟩ := (localDegree R n X Y x.val y p q f x.property
    f.continuous.continuousAt A hA).1
  let F := relativeHomologyFunctor R R (n : ℤ)
  have : IsIso (F.map (p.param B h)) := paramIso R p B h
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective (F.map (p.param B h))).mp inferInstance a
  obtain ⟨c,hc⟩ := hb.2 (F.map k z)
  exact ⟨c,p,B,h,k,hk,z,hz,hc.symm⟩

private lemma isolated {x : f ⁻¹' {y}} (p : Chart n x.val) (B : Patch (E n))
    (k : B.cut.excised ⟶ localPair Y y) (hk : ∀ z, k.map z = f (p.e z.val))
    (z : B.cut.excised.space) (hz : f (p.e z.val) = y) : z.val = (0 : E n) := by
  by_contra h
  exact k.mapsTo (show z ∈ B.cut.excised.subspace from h) ((hk z).trans hz)

lemma finite [CompactSpace X] [T1Space X] [T1Space Y] (hr : Regular n f y) :
    (f ⁻¹' {y}).Finite := by
  apply (isClosed_singleton.preimage f.continuous).isCompact.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨p,q,A,hA⟩ := hr ⟨x,hx⟩
  obtain ⟨B,h,k,hk⟩ := (localDegree ℤ n X Y x y p q f hx
    f.continuous.continuousAt A hA).1
  refine ⟨p.e '' B.carrier,(p.e.isOpen_image_iff_of_subset_source h).mpr B.isOpen,?_⟩
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨⟨⟨0,B.origin,p.center⟩,hx⟩,?_⟩
  rintro _ ⟨⟨z,hz,rfl⟩,he⟩
  have e : z = 0 := isolated f y (x := ⟨x,hx⟩) p B k hk ⟨z,not_not.mpr hz⟩ he
  exact (congrArg p.e e).trans p.center

private lemma avoids (P : Pair.{0}) (x : X) (g : P ⟶ localPair X x)
    (hg : ∀ z, g.map z ≠ x) (z : (relativeHomologyFunctor R R (n : ℤ)).obj P) :
    (relativeHomologyFunctor R R (n : ℤ)).map g z = 0 := by
  let F := relativeHomologyFunctor R R (n : ℤ)
  let Q := supportedPair P.space ∅
  let i : P ⟶ Q := ⟨𝟙 _,fun _ _ h => h.elim⟩
  let j : Q ⟶ localPair X x := ⟨g.map,fun w _ => hg w⟩
  have : Subsingleton (F.obj Q) := ModuleCat.subsingleton_of_isZero
    (P202.CompactOrientation.emptySupport_isZero R (M := P.space) n)
  change F.map (i ≫ j) z = 0
  rw [Functor.map_comp,ModuleCat.comp_apply,Subsingleton.elim (F.map i z) 0,map_zero]

lemma summand (x : f ⁻¹' {y}) (a : LocalGroup R X x.val n) (b : LocalGroup R Y y n)
    {c : R} (hc : Coefficient R f y x a b c) :
    ∃ w : SupportedGroup R X (f ⁻¹' {y}) n,
      restrictPoint R x.property n w = a ∧
      (∀ t : f ⁻¹' {y}, t ≠ x → restrictPoint R t.property n w = 0) ∧
      (relativeHomologyFunctor R R (n : ℤ)).map (fiberMap f y) w = c • b := by
  obtain ⟨p,B,h,k,hk,z,hz,he⟩ := hc
  let F := relativeHomologyFunctor R R (n : ℤ)
  let i : B.cut.excised ⟶ supportedPair X (f ⁻¹' {y}) :=
    ⟨(p.param B h).map,fun w hw e => hw (isolated f y (x := x) p B k hk w e)⟩
  refine ⟨F.map i z,?_,?_,?_⟩
  · change F.map (pointMap x.property) (F.map i z) = a
    rw [← ModuleCat.comp_apply,← Functor.map_comp]
    exact hz
  · intro t ht
    change F.map (pointMap t.property) (F.map i z) = 0
    rw [← ModuleCat.comp_apply,← Functor.map_comp]
    apply avoids R _ _ _ _ z
    intro w ew
    change p.e w.val = t.val at ew
    have e := isolated f y (x := x) p B k hk w ((congrArg f ew).trans t.property)
    exact ht (Subtype.ext (ew.symm.trans ((congrArg p.e e).trans p.center)))
  · have e : i ≫ fiberMap f y = k := by
      apply PairMap.ext
      ext w
      exact (hk w).symm
    change F.map (fiberMap f y) (F.map i z) = _
    rw [← ModuleCat.comp_apply,← Functor.map_comp,e]
    exact he

lemma square (a : homology R R (TopCat.of X) n) :
    let F := relativeHomologyFunctor R R (n : ℤ)
    F.map (fiberMap f y) (F.map (supportMap (Set.subset_univ (f ⁻¹' {y})))
      (absoluteToSupported R X n a)) =
    restrictPoint R (Set.mem_univ y) n (absoluteToSupported R Y n
      ((homologyFunctor R R n).map (TopCat.ofHom f) a)) := by
  let F := relativeHomologyFunctor R R (n : ℤ)
  let g : supportedPair X Set.univ ⟶ supportedPair Y Set.univ :=
    ⟨TopCat.ofHom f,fun _ h => (h trivial).elim⟩
  let K := ordinaryFunctor R R
  have e := congrArg (fun u => HomologicalComplex.homologyMap u (n : ℤ)) (projection_map K g)
  simp only [HomologicalComplex.homologyMap_comp] at e
  have h : F.map g (absoluteToSupported R X n a) =
      absoluteToSupported R Y n ((homologyFunctor R R n).map (TopCat.ofHom f) a) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) a
  dsimp only
  rw [← h]
  change F.map _ (F.map _ _) = F.map (pointMap (Set.mem_univ y)) (F.map g _)
  rw [← ModuleCat.comp_apply,← ModuleCat.comp_apply,← Functor.map_comp,← Functor.map_comp]
  rfl

theorem formula : formulaType.{u} := by
  classical
  intro R _ n X Y _ _ A B o p _ _ _ f y hr
  let := A.hausdorff
  let := B.hausdorff
  have hp := finite f y hr
  have inj := (FiniteSupport.finite_bijective R n _ hp).1
  let F := relativeHomologyFunctor R R (n : ℤ)
  have gen := p.property.1 y
  refine ⟨hp,?_,?_⟩
  · choose c hc using fun x => exists_coefficient R f y hr x (o.val x.val) (p.val y) gen
    refine ⟨c,hc,?_⟩
    intro d hd
    funext x
    obtain ⟨v,hv,hv',ev⟩ := summand R f y x _ _ (hd x)
    obtain ⟨w,hw,hw',ew⟩ := summand R f y x _ _ (hc x)
    have he : v = w := by
      apply inj
      funext t
      by_cases ht : t = x
      · subst t
        exact hv.trans hw.symm
      exact (hv' t ht).trans (hw' t ht).symm
    apply gen.1
    rw [he] at ev
    exact ev.symm.trans ew
  intro _ c hc a b ha hb d
  choose w hw hw' ew using fun x => summand R f y x _ _ (hc x)
  have decomp : F.map (supportMap (Set.subset_univ (f ⁻¹' {y})))
      (absoluteToSupported R X n a) = ∑ x, w x := by
    apply inj
    funext t
    change restrictPoint R t.property n _ = restrictPoint R t.property n _
    rw [map_sum,Finset.sum_eq_single t]
    · exact (P202.CompactOrientation.hasLocalValues_restrict R (Set.subset_univ _) ha
        t.val t.property).trans (hw t).symm
    · exact fun x _ h => hw' x t (Ne.symm h)
    · simp
  obtain ⟨e,he⟩ := (JointTopology.Orientation.top R n Y B p b hb).2
    ((homologyFunctor R R n).map (TopCat.ofHom f) a)
  have hs := square R f y a
  dsimp only at hs
  rw [decomp,map_sum,← he,map_smul,map_smul,hb y (Set.mem_univ y)] at hs
  have eq : e = ∑ x, c x := by
    apply gen.1
    change e • p.val y = (∑ x, c x) • p.val y
    rw [← hs,Finset.sum_smul]
    exact Finset.sum_congr rfl (fun x _ => ew x)
  unfold OrientationSpec.Degree
  rw [← he,← eq]
  exact ⟨fun h => (JointTopology.Orientation.top R n Y B p b hb).1 h.symm,
    fun h => by rw [h]⟩

end JointTopology.DegreeFiber
