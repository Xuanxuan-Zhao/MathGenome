import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HEMMap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPadic
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_2
import Mathlib.RingTheory.Localization.BaseChange

noncomputable section
universe u
open CategoryTheory HomologicalComplex P202.Cellular P202Specs.Topology
namespace JointTopology.Homotopy.C5_4
open HUniversal.Spec HLocalData.Spec HEMMap.Spec
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open P202Specs.UniversalCoefficientsCohomology

/-- Evaluation detects the pullback of the universal class, since the source
has zero preceding reduced homology and its first Hurewicz map is onto. -/
lemma sameLabel {A D X Y : Type u} [AddCommGroup A] [AddCommGroup D]
    [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
    {s : ℕ} (l : A →ₗ[ℤ] D) (M : Model A s X) (N : Model D s Y)
    (f g : PointedMap X Y M.point N.point) (hf : Label l M N f) (hg : Label l M N g) :
    f.map.HomotopicRel g.map {M.point} := by
  obtain ⟨h,hn,rep⟩ := C3_6.representability.{u}
  obtain ⟨hy,⟨d,hd,_,rd⟩,_⟩ := rep D s Y N
  have hx := HUniversal.paths M
  obtain ⟨k,hk,first⟩ := HUniversal.comparison.{u,u}
  obtain ⟨hv,bij,_⟩ := first A s X M
  apply ((rd.1 X M.point M.vertex).1.2 f g).mp
  apply (HUniversal.evalBij D s M.point).injective
  apply LinearMap.ext
  intro z
  obtain ⟨a,rfl⟩ := (C3_6.scaleBij hn hk s M.point bij).surjective z
  have ev (w : PointedMap X Y M.point N.point) (hw : Label l M N w) :
      evaluation ℤ D (red M.point) ((s+1 : ℕ) : ℤ) (C3_6.Spec.pull w d)
        (h s X M.point a) = l (M.label a).toAdd := by
    have he := P202.UniversalCoefficientsCohomology.evaluation_natural ℤ D D
      (chain w) LinearMap.id ((s+1 : ℕ) : ℤ) d (h s X M.point a)
    rw [P202.UniversalCoefficientsCohomology.dualMap_id, LinearMap.id_apply,
      ← hn.1 s X Y M.point N.point w a, hd, hw] at he
    exact he
  exact (ev f hf).trans (ev g hg).symm

lemma ofAcyclic (B : Type) [CommRing B] {A D : Type u} [AddCommGroup A] [AddCommGroup D]
    (l : A →ₗ[ℤ] D)
    (ker : ∀ (s : ℕ) (W : Type u) [TopologicalSpace W] [CWStructure W],
      Model (LinearMap.ker l) s W → Acyclic B W)
    (coker : ∀ (s : ℕ) (W : Type u) [TopologicalSpace W] [CWStructure W],
      Model (D ⧸ LinearMap.range l) s W → Acyclic B W) :
    Changes B l := by
  intro r X Y _ _ _ _ M N
  obtain ⟨Z,_,_,I,f,g,W,V,_,_,_,_,_,_,lab,⟨K,_⟩,⟨C,_⟩,cmp⟩ :=
    HEMMap.factor A D l r X Y M N
  refine ⟨⟨_,lab⟩,?_⟩
  intro w hw n
  obtain ⟨H⟩ := (sameLabel l M N w (g.comp f) hw lab).homotopic
  have eq := (P202.PrismHomotopy.homology B B (X := TopCat.of X) (Y := TopCat.of Y)
    (f := TopCat.ofHom w.map) (g := TopCat.ofHom (g.comp f).map) H n).1
  change IsIso ((P202Specs.SingularChains.homologyFunctor B B n).map (TopCat.ofHom w.map))
  rw [eq]
  exact cmp B (ker _ W K) (coker _ V C) n

theorem localization : localizationSpec.{u} := by
  intro P R _ _ A _
  let l := tensorMap R A
  have loc : IsLocalizedModule (denominators P) l := by
    have e : l = (TensorProduct.comm ℤ R A).toLinearMap.comp
        (TensorProduct.mk ℤ R A 1) := by
      ext x
      exact (TensorProduct.comm_tmul ℤ R A (1 : R) x).symm
    rw [e]
    exact IsLocalizedModule.of_linearEquiv (denominators P) (TensorProduct.mk ℤ R A 1)
      (TensorProduct.comm ℤ R A)
  have hk (x : LinearMap.ker l) : ∃ s : denominators P, s.val • x = 0 := by
    obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_zero_iff (denominators P) l).mp
      (show l x.val = 0 from x.property)
    exact ⟨s, Subtype.ext hs⟩
  have hc (x : scalarExtension R A ⧸ LinearMap.range l) :
      ∃ s : denominators P, s.val • x = 0 := by
    obtain ⟨y,rfl⟩ := (LinearMap.range l).mkQ_surjective x
    obtain ⟨⟨a,s⟩,hs⟩ := IsLocalizedModule.surj (denominators P) l y
    refine ⟨s,?_⟩
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a,hs.symm⟩
  refine ⟨hk,hc,ofAcyclic R l ?_ ?_⟩
  · intro s W _ _ K n
    exact ModuleCat.isZero_iff_subsingleton.mp (C5_2.torsion P R _ hk s W K n)
  · intro s W _ _ K n
    exact ModuleCat.isZero_iff_subsingleton.mp (C5_2.torsion P R _ hc s W K n)

/-- Bézout gives a pointwise inverse on elements killed by an integer prime to p. -/
lemma primeToP {T : Type u} [AddCommGroup T] (p : ℕ)
    (kill : ∀ x : T, ∃ m : ℕ, p.Coprime m ∧ m • x = 0) :
    Function.Bijective (fun x : T => p • x) := by
  have inv (x : T) : ∃ a : ℤ, a • (p • x) = x := by
    obtain ⟨m,hm,hx⟩ := kill x
    have cop : IsCoprime (p : ℤ) (m : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hm)
    obtain ⟨a,b,h⟩ := cop
    refine ⟨a,?_⟩
    simpa only [add_smul, mul_smul, natCast_zsmul, hx, smul_zero, add_zero, one_smul]
      using congrArg (fun k : ℤ => k • x) h
  constructor
  · intro x y e
    change p • x = p • y at e
    obtain ⟨a,ha⟩ := inv (x-y)
    rw [smul_sub, e, sub_self, smul_zero] at ha
    exact sub_eq_zero.mp ha.symm
  · intro x
    obtain ⟨a,ha⟩ := inv x
    exact ⟨a • x,(smul_comm p a x).trans ha⟩

theorem completionChange : completionSpec.{u} := by
  intro p A _ fin
  obtain ⟨_,_,kernel,coker⟩ := HPadic.completionStructure p A fin
  have hk : Function.Bijective (fun x : LinearMap.ker (completionMap p A) => p.val • x) := by
    apply primeToP
    intro x
    obtain ⟨m,hm,hx⟩ := (kernel x.val).mp x.property
    exact ⟨m,hm,Subtype.ext hx⟩
  apply ofAcyclic
  · intro s W _ _ K n
    exact ModuleCat.isZero_iff_subsingleton.mp (C5_2.divisible p _ hk s W K n)
  · intro s W _ _ K n
    exact ModuleCat.isZero_iff_subsingleton.mp (C5_2.divisible p _ coker s W K n)

end JointTopology.Homotopy.C5_4
