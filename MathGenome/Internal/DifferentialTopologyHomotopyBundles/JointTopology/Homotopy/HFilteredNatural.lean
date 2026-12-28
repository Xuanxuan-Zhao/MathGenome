import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFilteredNatural
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HLayerMap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFiberSystem
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCellApprox
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalHomology

noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular Opposite
open P202Specs.RelativeSingularChains (Pair)
open JointTopology.LocalSystems JointTopology.LocalHomology JointTopology.Compare
open JointTopology.CellChains
universe u v
namespace JointTopology.Homotopy.HFilteredNatural
open HCG HCG.Spec HReplacements.Spec C4_2.Spec HLayerMap HFiberSystem.Spec
open HCover.Spec HCellularCover C3_7
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open JointTopology.CellComparison P202Specs.Topology

/-- The pointwise maps underlying the two coefficient transformations compose
strictly, before any approximation. -/
lemma image_comp {E B T Y Z X : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace T] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace X]
    (s : C(E,B)) (t : C(T,Y)) (r : C(Z,X))
    (e : C(E,T)) (b : C(B,Y)) (w : ∀ x, t (e x) = b (s x))
    (d : C(T,Z)) (c : C(Y,X)) (h : ∀ x, r (d x) = c (t x))
    {x : B} (y : hofib s x) :
    image t r d c h (image s t e b w y) =
      image s r (d.comp e) (c.comp b) (fun z => (h _).trans (congrArg c (w z))) y := rfl

private lemma approximate {B Y : Type u} [TopologicalSpace B] [TopologicalSpace Y]
    [CWStructure B] [CWStructure Y] (b : C(B,Y)) :
    ∃ c : CellularMap B Y, b.Homotopic c.map := by
  let A : Subcomplex B := ⟨fun _ => ∅, fun _ _ h => False.elim h⟩
  have empty : A.carrier = ∅ := by simp [Subcomplex.carrier,A]
  obtain ⟨f,h,⟨J⟩⟩ := relativeCellularApproximation A b (by simp [empty,Set.MapsTo])
  refine ⟨⟨f,?_⟩,⟨J.toHomotopy⟩⟩
  intro n
  cases n with
  | zero => simp [skeletonLT]
  | succ n =>
    simpa only [skeletonLT,skeleton, Nat.cast_le, Nat.lt_succ_iff] using h n

private lemma sameSource {T Y Z : Type u} [TopologicalSpace T] [TopologicalSpace Y]
    [TopologicalSpace Z] [HCG.Spec.Generated T] [HCG.Spec.Generated Y] (t : C(T,Y))
    (F G : C(Z,mappingPath t)) (h : ∀ z, pathSource t (F z) = pathSource t (G z)) :
    F.Homotopic G := by
  obtain ⟨hi,hp,_,S,h0,h1,_⟩ := C4_2.replacement.2.1 t
  let L : C(Z,mappingPath t) := ⟨_,hi.comp (hp.comp F.continuous)⟩
  have aux (M : C(Z,mappingPath t)) (hm : ∀ z, pathSource t (F z) = pathSource t (M z)) :
      L.Homotopic M := by
    refine ⟨{ toFun := fun q => S (forgetK.symm (M q.2,q.1))
              continuous_toFun := S.continuous.comp ((HCGMaps.product _ _).comp
                ((M.continuous.comp continuous_snd).prodMk continuous_fst))
              map_zero_left := fun z => (h0 _).trans (congrArg (constantPath t) (hm z).symm)
              map_one_left := fun z => h1 _ }⟩
  exact (aux F (fun _ => rfl)).symm.trans (aux G h)

theorem filtered : filteredType.{u} := by
  intro E B T Y _ _ _ _ _ _ _ _ s t e b w
  refine ⟨approximate b,?_⟩
  intro c J
  obtain ⟨F,hF,hf⟩ := HLayerMap.induced s t e b w
  obtain ⟨G,hG,hg⟩ := HLayerMap.appendTrack s t b c.map F hF J.evalAt
    (J.continuous.comp continuous_swap)
  refine ⟨F,G,hF,hG,sameSource t F G ?_,?_,?_⟩
  · intro z
    rw [hg]
    rfl
  · intro n z hz
    change pathProj t (G z) ∈ skeletonLT Y n
    rw [hG]
    exact c.skeletal n hz
  · intro x y
    have he : F (forgetK y).val = (forgetK (image s t e b w y)).val :=
      forgetK.injective (Subtype.ext (Prod.ext (hf _).1
        (forgetK.injective (ContinuousMap.ext (hf _).2))))
    refine ⟨he,?_⟩
    have hy : pathProj s (forgetK y).val = x := (forgetK y).property
    rw [hg]
    suffices ∀ (z : mappingPath s) (x : B) (a : hofib t (b x)),
        pathProj s z = x → F z = (forgetK a).val →
        (forgetK (move t (J.evalAt (pathProj s z)) (forgetK.symm ⟨F z,hF z⟩))).val =
        (forgetK (move t (J.evalAt x) a)).val from this _ _ _ hy he
    rintro z _ a rfl h
    have ha : (forgetK.symm ⟨F z,hF z⟩ : hofib t (b (pathProj s z))) = a :=
      forgetK.injective (Subtype.ext h)
    rw [ha]

theorem laws : lawsType.{u,v} := by
  intro r P Q R L K N n X Y Z f g
  constructor
  · intro i j k a b
    have eq : cov r f a ≫ cov r g b = cov r (f ≫ g) (K := N)
        (a ≫ Functor.whiskerLeft (FundamentalGroupoid.map f.map.hom) b ≫ (compIso f.map g.map N).hom) := by
      ext m : 1
      exact ModuleCat.hom_ext (LinearMap.ext ((((r P L m).2 (B := K) f).1 a).2 (E := N) g b))
    unfold pushH
    rw [← eq, homologyMap_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · intro i j k a b
    have eq : contra r g b ≫ contra r f a = contra r (f ≫ g) (K := N)
        ((compIso f.map g.map N).inv ≫ Functor.whiskerLeft (FundamentalGroupoid.map f.map.hom) b ≫ a) := by
      ext m : 1
      exact ModuleCat.hom_ext (LinearMap.ext ((((r P L m).2 (B := K) f).2 a).2 (E := N) g b))
    unfold pullH
    rw [← eq, homologyMap_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

theorem prism : prismType.{u,v} := by
  intro r P Q L K n X Y f g J hJ
  obtain ⟨s,t⟩ := LocalHomology.homotopy r L K f g J hJ n
  constructor
  · intro i j a
    unfold pushH
    rw [s a]
  · intro i j a
    have e := t ((homotopyIso J K).inv ≫ a)
    rw [Iso.hom_inv_id_assoc] at e
    unfold pullH
    rw [e]

private def modIso {X Y : ModuleCat.{u} ℤ} (e : X ≃+ Y) : X ≅ Y where
  hom := ModuleCat.ofHom e.toIntLinearEquiv.toLinearMap
  inv := ModuleCat.ofHom e.symm.toIntLinearEquiv.toLinearMap
  hom_inv_id := ModuleCat.hom_ext (LinearMap.ext e.left_inv)
  inv_hom_id := ModuleCat.hom_ext (LinearMap.ext e.right_inv)

private lemma modExt {X Y : ModuleCat.{u} ℤ} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g :=
  ModuleCat.hom_ext (LinearMap.ext h)

theorem chart : chartType.{u,v} := by
  intro X _ _ A x _ S L r W
  refine ⟨⟨Hom.isoOfComponents (fun n => modIso (W.s n).toAddEquiv) ?_,
    Hom.isoOfComponents (fun n => modIso (W.z n).toAddEquiv) ?_, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  · intro i j hij
    change j+1 = i at hij
    subst i
    simp only [chains, ChainComplex.of_d]
    apply modExt; intro c; exact (W.ds j c).symm
  · intro i j hij
    change i+1 = j at hij
    subst j
    simp only [cochains, CochainComplex.of_d]
    apply modExt; intro c; exact (W.dz i c).symm

theorem fiber : fiberType.{u,v} := by
  intro E B T Y _ _ _ _ s t e b c w J U V hu hv A _ q h k d l
  obtain ⟨F,_,hf,_,_,hn⟩ := HFiberSystem.natural.{u,v} s t e b w
  let a : system h ⟶ pullback (TopCat.ofHom b) (system k) :=
    { app := fun x => (H A q).map (TopCat.ofHom (F x.as))
      naturality := by
        rintro ⟨x⟩ ⟨y⟩ ⟨p⟩
        exact (hn U V hu hv A q p).1 }
  let z : pullback (TopCat.ofHom b) (system l) ⟶ system d :=
    { app := fun x => (D A q).map (TopCat.ofHom (F x.as)).op
      naturality := by
        rintro ⟨x⟩ ⟨y⟩ ⟨p⟩
        exact (hn U V hu hv A q p).2.symm }
  refine ⟨F,a,z,hf,fun x => ⟨rfl,rfl,?_,?_⟩⟩
  · exact ((H A q).map_comp (TopCat.ofHom (F x)) (TopCat.ofHom (V (J.evalAt x)))).symm
  · let i := homotopyIso (f := TopCat.ofHom b) (g := TopCat.ofHom c) J (system l)
    have hi : i.inv.app ⟨x⟩ = (D A q).map (TopCat.ofHom (V (J.evalAt x))).op := by
      apply (cancel_epi (i.hom.app ⟨x⟩)).mp
      rw [Iso.hom_inv_id_app]
      let p := J.evalAt x
      have hh := l.comp p p.symm
      rw [Path.symm_symm] at hh
      exact ((hh.symm.trans (l.resp _ _ ⟨(Path.Homotopy.reflTransSymm p).symm⟩)).trans
        (l.unit _)).symm
    exact (congrArg (fun m => m ≫ z.app ⟨x⟩) hi).trans
      ((D A q).map_comp (TopCat.ofHom (V (J.evalAt x))).op (TopCat.ofHom (F x)).op).symm

set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency true
theorem agreement :
    agreementType.{u,v} := by
  intro X Y _ _ _ _ _ _ A B x y _ _ S T L K r W U I O f c hc J hJ
  let F := onTotal A B c hc
  let e := homotopyIso (f := f.map) (g := F.map) J K
  obtain ⟨a,ha,p,hπ,hp,hg,hd⟩ := C3_7.prove_naturality W U c hc
  refine ⟨a,ha,p,hπ,hp,?_,?_⟩
  · intro η
    obtain ⟨g,k,hg,hk,⟨H⟩⟩ := hg (η ≫ e.hom)
    refine ⟨g,hg,fun n => ?_⟩
    have E : k ≫ O.s.hom = I.s.hom ≫ cov r F (η ≫ e.hom) := by
      ext m : 1
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      change O.s.hom.f m (k.f m z) = relativePush F (η ≫ e.hom) m (I.s.hom.f m z)
      rw [O.readS,I.readS]; exact hk m z
    refine Eq.trans ?_ ((prism r (P := total A) (Q := total B) (L := L) (K := K) n
      (X := W.cell.homology n) (Y := U.cell.homology n) f F J hJ).1 (forward r W I n) (forward r U O n) η)
    unfold pushH
    apply (cancel_mono (forward r U O n).hom).mp
    rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    change homologyMap g n ≫ homologyMap U.tensor.hom n ≫ homologyMap O.s.hom n =
      (homologyMap W.tensor.hom n ≫ homologyMap I.s.hom n) ≫ homologyMap (cov r F (η ≫ e.hom)) n
    rw [← Category.assoc, ← homologyMap_comp, ← H.homologyMap_eq,
      homologyMap_comp,Category.assoc,Category.assoc,← homologyMap_comp, E,homologyMap_comp]
  · intro η
    obtain ⟨g,k,hg,hk,⟨H⟩⟩ := hd (e.inv ≫ η)
    refine ⟨g,hg,fun n => ?_⟩
    have E : k ≫ I.z.hom = O.z.hom ≫ contra r F (e.inv ≫ η) := by
      ext m : 1
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      change I.z.hom.f m (k.f m z) = relativePull F (e.inv ≫ η) m (O.z.hom.f m z)
      rw [I.readZ,O.readZ]; exact hk m z
    refine Eq.trans ?_ ((prism r (P := total A) (Q := total B) (L := L) (K := K) n
      (X := W.dual.homology n) (Y := U.dual.homology n) f F J hJ).2 (backward r W I n) (backward r U O n) η)
    unfold pullH
    apply (cancel_epi (backward r U O n).hom).mp
    rw [Iso.hom_inv_id_assoc]
    apply (cancel_epi ((homologyFunctor _ _ n).mapIso O.z).hom).mp
    change homologyMap O.z.hom n ≫ (homologyMap O.z.inv n ≫ homologyMap U.hom.hom n) ≫
      homologyMap g n = homologyMap O.z.hom n ≫ homologyMap (contra r F (e.inv ≫ η)) n ≫
        homologyMap I.z.inv n ≫ homologyMap W.hom.hom n
    rw [Category.assoc, ← Category.assoc, ← homologyMap_comp, Iso.hom_inv_id, homologyMap_id,
      Category.id_comp, ← homologyMap_comp, H.homologyMap_eq, homologyMap_comp,
      ← Category.assoc, ← homologyMap_comp O.z.hom, ← E, homologyMap_comp,
      Category.assoc, ← Category.assoc (homologyMap I.z.hom n), ← homologyMap_comp I.z.hom,
      Iso.hom_inv_id, homologyMap_id, Category.id_comp]
end JointTopology.Homotopy.HFilteredNatural
