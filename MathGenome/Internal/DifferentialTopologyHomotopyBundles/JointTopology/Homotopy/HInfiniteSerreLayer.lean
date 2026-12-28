import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HInfiniteSerreLayer
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HLayer
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFiberSystem
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPathFib
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.AttachedCellPresentations
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular
open JointTopology.LocalSystems JointTopology.LocalHomology JointTopology.Compare
open scoped unitInterval
universe u v
namespace JointTopology.Homotopy.HInfiniteSerre
open HSerreH HFiberSystem.Spec HReplacements.Spec HFiberWeak.Spec
open HReplacements (continuous_forgetK continuous_toK)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace LayerComparison

private theorem serreOfHurewicz {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [CompactlyGeneratedSpace E] [CompactlyGeneratedSpace B] (s : C(E,B))
    (h : C1_5.Spec.IsHurewiczFibration.{u,u,u} s) : C1_5.Spec.IsSerreFibration s := by
  intro m a f w
  let A := Fin m → I
  let d : C(HCG.Spec.kProd (ULift.{u} A) I, HCG.Spec.kProd A I) :=
    ⟨fun z => HCG.forgetK.symm ((HCG.forgetK z).1.down,(HCG.forgetK z).2),
      (HCGMaps.product A I).comp ((continuous_uliftDown.comp continuous_forgetK.fst).prodMk
        continuous_forgetK.snd)⟩
  let l : C(HCG.Spec.kProd A I, HCG.Spec.kProd (ULift.{u} A) I) :=
    ⟨fun z => HCG.forgetK.symm (ULift.up (HCG.forgetK z).1,(HCG.forgetK z).2),
      (HCGMaps.product (ULift.{u} A) I).comp
        ((continuous_uliftUp.comp continuous_forgetK.fst).prodMk continuous_forgetK.snd)⟩
  obtain ⟨L,h0,hs⟩ := h (ULift.{u} A) (a.comp d)
    (f.comp ⟨ULift.down,continuous_uliftDown⟩) (fun x => w x.down)
  exact ⟨L.comp l,fun x => h0 (ULift.up x),fun x t => hs (ULift.up x) t⟩

variable (X : Fibration.{u})
def ambient : Fibration.{u} where
  E := TopCat.of (mappingPath X.s)
  B := X.B
  s := ⟨pathProj X.s, HReplacements.continuous_pathProj X.s⟩
  serre := by
    obtain ⟨_,_,h⟩ := HPathFib.endpoint X.s
    exact serreOfHurewicz _ h

open private skeletonPair from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWTopology
private lemma closedSk (i : ℕ) : IsClosed (skeletonLT X.B (i+1)) := by
  obtain ⟨L,hL⟩ := skeletonPair X.B (i+1)
  rw [← hL]
  exact P202.Topology.subcomplexClosed L

def restrict (i : ℕ) : Fibration.{u} where
  E := TopCat.of (X.s ⁻¹' skeletonLT X.B (i+1))
  B := TopCat.of (skeletonLT X.B (i+1))
  ge := HLayer.generatedClosed ((closedSk X i).preimage X.s.continuous)
  gb := HLayer.generatedClosed (closedSk X i)
  cw := P202.Topology.skeletalCWStructure (i+1)
  s := ⟨fun x => ⟨X.s x.val,x.property⟩,
    (X.s.continuous.comp continuous_subtype_val).subtype_mk _⟩
  serre := by
    intro m h f w
    let b : C(skeletonLT X.B (i+1), X.B) := ⟨Subtype.val,continuous_subtype_val⟩
    let e : C(X.s ⁻¹' skeletonLT X.B (i+1), X.E) := ⟨Subtype.val,continuous_subtype_val⟩
    obtain ⟨H,h0,hH⟩ := X.serre m (b.comp h) (e.comp f)
      (fun x => congrArg Subtype.val (w x))
    have hmem : ∀ z, H z ∈ X.s ⁻¹' skeletonLT X.B (i+1) := by
      intro z
      change X.s (H z) ∈ skeletonLT X.B (i+1)
      rw [show X.s (H z) = b (h z) from hH (HCG.forgetK z).1 (HCG.forgetK z).2]
      exact (h z).property
    exact ⟨⟨fun z => ⟨H z,hmem z⟩,H.continuous.subtype_mk _⟩,
      fun x => Subtype.ext (h0 x), fun x t => Subtype.ext (hH x t)⟩

variable (p : ℕ)

def constantSquare : Square (restrict X p) (restrict (ambient X) p) where
  e := ⟨fun z => ⟨constantPath X.s z.val,z.property⟩,
    ((HReplacements.continuous_constantPath X.s).comp continuous_subtype_val).subtype_mk _⟩
  b := ContinuousMap.id _
  w _ := rfl

variable (x : (restrict X p).B)

def forgetFiber : C(Fiber (restrict X p).s x,Fiber X.s x.val) :=
  ⟨fun z => HCG.forgetK.symm ⟨(HCG.forgetK z).val.val,
    congrArg Subtype.val (show (restrict X p).s (HCG.forgetK z).val = x from
      (HCG.forgetK z).property)⟩,
    continuous_toK ((continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_forgetK)).subtype_mk _)⟩

def liftFiber : C(Fiber X.s x.val, Fiber (restrict X p).s x) := by
  let e (z : Fiber X.s x.val) :
      (restrict X p).E := ⟨(HCG.forgetK z).val,by
        change X.s (HCG.forgetK z).val ∈ skeletonLT X.B (p+1)
        rw [show X.s (HCG.forgetK z).val = x.val from (HCG.forgetK z).property]
        exact x.property⟩
  have h : Continuous e := (continuous_subtype_val.comp continuous_forgetK).subtype_mk _
  exact ⟨fun z => HCG.forgetK.symm ⟨e z,Subtype.ext (HCG.forgetK z).property⟩,
    continuous_toK (h.subtype_mk _)⟩

instance : IsIso (TopCat.ofHom (forgetFiber X p x)) :=
  ⟨TopCat.ofHom (liftFiber X p x),TopCat.ext (fun _ => rfl),TopCat.ext (fun _ => rfl)⟩

variable (M : Type v) [AddCommGroup M] (q : ℕ)

/-- Forgetting skeletal membership on either fiber gives precisely the original
constant-path comparison. -/
theorem fiberMapIso
    (G : C(Fiber (restrict X p).s x,Fiber (restrict (ambient X) p).s x))
    (hG : ∀ z, (HCG.forgetK (G z)).val = (constantSquare X p).e (HCG.forgetK z).val) :
    IsIso ((H M q).map (TopCat.ofHom G)) := by
  obtain ⟨j,hj,hJ⟩ := HFiberSystem.comparison.{u,v} X.s X.serre x.val
  have e : TopCat.ofHom G ≫ TopCat.ofHom (forgetFiber (ambient X) p x) =
      TopCat.ofHom (forgetFiber X p x) ≫ TopCat.ofHom j := by
    apply TopCat.ext
    intro z
    apply HCG.forgetK.injective
    apply Subtype.ext
    exact (congrArg Subtype.val (hG z)).trans (hj (forgetFiber X p x z)).symm
  have h := (hJ M q).1
  have hi : IsIso ((H M q).map (TopCat.ofHom G) ≫
      (H M q).map (TopCat.ofHom (forgetFiber (ambient X) p x))) := by
    rw [← Functor.map_comp,e,Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((H M q).map (TopCat.ofHom (forgetFiber (ambient X) p x)))

theorem stalkMapIso {A B : Fibration.{u}} (g : Square A B) (y : A.B)
    (h : ∀ (G : C(Fiber A.s y,Fiber B.s (g.b y))),
      (∀ z, (HCG.forgetK (G z)).val = g.e (HCG.forgetK z).val) →
      IsIso ((H M q).map (TopCat.ofHom G)))
    (L : C(hofib A.s y,hofib B.s (g.b y)))
    (hl : ∀ z, L z = image A.s B.s g.e g.b g.w z) :
    IsIso ((H M q).map (TopCat.ofHom L)) := by
  obtain ⟨F,G,hF,hG,hs,_⟩ := HFiberSystem.natural.{u,v} A.s B.s g.e g.b g.w
  obtain ⟨j,hj,hJ⟩ := HFiberSystem.comparison.{u,v} _ A.serre y
  obtain ⟨k,hk,hK⟩ := HFiberSystem.comparison.{u,v} _ B.serre (g.b y)
  have h1 := (hJ M q).1
  have h2 := (hK M q).1
  have h3 := h (G y) (hG y)
  rw [show L = F y from ContinuousMap.ext fun z => (hl z).trans (hF y z).symm]
  have eq : TopCat.ofHom j ≫ TopCat.ofHom (F y) =
      TopCat.ofHom (G y) ≫ TopCat.ofHom k :=
    congrArg (fun a : C(Fiber A.s y,hofib B.s (g.b y)) => TopCat.ofHom a)
      (hs y j k hj hk)
  have h4 : IsIso ((H M q).map (TopCat.ofHom j) ≫ (H M q).map (TopCat.ofHom (F y))) := by
    rw [← Functor.map_comp,eq,Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left ((H M q).map (TopCat.ofHom j)) _

section
variable {B : TopCat.{u}} {L N : System.{0,max u v} ℤ B} (r : Rules.{u,v})

private lemma covCancellation
    (a : L ⟶ pullback (𝟙 B) N) (b : N ⟶ pullback (𝟙 B) L)
    (hab : ∀ y, a.app y ≫ b.app y = 𝟙 (L.obj y)) :
    cov r (𝟙 (emptyPair B)) (K := N) a ≫ cov r (𝟙 (emptyPair B)) (K := L) b =
      𝟙 (chains r (emptyPair B) L) := by
  let f := 𝟙 (emptyPair B)
  have e : a ≫ Functor.whiskerLeft (FundamentalGroupoid.map f.map.hom) b ≫
      (compIso f.map f.map L).hom = (unitIso L).hom := by
    apply NatTrans.ext
    funext y
    change a.app y ≫ b.app y ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id,hab]
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h := (((r (R := ℤ) (emptyPair B) L n).2 (Q := emptyPair B) (B := N) f).1 a).2
    (D := emptyPair B) (E := L) f b x
  rw [e] at h
  exact h.trans ((r (emptyPair B) L n).1.2.2.2.2.1 x)

/-- Pullback by the identity is canonically trivial. Invert the resulting
natural isomorphism and use the two local chain composition laws. -/
theorem localIso (a : L ⟶ pullback (𝟙 B) N) (h : ∀ y, IsIso (a.app y)) :
    IsIso (cov r (𝟙 (emptyPair B)) (K := N) a) := by
  have ha := NatIso.isIso_of_isIso_app a
  let b := (unitIso N).hom ≫ inv a ≫ (unitIso L).hom
  refine ⟨cov r (𝟙 (emptyPair B)) (K := L) b,
    covCancellation (B := B) (L := L) (N := N) r a b ?_,
    covCancellation (B := B) (L := N) (N := L) r b a ?_⟩
  · intro y
    change a.app y ≫ 𝟙 _ ≫ (inv a).app y ≫ 𝟙 _ = 𝟙 _
    rw [Category.id_comp,Category.comp_id]
    exact NatTrans.congr_app (IsIso.hom_inv_id a) y
  · intro y
    change (𝟙 _ ≫ (inv a).app y ≫ 𝟙 _) ≫ a.app y = 𝟙 _
    rw [Category.id_comp,Category.comp_id]
    exact NatTrans.congr_app (IsIso.inv_hom_id a) y

private theorem rowBijective (a : L ⟶ pullback (𝟙 B) N) (h : ∀ y, IsIso (a.app y))
    (i : ℕ) {V W : ModuleCat.{max u v} ℤ}
    (d : V ≃+ (chains r (emptyPair B) L).homology i)
    (e : W ≃+ (chains r (emptyPair B) N).homology i)
    (f : V →+ W)
    (comm : ∀ z, e (f z) = homologyMap (cov r (𝟙 (emptyPair B)) (K := N) a) i (d z)) :
    Function.Bijective f := by
  have hc := localIso (B := B) (L := L) (N := N) r a h
  have hb := (ConcreteCategory.isIso_iff_bijective
    (homologyMap (cov r (𝟙 (emptyPair B)) (K := N) a) i)).mp (by infer_instance)
  constructor
  · intro z w eq
    apply d.injective
    apply hb.1
    exact (comm z).symm.trans ((congrArg e eq).trans (comm w))
  · intro w
    obtain ⟨y,hy⟩ := hb.2 (e w)
    obtain ⟨z,rfl⟩ := d.surjective y
    exact ⟨z,e.injective ((comm z).trans hy)⟩

end

abbrev rowSystem {A : Fibration.{u}} {r : Rules.{u,v}} (S : Sequence M A r) (q : ℕ) :=
  system (S.act q)

theorem pageTwo {r : Rules.{u,v}} (S : Sequence M (restrict X p) r)
    (U : Sequence M (restrict (ambient X) p) r)
    (f : PageMap S.pages U.pages) (h : Natural S U (constantSquare X p) f)
    (i q : ℕ) : Function.Bijective (f.f 2 i ((i : ℤ)+q)) := by
  obtain ⟨F,a,hF,ha,he⟩ := h.2.2 q
  have his : ∀ y, IsIso (a.app y) := by
    rintro ⟨y⟩
    rw [ha]
    exact stalkMapIso M q (constantSquare X p) y (fiberMapIso X p y M q) (F y) (hF y)
  exact rowBijective (B := (restrict X p).B)
    (L := rowSystem M (A := restrict X p) S q)
    (N := rowSystem M (A := restrict (ambient X) p) U q)
    r a his i (V := S.pages.E 2 i ((i : ℤ)+q)) (W := U.pages.E 2 i ((i : ℤ)+q))
    (S.second i q) (U.second i q) (f.f 2 i ((i : ℤ)+q)) (he i)

open P202Specs.SingularChains
theorem negative (Y : TopCat.{u}) (n : ℤ) (hn : n < 0) :
    Subsingleton (((K M).obj Y).homology n) := by
  apply ModuleCat.subsingleton_of_isZero
  exact ShortComplex.isZero_homology_of_isZero_X₂ (((K M).obj Y).sc n)
    ((complex ℤ M Y).isZero_extend_X (degreeEmbedding 0) n
      (by intro i; change (0 : ℤ) + i ≠ n; omega))

theorem rangeComp {A B C : TopCat.{u}} (g : A ⟶ B) (j : B ⟶ C) (i : A ⟶ C)
    (e : g ≫ j = i) (n : ℤ)
    (h : Function.Surjective (homologyMap ((K M).map g) n)) :
    (homologyMap ((K M).map i) n).hom.toAddMonoidHom.range =
      (homologyMap ((K M).map j) n).hom.toAddMonoidHom.range := by
  rw [← e,Functor.map_comp,homologyMap_comp]
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨homologyMap ((K M).map g) n x,rfl⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨x,rfl⟩ := h z
    exact ⟨x,rfl⟩
end LayerComparison

open LayerComparison in
theorem layerImage : layerImageType.{u,v} := by
  intro M _ r D h X p n j hj
  let A := LayerComparison.restrict X p
  let B := LayerComparison.restrict (ambient X) p
  let g : Square A B := constantSquare X p
  obtain ⟨f,hf,hc⟩ := h g (fun _ _ hx => hx)
  let i : A.E ⟶ X.E := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  have e : TopCat.ofHom g.e ≫ j = i := TopCat.ext (fun x => hj (g.e x))
  refine rangeComp M (TopCat.ofHom g.e) j i e n ?_
  · by_cases hn : n < 0
    · exact fun y => ⟨0,(negative M B.E n hn).elim _ y⟩
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = (k : ℤ) := ⟨n.toNat,by omega⟩
    exact (hc (pageTwo X p M (D A) (D B) f hf) k).2

end JointTopology.Homotopy.HInfiniteSerre
