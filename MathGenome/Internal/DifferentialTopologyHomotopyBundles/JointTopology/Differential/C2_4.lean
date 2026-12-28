import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C2_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DDegreeFiber
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory P202Specs.LocalOrientation P202Specs.CompactOrientation
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open JointTopology.DiskSpec JointTopology.DiskProduct JointTopology.OrientationSpec
open JointTopology.LinearSignSpec JointTopology.DegreeFiber
namespace JointTopology.ModTwoDegree
open private representative change_same change_cycle from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Orientation
open private represents_unique rep_zsmul from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
open private gen_iff from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C2_2
private abbrev F := ZMod 2
private abbrev red := Int.castRingHom F
variable {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (A : P202Specs.LocalOrientation.Manifold n X) (B : P202Specs.LocalOrientation.Manifold n Y)

include A in
private lemma localReduction (x : X) (g : LocalGroup ℤ X x n) (hg : IsGenerator ℤ g)
    (a : Chains ℤ (localPair X x).space n) (ha : Represents ℤ (localPair X x) a g)
    (b : LocalGroup F X x n) (hb : Represents F (localPair X x) (change ℤ red a) b) :
    IsGenerator F b := by
  obtain ⟨c,hc,hx⟩ := A.covers x
  let t : c.source := ⟨x,hx⟩
  let i := chartInclusion c t
  let j := centered c t
  let H := relativeHomologyFunctor ℤ ℤ (n : ℤ)
  let K := relativeHomologyFunctor F F (n : ℤ)
  have : IsIso (H.map i) := P202.LocalOrientation.chartExcision ℤ n X A c t n
  have : IsIso (K.map i) := P202.LocalOrientation.chartExcision F n X A c t n
  have : IsIso (H.map j) := Orientation.centered_iso c t ℤ
  have : IsIso (K.map j) := Orientation.centered_iso c t F
  obtain ⟨u,hu⟩ := (ModuleCat.epi_iff_surjective (H.map i)).mp inferInstance g
  have gu := (gen_iff ℤ (H.map i) u).mp (hu.symm ▸ hg)
  have gv := (gen_iff ℤ (H.map j) u).mpr gu
  obtain ⟨z,⟨oz,gz⟩,_⟩ := DLinearSign.generators ℤ n _ (frame n) 1
  obtain ⟨s,hs,_⟩ := P202.LocalOrientation.generator_change ℤ _ _ gv gz
  have ov : Oriented ℤ (frame n) s (H.map j u) := by
    rw [← hs,DLinearSign.oriented_eq ℤ _ _ oz,Units.val_one,one_smul]
    exact (congrArg (Oriented ℤ (frame n) s) (int_smul_eq_zsmul (ModuleCat.isModule _) s.val
      (DLinearSign.framed ℤ (frame n)))).mpr (DLinearSign.oriented ℤ (frame n) s)
  obtain ⟨l,hl⟩ := representative (P := chartLocalPair c t) (n := n) u
  obtain ⟨v,hv⟩ := change_cycle red hl
  have hi := represents_push ℤ i hl
  change Represents ℤ _ _ (H.map i u) at hi
  rw [hu] at hi
  have hi' := represents_push F i hv
  rw [← change_push] at hi'
  have eb : b = K.map i v := represents_unique F hb (change_same red ⟨_,ha,hi⟩ hi') rfl
  rw [eb,gen_iff]
  apply (gen_iff F (K.map j) v).mp
  obtain ⟨f,hf⟩ := radial n
  have hj := represents_push F j hv
  rw [← change_push] at hj
  have h := change_same red ⟨_,ov f hf,represents_push ℤ j hl⟩ hj
  rw [DLinearSign.extension ℤ F red n _ _ _ _] at h
  obtain ⟨w,⟨ow,gw⟩,_⟩ := DLinearSign.generators F n _ (frame n) s
  have e : K.map j v = w := represents_unique F h (ow f hf) rfl
  rwa [e]

private lemma reduceClass [CompactSpace X] (o : Orientation ℤ A) (p : Orientation F A)
    (a : homology ℤ ℤ (TopCat.of X) n) (b : homology F F (TopCat.of X) n)
    (ha : HasLocalValues ℤ o.val Set.univ (absoluteToSupported ℤ X n a))
    (hb : HasLocalValues F p.val Set.univ (absoluteToSupported F X n b)) :
    ∃ l, Represents ℤ (supportedPair X Set.univ) l (absoluteToSupported ℤ X n a) ∧
      Represents F (supportedPair X Set.univ) (change ℤ red l) (absoluteToSupported F X n b) := by
  obtain ⟨l,hl⟩ := representative (P := supportedPair X Set.univ) (n := n)
    (absoluteToSupported ℤ X n a)
  obtain ⟨v,hv⟩ := change_cycle red hl
  refine ⟨l,hl,?_⟩
  suffices v = absoluteToSupported F X n b by rwa [← this]
  apply Orientation.detection F n X A Set.univ isCompact_univ
  funext x
  change restrictPoint F x.property n v = restrictPoint F x.property n _
  rw [hb]
  have h := represents_push ℤ (pointMap x.property) hl
  change Represents ℤ _ _ (restrictPoint ℤ x.property n _) at h
  rw [ha] at h
  have h' := represents_push F (pointMap x.property) hv
  rw [← change_push] at h'
  exact ((Orientation.modTwo n X A).1 x.val).unique
    (localReduction A x.val _ (o.property.1 x.val) _ h _ h') (p.property.1 x.val)

private def whole (f : C(X,Y)) : supportedPair X Set.univ ⟶ supportedPair Y Set.univ :=
  ⟨TopCat.ofHom f,fun _ h => (h trivial).elim⟩

private lemma natural (R : Type) [CommRing R] (f : C(X,Y))
    (a : homology R R (TopCat.of X) n) :
    (relativeHomologyFunctor R R n).map (whole f) (absoluteToSupported R X n a) =
      absoluteToSupported R Y n ((homologyFunctor R R n).map (TopCat.ofHom f) a) := by
  have e := congrArg (fun u => HomologicalComplex.homologyMap u (n : ℤ))
    (projection_map (ordinaryFunctor R R) (whole f))
  simp only [HomologicalComplex.homologyMap_comp] at e
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) a

private lemma compareDegree [CompactSpace X] [CompactSpace Y] (f : C(X,Y))
    (o : Orientation ℤ A) (p : Orientation ℤ B)
    (a : homology ℤ ℤ (TopCat.of X) n) (b : homology ℤ ℤ (TopCat.of Y) n)
    (ha : HasLocalValues ℤ o.val Set.univ (absoluteToSupported ℤ X n a))
    (hb : HasLocalValues ℤ p.val Set.univ (absoluteToSupported ℤ Y n b))
    (k : ℤ) (hk : Degree ℤ n f a b k) : HasDegree A B f k := by
  intro u v x y hx hy
  obtain ⟨l,hl,hl'⟩ := reduceClass A o u a x ha hx
  obtain ⟨m,hm,hm'⟩ := reduceClass B p v b y hb hy
  have h := represents_push ℤ (whole f) hl
  unfold Degree at hk
  have hk' := hk.trans (int_smul_eq_zsmul (ModuleCat.isModule _) k b)
  rw [natural,hk',map_zsmul] at h
  have h' := represents_push F (whole f) hl'
  rw [← change_push,natural] at h'
  have e := change_same red ⟨_,rep_zsmul ℤ k hm,h⟩ h'
  have eq : change ℤ red (k • m) = k • change ℤ red m :=
    map_zsmul (Finsupp.mapRange.addMonoidHom red.toAddMonoidHom) _ _
  rw [eq] at e
  apply (Orientation.ordinary F n Y B v isCompact_univ).1.1
  rw [Int.cast_smul_eq_zsmul,map_zsmul]
  exact represents_unique F e (rep_zsmul F k hm') rfl

open LocalDegree in
private lemma oneCoefficient (o : Orientation F A) (p : Orientation F B)
    (f : C(X,Y)) (y : Y) (hr : Regular n f y) (x : f ⁻¹' {y}) :
    Coefficient F f y x (o.val x.val) (p.val y) 1 := by
  let := A.hausdorff
  let := B.hausdorff
  obtain ⟨r,s,L,hL⟩ := hr x
  obtain ⟨a,⟨ha,ga⟩,_⟩ := generator F n X x.val r 1
  obtain ⟨b,⟨hb,gb⟩,_⟩ := generator F n Y y s 1
  rw [((Orientation.modTwo n X A).1 x.val).unique (o.property.1 _) ga,
    ((Orientation.modTwo n Y B).1 y).unique (p.property.1 _) gb]
  obtain ⟨⟨U,hU,k,hk⟩,h⟩ := localDegree F n X Y x.val y r s f x.property
    f.continuous.continuousAt L hL
  obtain ⟨hi,T,⟨e,ht⟩,_⟩ := h U hU k hk
  let H := relativeHomologyFunctor F F (n : ℤ)
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective (H.map (r.param U hU))).mp inferInstance a
  refine ⟨r,U,hU,k,hk,z,hz,?_⟩
  rw [one_smul,← e,ModuleCat.comp_apply,hz]
  exact (ht 1 1 a b ha hb).2 inferInstance

theorem modTwoDegree : theoremType := by
  classical
  intro n X Y _ _ A B _ _ _ f
  obtain ⟨u,hu,uu⟩ := (Orientation.modTwo n X A).2
  obtain ⟨v,hv,uv⟩ := (Orientation.modTwo n Y B).2
  let o : Orientation F A := ⟨u,hu⟩
  let p : Orientation F B := ⟨v,hv⟩
  have unique : ∃! d, HasDegree A B f d := by
    obtain ⟨d,hd,ud⟩ := Orientation.degree F n X Y A B o p f
    refine ⟨d,?_,fun e he => ud e (he o p)⟩
    intro r s
    rw [show r = o from Subtype.ext (uu _ r.property),
        show s = p from Subtype.ext (uv _ s.property)]
    exact hd
  refine ⟨unique,?_⟩
  intro d hd
  refine ⟨?_,?_,?_,?_⟩
  · intro y hr
    obtain ⟨hf,_,sum⟩ := formula F n X Y A B o p f y hr
    let := hf.fintype
    obtain ⟨a,ha,_⟩ := (Orientation.ordinary F n X A o isCompact_univ).2
    obtain ⟨b,hb,_⟩ := (Orientation.ordinary F n Y B p isCompact_univ).2
    refine ⟨hf,?_⟩
    have eq := (sum (fun _ => 1) (oneCoefficient A B o p f y hr) a b ha hb d).mp
      (hd o p a b ha hb)
    simpa [Nat.card_eq_fintype_card] using eq
  · rintro g ⟨H⟩ r s a b ha hb
    unfold Degree
    rw [← (P202.PrismHomotopy.homology F F (f := TopCat.ofHom f) (g := TopCat.ofHom g) H n).1]
    exact hd r s a b ha hb
  · intro Z _ C' _ _ g e he r s a c ha hc
    obtain ⟨b,hb,_⟩ := (Orientation.ordinary F n Y B p isCompact_univ).2
    have h₁ := hd r p a b ha hb
    have h₂ := he p s b c hb hc
    unfold Degree at h₁ h₂ ⊢
    rw [show TopCat.ofHom (g.comp f) = TopCat.ofHom f ≫ TopCat.ofHom g from rfl,
      Functor.map_comp,ModuleCat.comp_apply,h₁,map_smul,h₂,mul_smul]
  · intro r s a b ha hb k hk
    exact unique.unique hd (compareDegree A B f r s a b ha hb k hk)

end JointTopology.ModTwoDegree
