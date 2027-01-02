import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomConnectedDetection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorDerived
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorUnitDiagrams

noncomputable section
open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Union
open BottSpaceSpec ThomFunctorSpec JointGeometry.Spectra.Specs
open JointGeometry.StableWedges JointGeometry.StableWedges.Specs CategoryTheory.Limits
open scoped DirectSum Classical unitInterval
open private rawWedgePiComparison rawWedgePiComparison_surjective wedgeReflectionIso from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableWedges
open private isClosed_point from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {J : Type}

theorem wedge_groups (E : J → ConvenientSpectrum.{0}) (j : ℤ) :
    Function.Bijective (wedgePiComparison E j) := by
  refine ⟨wedgePiComparison_injective E j,?_⟩
  let F := fun i => (E i).obj
  let r := (wedgeReflectionIso E).hom.hom
  have : IsIso r := (convenientStages.ι.mapIso (wedgeReflectionIso E)).isIso_hom
  have : IsIso (stablePiMap r j) := (stablePiFunctor j).map_isIso r
  have ht (i : J) (n : ℕ) : T1Space ((F i).stage n) := by
    let := ((E i).property n).1
    exact ⟨isClosed_point ((E i).property n).2⟩
  have sur := ((ConcreteCategory.isIso_iff_bijective (stablePiMap r j)).mp inferInstance).2.comp
    (rawWedgePiComparison_surjective F ht j)
  have h : wedgePiComparison E j = (stablePiMap r j).hom.comp (rawWedgePiComparison F j) := by
    apply DirectSum.addHom_ext
    intro i x
    simp only [wedgePiComparison,rawWedgePiComparison,AddMonoidHom.comp_apply,
      DirectSum.toAddMonoid_of]
    erw [DirectSum.toAddMonoid_of]
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom ((stablePiFunctor j).map_comp (wedgeSummand F i) r)) x
  rw [h]
  exact sur

theorem stable_sum {E : J → ConvenientSpectrum.{0}} {Y : ConvenientSpectrum.{0}}
    (a : ∀ i, E i ⟶ Y) (ha : IsColimit (Cofan.mk Y a))
    {Z : H} (u v : L.obj Y ⟶ Z) (e : ∀ i, L.map (a i) ≫ u = L.map (a i) ≫ v) :
    u = v := by
  let t := (strictWedgeCoproduct E).coconePointUniqueUpToIso ha
  have ht (i : J) : convenientWedgeSummand E i ≫ t.hom = a i :=
    (strictWedgeCoproduct E).comp_coconePointUniqueUpToIso_hom ha ⟨i⟩
  obtain ⟨R,q,hq,hr,b,hb,⟨col⟩⟩ := Compactness.derivedWedge E
  let m := Cofan.IsColimit.desc (strictWedgeCoproduct R)
    (fun i => q i ≫ convenientWedgeSummand E i)
  have hm (i : J) : convenientWedgeSummand R i ≫ m = q i ≫ convenientWedgeSummand E i :=
    Cofan.IsColimit.fac (strictWedgeCoproduct R) _ i
  have weak : convenientStableEquivalence m := by
    intro j
    let d := DirectSum.map fun i => (stablePiMap (q i).hom j).hom
    have bij : Function.Bijective d := by
      have b (i : J) := (ConcreteCategory.isIso_iff_bijective _).mp ((hq i).2 j)
      exact ⟨(DirectSum.map_injective _).mpr (fun i => (b i).1),
        (DirectSum.map_surjective _).mpr (fun i => (b i).2)⟩
    have k : (stablePiMap m.hom j).hom.comp (wedgePiComparison R j) =
        (wedgePiComparison E j).comp d := by
      apply DirectSum.addHom_ext
      intro i x
      simp only [wedgePiComparison,AddMonoidHom.comp_apply,d,DirectSum.map_of,
        DirectSum.toAddMonoid_of]
      have eq := congrArg (stableGroupFunctor j).map (hm i)
      rw [Functor.map_comp,Functor.map_comp] at eq
      erw [DirectSum.toAddMonoid_of]
      exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom eq) x
    rw [ConcreteCategory.isIso_iff_bijective,← Function.Bijective.of_comp_iff _ (hr j)]
    change Function.Bijective ((stablePiMap m.hom j).hom.comp (wedgePiComparison R j))
    rw [k]
    exact (wedge_groups E j).comp bij
  have : IsIso (L.map m) := convenientStableEquivalence.Q_inverts m weak
  apply (cancel_epi (L.map t.hom)).mp
  apply (cancel_epi (L.map m)).mp
  apply Cofan.IsColimit.hom_ext col
  intro i
  have : IsIso (L.map (q i)) := convenientStableEquivalence.Q_inverts _ (hq i).2
  apply (cancel_epi (L.map (q i))).mp
  change L.map (q i) ≫ b i ≫ _ = L.map (q i) ≫ b i ≫ _
  have fac : L.map (q i) ≫ b i ≫ L.map m ≫ L.map t.hom = L.map (q i) ≫ L.map (a i) := by
    rw [← Category.assoc,hb,← Category.assoc,← L.map_comp,hm,L.map_comp,Category.assoc,
      ← L.map_comp,ht]
  simpa only [Category.assoc] using
    ((fac =≫ u).trans (((Category.assoc _ _ _).trans (congrArg (L.map (q i) ≫ ·) (e i))).trans
      ((Category.assoc _ _ _).symm.trans (fac =≫ v).symm)))

structure Bouquet {X : J → BasedSpace.{0}} {Y : BasedSpace.{0}}
    (a : ∀ i, BasedMap (X i) Y) : Prop where
  cover : ∀ y : Y, y = Y.point ∨ ∃ i x, a i x = y
  extend : ∀ (Z : BasedSpace.{0}) (f : ∀ i, BasedMap (X i) Z),
    ∃ g : BasedMap Y Z, ∀ i x, g (a i x) = f i x

theorem Bouquet.suspend {X : J → BasedSpace.{0}} {Y : BasedSpace.{0}}
    {a : ∀ i, BasedMap (X i) Y} (h : Bouquet a) :
    Bouquet (fun i => suspMap (a i)) := by
  constructor
  · intro z
    refine Quot.inductionOn z ?_
    rintro ⟨t,y⟩
    change suspMk Y t y = _ ∨ _
    rcases h.cover y with rfl|⟨i,x,rfl⟩
    · exact .inl (suspMk_eq_point (.inr (.inr rfl)))
    · exact .inr ⟨i,suspMk _ t x,rfl⟩
  · intro Z f
    let T := based C(I,Z) (ContinuousMap.const _ Z.point)
    let b (i : J) : BasedMap (X i) T :=
      ⟨(⟨fun p => f i (suspMk _ p.2 p.1),(f i).hom.continuous.comp
        ((continuous_suspMk _).comp continuous_swap)⟩ : C(X i × I,Z)).curry,by
          apply ContinuousMap.ext
          intro t
          change f i (suspMk _ t (X i).point) = Z.point
          rw [suspMk_eq_point (.inr (.inr rfl)),BasedMap.point_eq]⟩
    obtain ⟨g,hg⟩ := h.extend T b
    let l : C(I × Y,Z) := (ContinuousMap.uncurry (show C(Y,C(I,Z)) from g.hom)).comp
      ⟨Prod.swap,continuous_swap⟩
    have e (i : J) x t : l (t,a i x) = f i (suspMk _ t x) :=
      congrArg (fun c : T => (show C(I,Z) from c) t) (hg i x)
    have p (t : I) : l (t,Y.point) = Z.point :=
      congrArg (fun c : T => (show C(I,Z) from c) t) g.point_eq
    have hl (q : I × Y) (k : q.1 = 0 ∨ q.1 = 1 ∨ q.2 = Y.point) : l q = Z.point := by
      obtain ⟨t,y⟩ := q
      rcases h.cover y with rfl|⟨i,x,rfl⟩
      · exact p t
      rcases k with h0|h1|hy
      · rw [e,suspMk_eq_point (.inl h0),BasedMap.point_eq]
      · rw [e,suspMk_eq_point (.inr (.inl h1)),BasedMap.point_eq]
      · change a i x = Y.point at hy
        rw [hy,p]
    refine ⟨suspDesc l hl,fun i x => ?_⟩
    exact Quot.inductionOn x fun q => e i q.2 q.1

theorem Bouquet.transfer {X X' : J → BasedSpace.{0}} {Y Y' : BasedSpace.{0}}
    {a : ∀ i, BasedMap (X i) Y} {a' : ∀ i, BasedMap (X' i) Y'}
    (h : Bouquet a) (e : ∀ i, X' i = X i) (d : Y' = Y) (u : ∀ i, HEq (a' i) (a i)) :
    Bouquet a' := by
  have : X' = X := funext e
  subst X' Y'
  rwa [show a' = a from funext fun i => eq_of_heq (u i)]

def bouquet_colimit {E : J → ConvenientSpectrum.{0}} {Y : ConvenientSpectrum.{0}}
    (a : ∀ i, E i ⟶ Y) (h : ∀ n, Bouquet (fun i => (a i).hom.level n)) :
    IsColimit (Cofan.mk Y a) := by
  have ex (s : Cofan E) (n : ℕ) := (h n).extend (s.pt.obj.stage n)
    (fun i => (s.inj i).hom.level n)
  choose g hg using ex
  let d (s : Cofan E) : Y ⟶ s.pt := ⟨⟨g s,by
    intro n t x
    rcases (h n).cover x with rfl|⟨i,z,rfl⟩
    · rw [BasedMap.point_eq,suspMk_eq_point (.inr (.inr rfl)),BasedMap.point_eq,
        BasedMap.point_eq,suspMk_eq_point (.inr (.inr rfl)),BasedMap.point_eq]
    · rw [← (a i).hom.commute,hg,hg,(s.inj i).hom.commute]⟩⟩
  refine Cofan.IsColimit.mk _ d (fun s i => ?_) (fun s m hm => ?_)
  · apply ObjectProperty.hom_ext
    exact SpectrumMap.ext (fun n x => hg s n i x)
  · apply ObjectProperty.hom_ext
    apply SpectrumMap.ext
    intro n x
    rcases (h n).cover x with rfl|⟨i,z,rfl⟩
    · exact (m.hom.level n).point_eq.trans (g s n).point_eq.symm
    · exact (congrArg (fun v : E i ⟶ s.pt => v.hom.level n z) (hm i)).trans (hg s n i z).symm


open Block UnitDescent Topology
variable {B : BU} (M : Realization B) (P : J → Base B)

def unionBase : Base B :=
  ⟨Σ i, (P i).X,⟨fun x => (P x.1).f x.2,continuous_sigma fun i => (P i).f.continuous⟩⟩

def injection (i : J) : ThomFunctorSpec.Over (P i) (unionBase P) :=
  ⟨⟨@Sigma.mk J (fun j => (P j).X) i,continuous_sigmaMk⟩,fun _ => rfl⟩

def summand (i : J) : Summand (injection P i) where
  s := Set.range (injection P i).g
  clopen := isClopen_range_sigmaMk
  back := ⟨_,(show IsEmbedding (injection P i).g from IsEmbedding.sigmaMk).toHomeomorph.symm.continuous⟩
  inside x := ⟨x,rfl⟩
  left x := (show IsEmbedding (injection P i).g from IsEmbedding.sigmaMk).toHomeomorph.symm_apply_apply x
  right x := congrArg Subtype.val
    ((show IsEmbedding (injection P i).g from IsEmbedding.sigmaMk).toHomeomorph.apply_symm_apply x)

variable (r : ℕ) {Z : BasedSpace.{0}} (f : ∀ i, BasedMap (level (P i) M.A r) Z)
def rawDesc (z : Raw (unionBase P) M.A r) : Z :=
  match z with
  | .inl v => f v.val.1.1 (ThomFunctorSpec.mk _ _ _ v.val.1.2 v.val.2 v.property)
  | .inr _ => Z.point

theorem raw_pt (z : Raw (unionBase P) M.A r) (h : infinity (unionBase P) M.A r z) :
    rawDesc M P r f z = Z.point := by
  rcases z with ⟨⟨⟨i,x⟩,y⟩,k⟩ | _
  · exact (congrArg (f i) (q_pt (P := P i) (A := M.A) (r := r) (z := .inl ⟨(x,y),k⟩) h)).trans (f i).point_eq
  · rfl

theorem raw_cont : Continuous (show KSpace (Raw (unionBase P) M.A r) → Z from rawDesc M P r f) := by
  have cq : Continuous (q (unionBase P) M.A r) := continuous_quot_mk
  apply continuous_iff_continuousAt.mpr
  rintro (⟨⟨⟨i,x⟩,y⟩,k⟩ | u)
  · let s : Set (Raw (unionBase P) M.A r) :=
      {z | Sum.elim (fun v => v.val.1 ∈ (summand P i).s) (fun _ => False) z}
    have os : IsOpen s := isOpen_sum_iff.mpr
      ⟨(summand P i).clopen.2.preimage continuous_subtype_val.fst,isOpen_empty⟩
    refine (((f i).hom.continuous.comp (((summand P i).collapse M r).hom.continuous.comp
      cq)).continuousAt).congr ?_
    filter_upwards [(os.preimage ThomFunctor.forget).mem_nhds
      (show outK (.inl ⟨(⟨i,x⟩,y),k⟩ : Raw (unionBase P) M.A r) ∈ s from ⟨x,rfl⟩)] with z hz
    rcases z with ⟨⟨a,b⟩,c⟩|_
    · change a ∈ Set.range (injection P i).g at hz
      obtain ⟨t,rfl⟩ := hz
      exact congrArg (f i) ((summand P i).collapse_on M r t b c c)
    · exact False.elim hz
  · refine (continuousAt_const (y := Z.point)).congr ?_
    filter_upwards [(isOpen_range_inr.preimage ThomFunctor.forget).mem_nhds
      (show outK (.inr u : Raw (unionBase P) M.A r) ∈ Set.range Sum.inr from ⟨u,rfl⟩)] with z hz
    rcases z with z|z
    · obtain ⟨a,h⟩ := hz
      cases h
    · rfl

theorem level_bouquet : Bouquet (fun i => component M (injection P i) r) := by
  constructor
  · intro y
    rcases levelCases y with rfl|⟨⟨i,x⟩,z,h,rfl⟩
    · exact .inl rfl
    exact .inr ⟨i,ThomFunctorSpec.mk (P i) M.A r x z h,
      (componentActs M (injection P i) r x z h).choose_spec⟩
  · intro Z f
    let g : BasedMap (level (unionBase P) M.A r) Z :=
      ⟨⟨Quot.lift (rawDesc M P r f) (fun a b h =>
        (raw_pt M P r f a h.1).trans (raw_pt M P r f b h.2).symm),
        (show IsQuotientMap (q (unionBase P) M.A r) from isQuotientMap_quot_mk).continuous_iff.mpr (raw_cont M P r f)⟩,rfl⟩
    refine ⟨g,fun i x => ?_⟩
    rcases levelCases x with rfl|⟨a,b,h,rfl⟩
    · rw [BasedMap.point_eq,BasedMap.point_eq,BasedMap.point_eq]
    rw [(componentActs M (injection P i) r a b h).choose_spec]
    rfl

def strict_sum : IsColimit (Cofan.mk (M.obj (unionBase P)).E
    (fun i => M.map (injection P i))) := by
  apply bouquet_colimit
  intro n
  obtain ⟨k,hk⟩ : ∃ k, n = 2*k ∨ n = 2*k+1 := ⟨n/2,by omega⟩
  rcases hk with rfl|rfl
  · exact (level_bouquet M P k).transfer (fun i => ((M.obj (P i)).stages k).1)
      ((M.obj _).stages k).1 (fun i => (M.formula (injection P i) k).choose_spec.1)
  · exact (level_bouquet M P k).suspend.transfer (fun i => ((M.obj (P i)).stages k).2.1)
      ((M.obj _).stages k).2.1 (fun i => (M.formula (injection P i) k).choose_spec.2.1)


theorem joint {Z : H} (u v : M.T (unionBase P) ⟶ Z)
    (e : ∀ i, M.arrow (injection P i) ≫ u = M.arrow (injection P i) ≫ v) : u = v :=
  stable_sum _ (strict_sum M P) u v e

def piece (X : Base B) (i : ZerothHomotopy X.X) : Base B :=
  ⟨Components.fiber X i,⟨fun x => X.f x.val,X.f.continuous.comp continuous_subtype_val⟩⟩

theorem connected (X : Base B) (i : ZerothHomotopy X.X) :
    PathConnectedSpace (piece X i).X := by
  refine Quotient.inductionOn i ?_
  intro x
  change PathConnectedSpace (↥(ZerothHomotopy.mk ⁻¹' {ZerothHomotopy.mk x}))
  rw [ZerothHomotopy.preimage_singleton_eq_pathComponent,← isPathConnected_iff_pathConnectedSpace]
  exact isPathConnected_pathComponent

end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Union


namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan
open BottSpaceSpec ThomFunctorSpec UnitDescent
open scoped unitInterval
open private MappingPaths mappingPathsTarget mappingPathsSource
  mappingPathsSource_weakEquivalence mappingPathsTarget_liftHomotopy from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.HomologicalBarFiber
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {B : BU}

theorem Lifts.piece {P : Base B} (l : Lifts P) (i : ZerothHomotopy P.X) :
    Lifts (Union.piece P i) := by
  intro Z top g h e
  let u : C(Z,P.X) := ⟨fun z => (g z).val,continuous_subtype_val.comp g.continuous⟩
  obtain ⟨k,hk,eq⟩ := l Z u h e
  have stays (p : I × Z) : ZerothHomotopy.mk (k p) = i := by
    obtain ⟨t,z⟩ := p
    have a : Joined (k (t,z)) (k (0,z)) :=
      ((show Joined t (0 : I) from ⟨⟨⟨fun s => unitInterval.symm s * t,by fun_prop⟩,by simp,by simp⟩⟩)).map
        (show Continuous (fun s => k (s,z)) from k.continuous.comp
          (continuous_id.prodMk continuous_const))
    exact (ZerothHomotopy.sound a.somePath).trans
      ((congrArg ZerothHomotopy.mk (hk z)).trans (g z).property)
  exact ⟨⟨fun p => ⟨k p,stays p⟩,k.continuous.subtype_mk _⟩,fun z => Subtype.ext (hk z),eq⟩

theorem lifting_replacement (P : Base B) :
    ∃ (Q : Base B) (j : Over P Q), Lifts Q ∧ JointTopology.Homotopy.HPi.Spec.weakEquivalence j.g := by
  let : T2Space B.Space := B.tower.cw.hausdorff
  let f : TopCat.of P.X ⟶ TopCat.of B.Space := TopCat.ofHom P.f
  let Q : Base B := ⟨{p : P.X × C(I,B.Space) // p.2 0 = P.f p.1},(mappingPathsTarget f).hom⟩
  let j : Over P Q := ⟨(mappingPathsSource f).hom,fun _ => rfl⟩
  refine ⟨Q,j,?_,(Interchange.Glue.hp (mappingPathsSource f)).mpr
    (mappingPathsSource_weakEquivalence f)⟩
  intro Z top g h e
  exact mappingPathsTarget_liftHomotopy (Z := TopCat.of Z) f g h e

/-- Lift a contraction of the projected loop. The endpoints can move during
the lift, so both endpoint tracks are needed to join the original points. -/
theorem Lifts.fiber {Q : Base B} (l : Lifts Q) (c : PathConnectedSpace Q.X)
    (y : B.Space) : PathConnectedSpace {x : Q.X // Q.f x = y} := by
  let : SimplyConnectedSpace B.Space := Grassmann.connected.2.2 _ B.stages
  constructor
  · obtain ⟨x⟩ := c.nonempty
    let p := PathConnectedSpace.somePath (Q.f x) y
    obtain ⟨k,_,e⟩ := l Unit (.const _ x) (p.toContinuousMap.comp .fst)
      (fun _ => p.source.symm)
    exact ⟨⟨k (1,()),(e 1 ()).trans p.target⟩⟩
  intro a b
  let p := (c.joined a.val b.val).somePath
  let q : Path y y := ⟨Q.f.comp p.toContinuousMap,
    (congrArg Q.f p.source).trans a.property,(congrArg Q.f p.target).trans b.property⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic q (Path.refl y)
  obtain ⟨k,hk,e⟩ := l I p.toContinuousMap H.toHomotopy.toContinuousMap
    (fun s => (H.apply_zero s).symm)
  have last (s : I) : Q.f (k (1,s)) = y := (e 1 s).trans (H.apply_one s)
  let r : C(I,{x : Q.X // Q.f x = y}) :=
    ⟨fun s => ⟨k (1,s),last s⟩,(k.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have left : Joined a (r 0) := by
    have h (t : I) : Q.f (k (t,0)) = y := (e t 0).trans (Path.Homotopy.source H t)
    exact ⟨⟨⟨fun t => ⟨k (t,0),h t⟩,
      (k.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩,
      Subtype.ext ((hk 0).trans p.source),rfl⟩⟩
  have right : Joined b (r 1) := by
    have h (t : I) : Q.f (k (t,1)) = y := (e t 1).trans (Path.Homotopy.target H t)
    exact ⟨⟨⟨fun t => ⟨k (t,1),h t⟩,
      (k.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩,
      Subtype.ext ((hk 1).trans p.target),rfl⟩⟩
  exact left.trans ((show Joined (r 0) (r 1) from ⟨⟨r,rfl,rfl⟩⟩).trans right.symm)

theorem connectedDetection (M : Realization B) (w : M.Invariance)
    (b : ∀ P : Base B, M.T P ⟶ M.T P)
    (nat : ∀ {P Q : Base B} (u : Over P Q), M.arrow u ≫ b Q = b P ≫ M.arrow u)
    (test : ∀ Q, ConnectedTest Q → b Q = 𝟙 _) (P : Base B) : b P = 𝟙 _ := by
  obtain ⟨Q,j,l,hj⟩ := lifting_replacement P
  have := w j hj
  rw [← cancel_mono (M.arrow j),Category.id_comp,← nat]
  suffices h : b Q = 𝟙 _ by rw [h,Category.comp_id]
  have := w _ (Components.weak Q)
  rw [← cancel_epi (M.arrow (Components.projection Q)),nat,Category.comp_id]
  suffices h : b (Components.cover Q) = 𝟙 _ by rw [h,Category.id_comp]
  change b (Union.unionBase (Union.piece Q)) = 𝟙 _
  apply Union.joint M (Union.piece Q)
  intro i
  have c := Union.connected Q i
  have d := l.piece i
  rw [nat,test _ ⟨c,d,d.fiber c⟩,Category.id_comp,Category.comp_id]

end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan
