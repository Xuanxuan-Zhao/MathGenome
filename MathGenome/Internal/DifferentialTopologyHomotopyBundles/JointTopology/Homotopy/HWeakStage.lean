import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HWeakStage
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HInfiniteSerre
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HBChange
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularChains

noncomputable section
open CategoryTheory HomologicalComplex P202Specs.SingularChains
universe u v w
namespace JointTopology.Homotopy.HWeakStage
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section
variable (B : Type v) [CommRing B] (M : Type w) [AddCommGroup M] [Module B M]
  {X Y : TopCat.{u}} (f : X ⟶ Y)

private abbrev forgetB := ModuleCat.restrictScalars (Int.castRingHom B)

-- Restriction of scalars leaves both the simplex generators and their
-- alternating face boundaries unchanged.
private def changeRing (X : TopCat.{u}) :
    complex ℤ M X ≅ ((forgetB B).mapHomologicalComplex _).obj (complex B M X) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (AddEquiv.refl (Simplex X n →₀ M)).toIntLinearEquiv.toModuleIso) (by
      intro i j hij
      obtain rfl : j+1 = i := hij
      apply ModuleCat.hom_ext
      apply Finsupp.lhom_ext
      intro s m
      change boundary B M X j (Finsupp.single s m) = boundary ℤ M X j (Finsupp.single s m)
      rw [P202.SingularChains.boundary_single, P202.SingularChains.boundary_single])

private theorem change_iff :
    QuasiIso (chainMap ℤ M f) ↔ QuasiIso (chainMap B M f) := by
  refine Iff.trans ?_ (quasiIso_map_iff_of_preservesHomology _ (forgetB B))
  exact quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (changeRing B M X)
    (changeRing B M Y) (by apply HomologicalComplex.Hom.ext; funext n; rfl))

private theorem all_iff :
    (∀ n : ℤ, IsIso ((P202Specs.SingularChains.homologyFunctor B M n).map f)) ↔
      QuasiIso (chainMap B M f) := by
  rw [← quasiIso_extendMap_iff _ (degreeEmbedding 0), quasiIso_iff]
  exact forall_congr' fun n => (quasiIsoAt_iff_isIso_homologyMap _ n).symm

private def changeHomology (X : TopCat.{u}) (q : ℕ) :
    (complex ℤ M X).homology q ≅ (forgetB B).obj ((complex B M X).homology q) :=
  homologyMapIso (changeRing B M X) q ≪≫
    ((complex B M X).sc q).mapHomologyIso (forgetB B)
end

open HInfiniteSerre HSerreH HFiberSystem.Spec HFiberWeak.Spec HReplacements.Spec
open P202Specs.UniversalCoefficientsHomology
open private tensorIso from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HInfiniteSerreBottom

section
variable (B : Type v) [CommRing B] {X Y : TopCat.{u}} (f : X ⟶ Y)

-- The Serre sequence uses integral chains tensored with B. Identify
-- its stalk with the underlying group of an actual B-module.
private def stalkIso (X : TopCat.{u}) (q : ℕ) :
    (H B q).obj X ≅ ModuleCat.of ℤ ((complex B B X).homology q) :=
  let e := homologyMapIso (tensorIso B X) q ≪≫ changeHomology B B X q
  (e.toLinearEquiv.toAddEquiv.toIntLinearEquiv :
    (H B q).obj X ≃ₗ[ℤ] ((complex B B X).homology q)).toModuleIso

private theorem fiberIso (h : Spec.equivalence B f) (q : ℕ) :
    IsIso ((H B q).map f) := by
  have hq := (change_iff B B f).mpr ((all_iff B B f).mp h)
  let t := ((tensorFunctor ℤ B).mapHomologicalComplex _).map (chainMap ℤ ℤ f)
  have ht : QuasiIso t := by
    refine quasiIso_of_arrow_mk_iso (chainMap ℤ B f) _ (Arrow.isoMk
      (tensorIso B X).symm (tensorIso B Y).symm ?_)
    change (tensorIso B X).inv ≫ t = chainMap ℤ B f ≫ (tensorIso B Y).inv
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact HomologicalComplex.Hom.ext (funext fun n =>
      ModuleCat.hom_ext (LinearMap.ext fun x => P202.SingularChains.tensorEquiv_natural ℤ B f n x))
  exact (quasiIsoAt_iff_isIso_homologyMap t q).mp ((quasiIso_iff t).mp ht q)

private theorem totalIso (h : ∀ n : ℕ, Function.Bijective
    (homologyMap ((K B).map f) (n : ℤ))) : Spec.equivalence B f := by
  apply (all_iff B B f).mpr
  apply (change_iff B B f).mp
  apply (quasiIso_iff _).mpr
  intro n
  apply (quasiIsoAt_extendMap_iff _ (degreeEmbedding 0) (j := n) (j' := (n : ℤ))
    (by change (0 : ℤ) + n = n; omega)).mp
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
    ((ConcreteCategory.isIso_iff_bijective _).mpr (h n))
end

open JointTopology.LocalSystems JointTopology.LocalHomology JointTopology.Compare
section
variable {R : Type} [CommRing R] (r : Rules.{u,v}) {X Y : TopCat.{u}} (M : ModuleCat.{max u v} R)

-- The local chains are relative to the empty subspace, so the
-- quotient map is invertible in every degree.
private def coord (X : TopCat.{u}) (n : ℕ) :
    RelativeChain (emptyPair X) (constant X M) n ≃ₗ[R] (Simplex X n →₀ M) :=
  (LinearEquiv.ofBijective (supported (emptyPair X) (constant X M) n).mkQ
    ⟨FiberEdge.quotInj (constant X M) n,FiberEdge.quotOnto (constant X M) n⟩).symm.trans
      (coordinates X M n)

private lemma coord_mk (X : TopCat.{u}) (n : ℕ) (x : Chain (constant X M) n) :
    coord M X n ((supported (emptyPair X) (constant X M) n).mkQ x) = coordinates X M n x := by
  unfold coord
  rw [LinearEquiv.trans_apply, LinearEquiv.ofBijective_symm_apply_apply]

private def constantIso (X : TopCat.{u}) :
    chains r (emptyPair X) (constant X M) ≅ complex R M X :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (coord M X n).toModuleIso) (by
    intro i j hij
    obtain rfl : j+1 = i := hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := (supported (emptyPair X) (constant X M) (j+1)).mkQ_surjective x
    simp only [chains, ChainComplex.of_d]
    change P202Specs.SingularChains.boundary R M X j
      (coord M X (j+1) ((supported (emptyPair X) (constant X M) _).mkQ z)) =
      coord M X j ((supported (emptyPair X) (constant X M) _).mkQ (LocalSystems.boundary (constant X M) j z))
    rw [coord_mk,coord_mk]
    exact ((constants M j).1 X).2.2.1 z |>.symm)

private theorem constantQuasi (b : C(X,Y)) (h : QuasiIso (chainMap R M (TopCat.ofHom b))) :
    QuasiIso (cov r (baseMap (B := X) (Y := Y) b) (constantMap (TopCat.ofHom b) (𝟙 M))) := by
  refine (quasiIso_iff_of_arrow_mk_iso _ (chainMap R M (TopCat.ofHom b))
    (Arrow.isoMk (constantIso r M X) (constantIso r M Y) ?_)).mpr h
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := (supported (emptyPair X) (constant X M) n).mkQ_surjective x
  change ((chainMap R M (TopCat.ofHom b)).f n).hom
    (coord M X n ((supported (emptyPair X) (constant X M) _).mkQ z)) =
    coord M Y n ((supported (emptyPair Y) (constant Y M) _).mkQ
      (LocalSystems.push (TopCat.ofHom b) (constantMap (TopCat.ofHom b) (𝟙 M)) n z))
  rw [coord_mk,coord_mk,((constants M n).2.2 (TopCat.ofHom b) (𝟙 M)).1]
  apply Finsupp.ext
  intro s
  simp
end

section
variable {X Y : TopCat.{u}} {L : System.{0,max u v} ℤ X} {N : System.{0,max u v} ℤ Y}
  (b : C(X,Y)) (a : L ⟶ pullback (TopCat.ofHom b) N)
  {M : ModuleCat.{max u v} ℤ}

private def trivialize [SimplyConnectedSpace Y] (y : Y) (e : N.obj ⟨y⟩ ≅ M) :
    N ⟶ constant Y M where
  app z := N.map (⟦PathConnectedSpace.somePath z.as y⟧ : z ⟶ ⟨y⟩) ≫ e.hom
  naturality := by
    intro z w p
    change N.map p ≫ N.map _ ≫ e.hom = _ ≫ 𝟙 M
    rw [Category.comp_id, ← Category.assoc, ← Functor.map_comp]
    congr 2
    exact Subsingleton.elim (α := Path.Homotopic.Quotient z.as y) _ _

private lemma allStalks [SimplyConnectedSpace X] (x : X)
    (h : IsIso (a.app ⟨x⟩)) (z : FundamentalGroupoid X) : IsIso (a.app z) := by
  let p : z ⟶ (⟨x⟩ : FundamentalGroupoid X) := ⟦PathConnectedSpace.somePath z.as x⟧
  have hi : IsIso (a.app z ≫ (pullback (TopCat.ofHom b) N).map p) := by
    rw [← a.naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((pullback (TopCat.ofHom b) N).map p)

private lemma covSquare (r : Rules.{u,v}) (s : L ⟶ constant X M) (t : N ⟶ constant Y M)
    (comm : ∀ z, a.app z ≫ t.app ⟨b z.as⟩ = s.app z) :
    cov r (𝟙 (emptyPair X)) (K := constant X M) (s ≫ (unitIso _).hom) ≫
      cov r (baseMap (B := X) (Y := Y) b) (constantMap (TopCat.ofHom b) (𝟙 M)) =
    cov r (baseMap (B := X) (Y := Y) b) a ≫
      cov r (𝟙 (emptyPair Y)) (K := constant Y M) (t ≫ (unitIso _).hom) := by
  let f := baseMap (B := X) (Y := Y) b
  let c := constantMap (TopCat.ofHom b) (𝟙 M)
  let i := 𝟙 (emptyPair X)
  let j := 𝟙 (emptyPair Y)
  let S := s ≫ (unitIso _).hom
  let T := t ≫ (unitIso _).hom
  have eq : S ≫ Functor.whiskerLeft (FundamentalGroupoid.map i.map.hom) c ≫
      (compIso i.map f.map (constant Y M)).hom =
      a ≫ Functor.whiskerLeft (FundamentalGroupoid.map f.map.hom) T ≫
      (compIso f.map j.map (constant Y M)).hom := by
    apply NatTrans.ext
    funext z
    change (s.app z ≫ 𝟙 M) ≫ 𝟙 M ≫ 𝟙 M = a.app z ≫ (t.app ⟨b z.as⟩ ≫ 𝟙 M) ≫ 𝟙 M
    exact ModuleCat.hom_ext (LinearMap.ext fun w => (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (comm z)) w).symm)
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  have left := (((r (emptyPair X) L n).2 (Q := emptyPair X) (B := constant X M) i).1 S).2
    (D := emptyPair Y) (E := constant Y M) f c z
  have right := (((r (emptyPair X) L n).2 (Q := emptyPair Y) (B := N) f).1 a).2
    (D := emptyPair Y) (E := constant Y M) j T z
  exact left.trans ((congrArg (fun k : L ⟶ pullback f.map (constant Y M) =>
    relativePush f (K := constant Y M) k n z) eq).trans right.symm)

-- Trivialize the target by transport to b x. Composing with the given
-- transformation trivializes the source compatibly, so the coefficient
-- map in the resulting constant systems is the identity.
private theorem localQuasi [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (r : Rules.{u,v}) (x : X) (h : IsIso (a.app ⟨x⟩))
    (e : N.obj ⟨b x⟩ ≅ M) (hq : QuasiIso (chainMap ℤ M (TopCat.ofHom b))) :
    QuasiIso (cov r (baseMap (B := X) (Y := Y) b) a) := by
  let t := trivialize (N := N) (b x) e
  let s : L ⟶ constant X M := a ≫ Functor.whiskerLeft (FundamentalGroupoid.map b) t
  have ht (z) : IsIso (t.app z) := by unfold t trivialize; dsimp; infer_instance
  have hs (z) : IsIso (s.app z) := by
    change IsIso (a.app z ≫ t.app ⟨b z.as⟩)
    have := allStalks b a x h z
    infer_instance
  have hS := LayerComparison.localIso (B := X) (L := L) (N := constant X M) r
    (s ≫ (unitIso _).hom) (fun z => by change IsIso (s.app z ≫ 𝟙 M); infer_instance)
  have hT := LayerComparison.localIso (B := Y) (L := N) (N := constant Y M) r
    (t ≫ (unitIso _).hom) (fun z => by change IsIso (t.app z ≫ 𝟙 M); infer_instance)
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (@asIso _ _ _ _ _ hS) (@asIso _ _ _ _ _ hT) (covSquare b a r s t (fun _ => rfl)))).mpr
      (constantQuasi r M b hq)
end

private theorem actualFiber {X Y : Fibration.{u}} (g : Square X Y)
    (x : X.B) (G G' : C(Fiber X.s x, Fiber Y.s (g.b x)))
    (h : ∀ z, (HCG.forgetK (G z)).val = g.e (HCG.forgetK z).val)
    (h' : ∀ z, (HCG.forgetK (G' z)).val = g.e (HCG.forgetK z).val) : G' = G :=
  ContinuousMap.ext fun z => HCG.forgetK.injective (Subtype.ext ((h' z).trans (h z).symm))

private theorem pageTwo {B : Type v} [CommRing B] {X Y : Fibration.{u}}
    [SimplyConnectedSpace X.B] [SimplyConnectedSpace Y.B] (g : Square X Y)
    (hb : Spec.equivalence B (TopCat.ofHom g.b))
    (x : X.B) (G : C(Fiber X.s x, Fiber Y.s (g.b x)))
    (hg : ∀ z, (HCG.forgetK (G z)).val = g.e (HCG.forgetK z).val)
    (hf : Spec.equivalence B (TopCat.ofHom G))
    {r : Rules.{u,v}} (S : Sequence B X r) (U : Sequence B Y r)
    (f : PageMap S.pages U.pages) (hn : Natural S U g f) (p q : ℕ) :
    Function.Bijective (f.f 2 p ((p : ℤ)+q)) := by
  obtain ⟨F,a,hF,ha,hmap⟩ := hn.2.2 q
  have hi : IsIso (a.app ⟨x⟩) := by
    rw [ha]
    apply LayerComparison.stalkMapIso B q g x _ (F x) (hF x)
    intro G' hg'
    rw [actualFiber g x G G' hg hg']
    exact fiberIso B _ hf q
  let Z := TopCat.of (hofib Y.s (g.b x))
  let M := (complex B B Z).homology q
  have hM : QuasiIso (chainMap ℤ M (TopCat.ofHom g.b)) := by
    apply (change_iff B M _).mpr
    apply (all_iff B M _).mp
    exact fun n => ((HBChange.comparison B _ hb).2 M n).2
  have hq := localQuasi (X := X.B) (Y := Y.B) (L := system (S.act q))
    (N := system (U.act q)) (M := ModuleCat.of ℤ M) g.b a r x hi (stalkIso B Z q) hM
  have hb' := (ConcreteCategory.isIso_iff_bijective _).mp
    ((quasiIsoAt_iff_isIso_homologyMap _ p).mp ((quasiIso_iff _).mp hq p))
  constructor
  · intro z w he
    apply (S.second p q).injective
    apply hb'.1
    rw [← hmap,← hmap,he]
  · intro w
    obtain ⟨y,hy⟩ := hb'.2 (U.second p q w)
    obtain ⟨z,rfl⟩ := (S.second p q).surjective y
    exact ⟨z,(U.second p q).injective ((hmap p z).trans hy)⟩

/-- TOP-04, lines 8874–8885. The arbitrary-base comparison passes
the page-two isomorphisms through the finite filtration in each degree. -/
theorem comparison : Spec.comparison.{u,v} := by
  intro B _ X Y g hX hY hb x G hg hf
  obtain ⟨r,h⟩ := infiniteSerre.{u,v}
  obtain ⟨D,f,_,nat⟩ := h B
  obtain ⟨_,hn,cmp⟩ := nat g
  exact totalIso B (TopCat.ofHom g.e) (cmp (pageTwo g hb x G hg hf (D X) (D Y) (f g) hn))

end JointTopology.Homotopy.HWeakStage
