import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFiberSystem
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C4_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_4

noncomputable section
open CategoryTheory Opposite HomologicalComplex
open P202Specs.SingularChains P202Specs.UniversalCoefficientsHomology P202Specs.CohomologyPairs
universe u v w
namespace JointTopology.Homotopy.HFiberSystem
open HCG HReplacements HFiberWeak.Spec C4_2.Spec
open JointTopology.Homotopy.HFiberSystem.Spec
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {X Y B : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]

private theorem invariant (A : Type v) [AddCommGroup A] (n : ℕ)
    {f g : C(X,Y)} (h : f.Homotopic g) :
    (H A n).map (TopCat.ofHom f) = (H A n).map (TopCat.ofHom g) ∧
    (D A n).map (TopCat.ofHom f).op = (D A n).map (TopCat.ofHom g).op := by
  obtain ⟨h⟩ := h
  let L := (P202.PrismHomotopy.chainPrism ℤ ℤ (f := TopCat.ofHom f)
    (g := TopCat.ofHom g) h).symm
  exact ⟨((tensorFunctor ℤ A).mapHomotopy L).homologyMap_eq n,
    ((dualFunctor ℤ A).mapHomotopy L.op).homologyMap_eq n⟩

private theorem coordinates {V : B → ModuleCat.{w} ℤ}
    {t : ∀ {b c}, Path b c → (V b ⟶ V c)} (a : Action V t) : Coordinates V t := by
  have cancel : ∀ {b c} (h : Path b c), t h.symm ≫ t h = 𝟙 _ := by
    intro b c h
    rw [← a.comp, a.resp _ _ (show (h.symm.trans h).Homotopic (Path.refl c)
      from ⟨(Path.Homotopy.reflSymmTrans h).symm⟩), a.unit]
  refine ⟨a, ?_⟩
  intro b c d g h
  constructor
  · dsimp only
    rw [a.comp, Category.assoc, cancel, Category.comp_id]
  · intro l
    dsimp only
    rw [a.comp, ← Category.assoc, cancel, Category.id_comp]

theorem systems : systemsType.{u,v} := by
  intro E B _ _ p
  obtain ⟨T, ht, resp, unit, comp, _⟩ := C4_2.transport p
  refine ⟨@T, ht, ?_⟩
  intro A _ n
  constructor
  · apply coordinates
    constructor
    · intro b c g h e
      exact (invariant A n (resp g h e)).1
    · intro b
      exact (invariant A n (unit b)).1.trans ((H A n).map_id (TopCat.of (hofib p b)))
    · intro b c d g h
      exact (invariant A n (comp g h)).1.symm.trans
        ((H A n).map_comp (TopCat.ofHom (T g)) (TopCat.ofHom (T h)))
  · apply coordinates
    constructor
    · intro b c g h e
      exact (invariant A n (resp g.symm h.symm e.symm₂)).2
    · intro b
      exact (invariant A n (unit b)).2.trans ((D A n).map_id (op (TopCat.of (hofib p b))))
    · intro b c d g h
      rw [Path.trans_symm]
      exact (invariant A n (comp h.symm g.symm)).2.symm.trans
        ((D A n).map_comp (TopCat.ofHom (T g.symm)).op (TopCat.ofHom (T h.symm)).op)

theorem comparison : comparisonType.{u,v} := by
  intro E B _ _ _ _ p hp b
  obtain ⟨j,hj,hw⟩ := C4_2.replacement.2.2 p hp b
  exact ⟨j,hj,(C2_4.weakHomology j hw).2⟩

variable {E E' B' : Type u} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B']
  (p : C(E,B)) (q : C(E',B')) (f : C(E,E')) (k : C(B,B'))
  (e : ∀ x, q (f x) = k (p x))

private def onPaths (b : B) : C(hofib p b,hofib q (k b)) := by
  refine ⟨image p q f k e, C4_2.continuousFiber q ?_⟩
  unfold image
  apply C4_2.continuousPack
  · exact f.continuous.comp ((continuous_pathSource p).comp
      (continuous_subtype_val.comp continuous_forgetK))
  · exact k.continuous.comp (C4_2.fiberTrack p b)

private def onFiber (b : B) : C(Fiber p b,Fiber q (k b)) :=
  ⟨fun x => forgetK.symm ⟨f (forgetK x).val,
    (e _).trans (congrArg k (show p (forgetK x).val = b from (forgetK x).property))⟩,
    continuous_toK ((f.continuous.comp (continuous_subtype_val.comp
      continuous_forgetK)).subtype_mk _)⟩

private theorem square {b c : B} (g : Path b c) :
    (onPaths p q f k e c).comp (C4_2.transportMap p g) =
      (C4_2.transportMap q (g.map k.continuous)).comp (onPaths p q f k e b) := by
  apply ContinuousMap.ext
  intro x
  apply forgetK.injective
  apply Subtype.ext
  apply forgetK.injective
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply forgetK.injective
    apply ContinuousMap.ext
    intro t
    exact congrArg (fun w : Path (k (p (pathSource p (forgetK x).val))) (k c) => w t)
      ((track p x).map_trans g k.continuous)

private theorem constants (b : B) (j : C(Fiber p b,hofib p b))
    (i : C(Fiber q (k b),hofib q (k b))) (hj : Constant p b j)
    (hi : Constant q (k b) i) :
    (onPaths p q f k e b).comp j = i.comp (onFiber p q f k e b) := by
  apply ContinuousMap.ext
  intro x
  apply forgetK.injective
  apply Subtype.ext
  change (forgetK (image p q f k e (j x))).val =
    (forgetK (i (onFiber p q f k e b x))).val
  rw [hi]
  apply forgetK.injective
  apply Subtype.ext
  change (f (pathSource p (forgetK (j x)).val),
      forgetK.symm (k.comp (forgetK (forgetK (forgetK (j x)).val).val.2))) =
    (f (forgetK x).val, forgetK.symm (ContinuousMap.const _ (q (f (forgetK x).val))))
  rw [hj, e]
  rfl

theorem natural : naturalType.{u,v} := by
  intro E B E' B' _ _ _ _ p q f k e
  let F := onPaths p q f k e
  refine ⟨F, onFiber p q f k e, fun _ _ => rfl, fun _ _ => rfl,
    constants p q f k e, ?_⟩
  intro T U ht hu A _ n b c g
  have comm : ∀ {b c} (g : Path b c),
      TopCat.ofHom (T g) ≫ TopCat.ofHom (F c) =
        TopCat.ofHom (F b) ≫ TopCat.ofHom (U (g.map k.continuous)) := by
    intro b c g
    rw [show T g = C4_2.transportMap p g from ContinuousMap.ext (ht g),
      show U (g.map k.continuous) = C4_2.transportMap q (g.map k.continuous)
        from ContinuousMap.ext (hu _)]
    exact congrArg (fun a : C(hofib p b,hofib q (k c)) => TopCat.ofHom a)
      (square p q f k e g)
  constructor
  · rw [← Functor.map_comp, ← Functor.map_comp, comm]
  · rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (D A n).map (congrArg Quiver.Hom.op (comm g.symm))

end JointTopology.Homotopy.HFiberSystem
