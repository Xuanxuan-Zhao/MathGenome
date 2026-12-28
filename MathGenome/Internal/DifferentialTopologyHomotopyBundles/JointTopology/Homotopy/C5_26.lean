import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_26
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HElmendorf
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFixedRealize

open CategoryTheory CategoryTheory.Localization CategoryTheory.Functor
universe u
namespace JointTopology.Homotopy.Equivariant.Simplicial

/-- A pair of weak comparisons directed towards the identities gives
a pair of quasi-inverse functors after localization. -/
theorem localizeComparisons {C D : Type*} [Category* C] [Category* D]
    (W : MorphismProperty C) (V : MorphismProperty D) (P : C ⥤ D) (R : D ⥤ C)
    (hp : ∀ {X Y : C} (f : X ⟶ Y), W f → V (P.map f))
    (hr : ∀ {X Y : D} (f : X ⟶ Y), V f → W (R.map f))
    (s : P ⋙ R ⟶ 𝟭 C) (r : R ⋙ P ⟶ 𝟭 D)
    (hs : ∀ X, W (s.app X)) (ht : ∀ Y, V (r.app Y)) :
    Spec.inverseAfterLocalization W V P R := by
  have p : W.IsInvertedBy (P ⋙ V.Q) :=
    fun _ _ f hf => Localization.inverts V.Q V _ (hp f hf)
  have q : V.IsInvertedBy (R ⋙ W.Q) :=
    fun _ _ f hf => Localization.inverts W.Q W _ (hr f hf)
  have : IsIso (whiskerRight s W.Q) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun X => Localization.inverts W.Q W _ (hs X)
  have : IsIso (whiskerRight r V.Q) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun Y => Localization.inverts V.Q V _ (ht Y)
  refine ⟨Localization.equivalence W.Q W V.Q V (P ⋙ V.Q) (lift _ p W.Q)
    (R ⋙ W.Q) (lift _ q V.Q) ?_ ?_, ⟨fac _ p W.Q⟩, ⟨fac _ q V.Q⟩⟩
  · exact Functor.associator _ _ _ ≪≫ isoWhiskerLeft P (fac _ q V.Q) ≪≫
      (Functor.associator _ _ _).symm ≪≫ asIso (whiskerRight s W.Q) ≪≫ Functor.leftUnitor _
  · exact Functor.associator _ _ _ ≪≫ isoWhiskerLeft R (fac _ p W.Q) ≪≫
      (Functor.associator _ _ _).symm ≪≫ asIso (whiskerRight r V.Q) ≪≫ Functor.leftUnitor _

theorem simplicialElmendorf : Spec.simplicialElmendorf.{u} := by
  refine ⟨fixedRealization, ?_⟩
  intro G _ _
  obtain ⟨Q,q,_,_,r,s,hq,_,hr,hs,hmap⟩ := elmendorfComparison G
  refine ⟨Q,q,r,fun F => ⟨(hq F).1,(hq F).2,(hr F).2.2⟩, ?_⟩
  exact localizeComparisons _ _ (Phi G) (Q ⋙ L G) (fun _ h => h) hmap s r
    (fun X => (hs X).2.2) (fun F => (hr F).2.2)

end JointTopology.Homotopy.Equivariant.Simplicial
