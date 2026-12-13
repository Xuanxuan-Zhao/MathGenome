import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayOutputDescent
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayOperations
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayMixedTransport
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayStrongTransitions
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayActiveRestriction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayRimTransport

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe v

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories Active SSet RimTransport
open MotMappingCore MotKan Invariance
variable {T U V X Y : SSet.{v}}

/-- Lift a map along an equivalence on cores, with comparison constant
on the prescribed subcomplex. -/
lemma liftCore [U.Quasicategory] [V.Quasicategory] {f : U ⟶ V}
    (hf : CategoricalEquivalence f) (S : T.Subcomplex) (a : S.toSSet ⟶ (core U).toSSet)
    (b : T ⟶ (core V).toSSet) (e : S.ι ≫ b = a ≫ Core.induced f) :
    ∃ (d : T ⟶ (core U).toSSet) (K : T ⊗ Δ[1] ⟶ (core V).toSSet),
      S.ι ≫ d = a ∧ ι₀ ≫ K = d ≫ Core.induced f ∧ ι₁ ≫ K = b ∧
      (S.ι ▷ Δ[1]) ≫ K = fst _ _ ≫ S.ι ≫ b := by
  let H := curry (snd (Δ[1] : SSet.{v}) S.toSSet ≫ a ≫ Core.induced f)
  have z (i : Fin 2) : H ≫ evalAt _ 1 i = a ≫ Core.induced f := by
    unfold H
    rw [← end_uncurry,uncurry_curry]
    rfl
  obtain ⟨d,L,da,lh,l₀,l₁⟩ := liftComparison hf S.ι a b H (z 0) ((z 1).trans e.symm)
  refine ⟨d,(β_ T Δ[1]).hom ≫ uncurry L,da,(end_uncurry L 0).trans l₀,
    (end_uncurry L 1).trans l₁,?_⟩
  rw [← Category.assoc,BraidedCategory.braiding_naturality_left,Category.assoc,
    ← uncurry_natural_left,lh]
  unfold H
  rw [uncurry_curry,e]
  rfl

/-- Reflect a relative comparison problem along a strictly commuting
square of equivalences. Both ends of the wall are fixed in the lift. -/
theorem reflectComparison [U.Quasicategory] [V.Quasicategory]
    [X.Quasicategory] [Y.Quasicategory] {f : U ⟶ X} {g : V ⟶ Y}
    {q : (core U).toSSet ⟶ (core V).toSSet} {p : (core X).toSSet ⟶ (core Y).toSSet}
    (hf : CategoricalEquivalence f) (hg : CategoricalEquivalence g)
    (w : Core.induced f ≫ p = q ≫ Core.induced g)
    (S : T.Subcomplex) (Q : Comparison q S.toSSet) (b : T ⟶ (core V).toSSet)
    (e : Q.b = S.ι ≫ b) (C : Comparison p T) (cb : C.b = b ≫ Core.induced g)
    (cd : S.ι ≫ C.d = Q.d ≫ Core.induced f)
    (ck : (S.ι ▷ Δ[1]) ≫ C.K = Q.K ≫ Core.induced g) :
    Solvable S Q b := by
  have : (core Y).toSSet.KanComplex := coreKan
  obtain ⟨d,L,da,l₀,l₁,ls⟩ := liftCore hf S Q.d C.d cd
  obtain ⟨M,m₀,m₁,ms⟩ := Relative.changeTarget S C.K (L ≫ p)
    (by rw [← Category.assoc,l₁,C.endEq])
    (by rw [← Category.assoc,ls,C.endEq,Category.assoc,Category.assoc])
  let B := SSet.boundary.{v} 1
  let po := Subcomplex.unionProd.isPushout S B
  have u : (S.ι ▷ (B : SSet)) ≫ both b (d ≫ q) = (S.toSSet ◁ B.ι) ≫ Q.K := by
    apply both_ext
    · exact (Q.startEq.trans e).symm
    · change S.ι ≫ d ≫ q = ι₁ ≫ Q.K
      rw [← Category.assoc,da,Q.endEq]
  let A := S.unionProd B
  let j := Subcomplex.unionProd.ι₁ S B
  let k := Subcomplex.unionProd.ι₂ S B
  let N := po.desc _ _ u
  have nj : j ≫ N = both b (d ≫ q) := po.inl_desc _ _ u
  have nk : k ≫ N = Q.K := po.inr_desc _ _ u
  have h : A.ι ≫ M = N ≫ Core.induced g := by
    apply po.hom_ext
    · change j ≫ _ = j ≫ _
      rw [← Category.assoc j N,nj]
      apply both_ext
      · exact m₀.trans (C.startEq.trans cb)
      · change ι₁ ≫ M = (d ≫ q) ≫ Core.induced g
        rw [m₁,← Category.assoc,l₀,Category.assoc,w,Category.assoc]
    · change k ≫ _ = k ≫ _
      rw [← Category.assoc k N,nk]
      exact ms.trans ck
  obtain ⟨K,_,a,_⟩ := liftCore hg A N M h
  have t : (T ◁ B.ι) ≫ K = both b (d ≫ q) :=
    (congrArg (j ≫ ·) a).trans nj
  exact ⟨⟨b,d,K,congrArg (ins T 0 ≫ ·) t,congrArg (ins T 1 ≫ ·) t⟩,rfl,
    Comparison.ext e.symm da ((congrArg (k ≫ ·) a).trans nk)⟩


open Operations
variable {A B D : SSet.{v}} {l : ℕ}

lemma combinePull [D.Quasicategory] (a : A ⟶ B) (f : Fin l → (T ⟶ space B D)) :
    Core.combine f ≫ pull (power D l) a = Core.combine (fun i => f i ≫ pull D a) := by
  ext m x
  apply Subtype.ext
  apply Function.LeftInverse.injective (@Core.encode_family A (power D l) m.unop)
  change Core.family (((MonoidalClosed.pre a).app (power D l)).app m
    (Core.encode (collect fun i => Core.family ((f i).app m x).val))) =
    Core.family (Core.encode (collect fun i => Core.family
      (((MonoidalClosed.pre a).app D).app m ((f i).app m x).val)))
  rw [Core.family_pre,Core.family_encode,Core.family_encode]
  change collect (fun i => (_ ◁ a) ≫ Core.family ((f i).app m x).val) = _
  apply congrArg collect
  funext i
  rw [Core.family_pre]

lemma combineProjections (E : SymmetricMonoidal.{v}) [Quasicategory (value E.val 1)]
    (b : T ⟶ space A (value E.val l)) :
    Core.combine (fun i => b ≫ postCore A (projection E.val l i)) =
      b ≫ postCore A (segalMap E.val l) := by
  ext m x
  apply Subtype.ext
  apply Function.LeftInverse.injective (@Core.encode_family A (power (value E.val 1) l) m.unop)
  have h {Z : SSet.{v}} (p : value E.val l ⟶ Z) :
      Core.family (((ihom A).map p).app m (b.app m x).val) =
        Core.family (b.app m x).val ≫ p := by
    rw [Core.family,← SSet.yonedaEquiv_symm_comp,uncurry_natural_right,Core.family,Category.assoc]
  change Core.family (Core.encode (collect fun i => Core.family
    (((ihom A).map (projection E.val l i)).app m (b.app m x).val))) =
      Core.family (((ihom A).map (segalMap E.val l)).app m (b.app m x).val)
  rw [Core.family_encode,h]
  exact (congrArg collect (funext fun i => h (projection E.val l i))).trans rfl

def combineComparisons [D.Quasicategory] {a : A ⟶ B}
    (C : Fin l → Comparison (pull D a) T) : Comparison (pull (power D l) a) T where
  b := Core.combine fun i => (C i).b
  d := Core.combine fun i => (C i).d
  K := Core.combine fun i => (C i).K
  startEq := by
    rw [Core.combine_pre]
    exact congrArg Core.combine (funext fun i => (C i).startEq)
  endEq := by
    rw [Core.combine_pre,combinePull]
    exact congrArg Core.combine (funext fun i => (C i).endEq)

/-- A comparison extends relative to the given subcomplex exactly when
each inert output does, with the input diagram unchanged. -/
theorem outputDescent (a : A ⟶ B) (E : SymmetricMonoidal.{v}) (l : ℕ)
    (S : T.Subcomplex) (Q : Comparison (pull (value E.val l) a) S.toSSet)
    (b : T ⟶ space A (value E.val l)) (e : Q.b = S.ι ≫ b) :
    Solvable S Q b ↔ ∀ o : Fin l, Solvable S (postComparison Q (projection E.val l o))
      (b ≫ postCore A (projection E.val l o)) := by
  constructor
  · rintro ⟨C,rfl,rfl⟩ i
    exact ⟨postComparison C (projection E.val l i),rfl,rfl⟩
  intro h
  have : (value E.val 1).Quasicategory := Transitions.valueQuasi E 1
  have : (value E.val l).Quasicategory := Transitions.valueQuasi E l
  have : (power (value E.val 1) l).Quasicategory := Core.powerQuasi _ _
  have : (Mapping A (value E.val l)).Quasicategory := exponentials.2 _ _
  have : (Mapping B (value E.val l)).Quasicategory := exponentials.2 _ _
  have : (Mapping A (power (value E.val 1) l)).Quasicategory := exponentials.2 _ _
  have : (Mapping B (power (value E.val 1) l)).Quasicategory := exponentials.2 _ _
  choose C cb cr using h
  refine reflectComparison (postCat (E.property l) B) (postCat (E.property l) A)
    (p := pull (power (value E.val 1) l) a) (postCore_pull a (segalMap E.val l))
    S Q b e (combineComparisons C) ?_ ?_ ?_
  · exact (congrArg Core.combine (funext cb)).trans (combineProjections E b)
  · exact (congrArg Core.combine (funext fun i => congrArg Comparison.d (cr i))).trans
      (combineProjections E Q.d)
  · exact (congrArg Core.combine (funext fun i => congrArg Comparison.K (cr i))).trans
      (combineProjections E Q.K)

end GeoVolumeTwo.MotDay.Restriction.PanelStages
