import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayMovingOutputs
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayOutputDescent
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayActiveRestriction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayStrongTransitions
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayMixedTransport
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayOperations

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories Active SSet RimTransport MotMappingCore MotKan Invariance
variable {T U V X Y : SSet.{v}}

/-- A relative lift with the actual path specified on the subcomplex. -/
lemma liftWithPath [U.Quasicategory] [V.Quasicategory] {f : U ⟶ V}
    (hf : CategoricalEquivalence f) (S : T.Subcomplex)
    (a : S.toSSet ⟶ (core U).toSSet) (b : T ⟶ (core V).toSSet)
    (H : S.toSSet ⊗ Δ[1] ⟶ (core V).toSSet)
    (s : ι₀ ≫ H = a ≫ Core.induced f) (t : ι₁ ≫ H = S.ι ≫ b) :
    ∃ (d : T ⟶ (core U).toSSet) (L : T ⊗ Δ[1] ⟶ (core V).toSSet),
      S.ι ≫ d = a ∧ ι₀ ≫ L = d ≫ Core.induced f ∧ ι₁ ≫ L = b ∧
      (S.ι ▷ Δ[1]) ≫ L = H := by
  let h := curry ((β_ _ _).hom ≫ H)
  have e (i : Fin 2) : h ≫ evalAt _ 1 i =
      lift (𝟙 S.toSSet) (SSet.const (stdSimplex.const 1 i _)) ≫ H := by
    unfold h
    rw [← end_uncurry,uncurry_curry]
    rfl
  obtain ⟨d,K,da,kh,k₀,k₁⟩ := liftComparison hf S.ι a b h
    ((e 0).trans s) ((e 1).trans t)
  refine ⟨d,(β_ _ _).hom ≫ uncurry K,da,(end_uncurry K 0).trans k₀,
    (end_uncurry K 1).trans k₁,?_⟩
  rw [← Category.assoc,BraidedCategory.braiding_naturality_left,Category.assoc,
    ← uncurry_natural_left,kh]
  unfold h
  rw [uncurry_curry,← Category.assoc,SymmetricCategory.symmetry,Category.id_comp]

private def switchIntervals (T : SSet.{v}) :
    (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ (T ⊗ Δ[1]) ⊗ Δ[1] where
  app _ := ↾fun z => ((z.1.1,z.2),z.1.2)
  naturality := by intros; rfl

/-- Lift a comparison through a square of equivalences, prescribing
the base homotopy on the full parameter object and the entire square
on its subcomplex. The lift retains a comparison to the chosen endpoint. -/
theorem liftMovingComparison [U.Quasicategory] [V.Quasicategory]
    [X.Quasicategory] [Y.Quasicategory] {f : U ⟶ X} {g : V ⟶ Y}
    {q : (core U).toSSet ⟶ (core V).toSSet} {p : (core X).toSSet ⟶ (core Y).toSSet}
    (hf : CategoricalEquivalence f) (hg : CategoricalEquivalence g)
    (w : Core.induced f ≫ p = q ≫ Core.induced g)
    (S : T.Subcomplex) (Q : Comparison q S.toSSet) (b : T ⟶ (core V).toSSet)
    (e : Q.b = S.ι ≫ b) (C : Comparison p T)
    (L : T ⊗ Δ[1] ⟶ (core Y).toSSet)
    (l₀ : ι₀ ≫ L = b ≫ Core.induced g) (l₁ : ι₁ ≫ L = C.b)
    (R : Comparison p (S.toSSet ⊗ Δ[1])) (rb : R.b = (S.ι ▷ Δ[1]) ≫ L)
    (rd : ι₀ ≫ R.d = Q.d ≫ Core.induced f)
    (rk : (ι₀ ▷ Δ[1]) ≫ R.K = Q.K ≫ Core.induced g)
    (r₁ : R.restrict ι₁ = C.restrict S.ι) :
    ∃ (D : Comparison q T) (J : Comparison p (T ⊗ Δ[1])),
      D.b = b ∧ D.restrict S.ι = Q ∧ J.b = L ∧
      ι₀ ≫ J.d = D.d ≫ Core.induced f ∧
      (ι₀ ▷ Δ[1]) ≫ J.K = D.K ≫ Core.induced g ∧
      J.restrict ι₁ = C ∧ J.restrict (S.ι ▷ Δ[1]) = R := by
  obtain ⟨d,H,da,h₀,h₁,hr⟩ := liftWithPath hf S Q.d C.d R.d rd (congrArg Comparison.d r₁)
  let B := SSet.boundary.{v} 1
  let A := S.unionProd B
  let j := Subcomplex.unionProd.ι₁ S B
  let k := Subcomplex.unionProd.ι₂ S B
  let po := Subcomplex.unionProd.isPushout S B
  let sq := po.map (tensorRight Δ[1])
  let ends := interchange T ≫ both L (H ≫ p)
  let rim := switchIntervals S.toSSet ≫ R.K
  have edge : (S.ι ▷ (B : SSet)) ≫ both b (d ≫ q) = (S.toSSet ◁ B.ι) ≫ Q.K := by
    apply both_ext
    · exact (Q.startEq.trans e).symm
    · change S.ι ≫ d ≫ q = ι₁ ≫ Q.K
      rw [← Category.assoc,da,Q.endEq]
  have wall : ((S.ι ▷ (B : SSet)) ▷ Δ[1]) ≫ ends =
      ((S.toSSet ◁ B.ι) ▷ Δ[1]) ≫ rim := by
    apply sideExt
    · exact (R.startEq.trans rb).symm
    · change (S.ι ▷ Δ[1]) ≫ H ≫ p = ι₁ ≫ R.K
      rw [← Category.assoc,hr,R.endEq]
  let N := po.desc _ _ edge
  let Z := sq.desc _ _ wall
  have nj : j ≫ N = both b (d ≫ q) := po.inl_desc _ _ _
  have nk : k ≫ N = Q.K := po.inr_desc _ _ _
  have zj : (j ▷ Δ[1]) ≫ Z = ends := sq.inl_desc _ _ _
  have zk : (k ▷ Δ[1]) ≫ Z = rim := sq.inr_desc _ _ _
  have z₀ : ι₀ ≫ Z = N ≫ Core.induced g := by
    apply po.hom_ext
    · change j ≫ _ = j ≫ _
      rw [← ι₀_comp_assoc,zj,← Category.assoc j,nj]
      apply both_ext
      · exact l₀
      · change ι₀ ≫ H ≫ p = (d ≫ q) ≫ Core.induced g
        rw [← Category.assoc,h₀,Category.assoc,w,Category.assoc]
    · change k ≫ _ = k ≫ _
      rw [← ι₀_comp_assoc,zk,← Category.assoc k,nk]
      exact rk
  have z₁ : ι₁ ≫ Z = A.ι ≫ C.K := by
    apply po.hom_ext
    · change j ≫ _ = j ≫ _
      rw [← ι₁_comp_assoc,zj]
      apply both_ext
      · exact l₁.trans C.startEq.symm
      · change ι₁ ≫ H ≫ p = ι₁ ≫ C.K
        rw [← Category.assoc,h₁,C.endEq]
    · change k ≫ _ = k ≫ _
      rw [← ι₁_comp_assoc,zk]
      exact congrArg Comparison.K r₁
  obtain ⟨K,M,ka,m₀,m₁,mr⟩ := liftWithPath hg A N C.K Z z₀ z₁
  have ke : (T ◁ B.ι) ≫ K = both b (d ≫ q) := (congrArg (j ≫ ·) ka).trans nj
  have me : ((T ◁ B.ι) ▷ Δ[1]) ≫ M = ends :=
    (congrArg ((j ▷ Δ[1]) ≫ ·) mr).trans zj
  let D : Comparison q T := ⟨b,d,K,congrArg (ins T 0 ≫ ·) ke,congrArg (ins T 1 ≫ ·) ke⟩
  let J : Comparison p (T ⊗ Δ[1]) := ⟨L,H,switchIntervals T ≫ M,
    congrArg ((ins T 0 ▷ Δ[1]) ≫ ·) me,congrArg ((ins T 1 ▷ Δ[1]) ≫ ·) me⟩
  refine ⟨D,J,rfl,Comparison.ext e.symm da ((congrArg (k ≫ ·) ka).trans nk),
    rfl,h₀,m₀,Comparison.ext l₁ h₁ m₁,Comparison.ext rb.symm hr ?_⟩
  exact congrArg (switchIntervals S.toSSet ≫ ·) ((congrArg ((k ▷ Δ[1]) ≫ ·) mr).trans zk)

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories Active SSet RimTransport MotMappingCore Invariance Operations
variable {T A B D : SSet.{v}} {l : ℕ}

lemma entryCombine [D.Quasicategory] (C : Fin l → (T ⟶ space A D)) (o : Fin l) :
    Core.combine C ≫ postCore A (entry D l o) = C o := by
  ext m x
  apply Subtype.ext
  apply Function.LeftInverse.injective (@Core.encode_family A D m.unop)
  have h (y : (Mapping A (power D l)).obj m) :
      Core.family (((ihom A).map (entry D l o)).app m y) =
        Core.family y ≫ entry D l o := by
    rw [Core.family,← SSet.yonedaEquiv_symm_comp,uncurry_natural_right,Core.family,Category.assoc]
  change Core.family (((ihom A).map (entry D l o)).app m
    (Core.encode (collect fun i => Core.family ((C i).app m x).val))) = _
  rw [h,Core.family_encode]
  rfl

lemma splitCombined [D.Quasicategory] {a : A ⟶ B}
    (C : Fin l → Comparison (pull D a) T) (o : Fin l) :
    postComparison (combineComparisons C) (entry D l o) = C o :=
  Comparison.ext (entryCombine _ _) (entryCombine _ _) (entryCombine _ _)

lemma postRestrict {U F : SSet.{v}} {a : A ⟶ B}
    (C : Comparison (pull D a) T) (f : D ⟶ F) (i : U ⟶ T) :
    (postComparison C f).restrict i = postComparison (C.restrict i) f := rfl

lemma combineRestrict [D.Quasicategory] {U : SSet.{v}} {a : A ⟶ B}
    (C : Fin l → Comparison (pull D a) T) (i : U ⟶ T) :
    (combineComparisons C).restrict i = combineComparisons (fun o => (C o).restrict i) := rfl

lemma splitSegal (E : SymmetricMonoidal.{v}) [Quasicategory (value E.val 1)]
    {a : A ⟶ B} (C : Comparison (pull (value E.val l) a) T) (o : Fin l) :
    postComparison (postComparison C (segalMap E.val l)) (entry _ l o) =
      postComparison C (projection E.val l o) := by
  have h : combineComparisons (fun i => postComparison C (projection E.val l i)) =
      postComparison C (segalMap E.val l) :=
    Comparison.ext (combineProjections E C.b) (combineProjections E C.d) (combineProjections E C.K)
  rw [← h,splitCombined]

set_option maxHeartbeats 1000000 in
/-- Descent including a specified path to each projected comparison.
Neither the bases nor the homotopies on the rim need be stationary. -/
theorem outputPaths (a : A ⟶ B) (E : SymmetricMonoidal.{v}) (l : ℕ)
    (S : T.Subcomplex) (Q : Comparison (pull (value E.val l) a) S.toSSet)
    (b : T ⟶ space A (value E.val l)) (e : Q.b = S.ι ≫ b)
    (C : Fin l → Comparison (pull (value E.val 1) a) T)
    (L : Fin l → (T ⊗ Δ[1] ⟶ space A (value E.val 1)))
    (R : Fin l → Comparison (pull (value E.val 1) a) (S.toSSet ⊗ Δ[1]))
    (l₀ : ∀ o, ι₀ ≫ L o = b ≫ postCore A (projection E.val l o))
    (l₁ : ∀ o, ι₁ ≫ L o = (C o).b)
    (rb : ∀ o, (R o).b = (S.ι ▷ Δ[1]) ≫ L o)
    (r₀ : ∀ o, (R o).restrict ι₀ = postComparison Q (projection E.val l o))
    (r₁ : ∀ o, (R o).restrict ι₁ = (C o).restrict S.ι) :
    ∃ (D : Comparison (pull (value E.val l) a) T)
      (J : Fin l → Comparison (pull (value E.val 1) a) (T ⊗ Δ[1])),
      D.b = b ∧ D.restrict S.ι = Q ∧
      ∀ o, (J o).b = L o ∧ (J o).restrict ι₀ = postComparison D (projection E.val l o) ∧
        (J o).restrict ι₁ = C o ∧ (J o).restrict (S.ι ▷ Δ[1]) = R o := by
  have : (value E.val 1).Quasicategory := Transitions.valueQuasi E 1
  have : (value E.val l).Quasicategory := Transitions.valueQuasi E l
  have : (power (value E.val 1) l).Quasicategory := Core.powerQuasi _ _
  have : (Mapping A (value E.val l)).Quasicategory := exponentials.2 _ _
  have : (Mapping B (value E.val l)).Quasicategory := exponentials.2 _ _
  have : (Mapping A (power (value E.val 1) l)).Quasicategory := exponentials.2 _ _
  have : (Mapping B (power (value E.val 1) l)).Quasicategory := exponentials.2 _ _
  have s : ι₀ ≫ Core.combine L = b ≫ postCore A (segalMap E.val l) :=
    (Core.combine_pre L ι₀).trans ((congrArg Core.combine (funext l₀)).trans (combineProjections E b))
  have t : ι₁ ≫ Core.combine L = (combineComparisons C).b :=
    (Core.combine_pre L ι₁).trans (congrArg Core.combine (funext l₁))
  have start : (combineComparisons R).restrict ι₀ = postComparison Q (segalMap E.val l) := by
    rw [combineRestrict,funext r₀]
    exact Comparison.ext (combineProjections E Q.b) (combineProjections E Q.d)
      (combineProjections E Q.K)
  have stop : (combineComparisons R).restrict ι₁ = (combineComparisons C).restrict S.ι := by
    rw [combineRestrict,combineRestrict,funext r₁]
  have base : (combineComparisons R).b = (S.ι ▷ Δ[1]) ≫ Core.combine L := by
    rw [Core.combine_pre]
    exact congrArg Core.combine (funext rb)
  obtain ⟨D,J,db,dr,jb,jd,jk,je,jr⟩ :=
    liftMovingComparison (postCat (E.property l) B) (postCat (E.property l) A)
      (p := pull (power (value E.val 1) l) a) (postCore_pull a (segalMap E.val l))
      S Q b e (combineComparisons C) (Core.combine L) s t (combineComparisons R)
      base (congrArg Comparison.d start)
      (congrArg Comparison.K start) stop
  have js : J.restrict ι₀ = postComparison D (segalMap E.val l) := by
    refine Comparison.ext ?_ jd jk
    change ι₀ ≫ J.b = D.b ≫ postCore A (segalMap E.val l)
    rw [jb,db,s]
  refine ⟨D,fun o => postComparison J (entry _ l o),db,dr,fun o => ⟨?_,?_,?_,?_⟩⟩
  · change J.b ≫ postCore A (entry _ l o) = L o
    rw [jb,entryCombine]
  · rw [postRestrict,js,splitSegal]
  · rw [postRestrict,je,splitCombined]
  · rw [postRestrict,jr,splitCombined]

end GeoVolumeTwo.MotDay.Restriction.PanelStages
