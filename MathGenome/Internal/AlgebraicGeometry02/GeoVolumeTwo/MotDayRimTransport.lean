import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayRimTransport
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategoriesQuasi

open CategoryTheory MonoidalCategory SSet CategoryTheory.Limits
open scoped Simplicial
noncomputable section
universe v
namespace GeoVolumeTwo.MotDay.Restriction
open MotKan RimTransport
namespace RimTransport

private def swap (X : SSet.{v}) : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ (X ⊗ Δ[1]) ⊗ Δ[1] where
  app _ := ↾fun z => ((z.1.1,z.2),z.1.2)
  naturality := by intros; rfl

/-- Extend in the time direction relative to the union of the rim
and the two ends of the comparison interval. -/
private lemma extendSquare {T V : SSet.{v}} [V.KanComplex] (S : T.Subcomplex)
    (K : T ⊗ Δ[1] ⟶ V) (L N : T ⊗ Δ[1] ⟶ V)
    (J : (S.toSSet ⊗ Δ[1]) ⊗ Δ[1] ⟶ V)
    (s : ι₁ ≫ L = ι₀ ≫ K) (t : ι₁ ≫ N = ι₁ ≫ K)
    (a : ι₀ ≫ J = (S.ι ▷ Δ[1]) ≫ L)
    (b : ι₁ ≫ J = (S.ι ▷ Δ[1]) ≫ N)
    (e : (ι₁ ▷ Δ[1]) ≫ J = (S.ι ▷ Δ[1]) ≫ K) :
    ∃ M : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ V, ι₀ ≫ M = L ∧ ι₁ ≫ M = N ∧
      (ι₁ ▷ Δ[1]) ≫ M = K ∧ ((S.ι ▷ Δ[1]) ▷ Δ[1]) ≫ M = J := by
  let B := SSet.boundary.{v} 1
  let D := S.unionProd B
  let j := Subcomplex.unionProd.ι₁ S B
  let k := Subcomplex.unionProd.ι₂ S B
  let po := Subcomplex.unionProd.isPushout S B
  let sq := po.map (tensorRight Δ[1])
  let ends := interchange T ≫ both L N
  let rim := swap S.toSSet ≫ J
  have w : ((S.ι ▷ (B : SSet)) ▷ Δ[1]) ≫ ends =
      ((S.toSSet ◁ B.ι) ▷ Δ[1]) ≫ rim := by
    apply sideExt
    · exact a.symm
    · exact b.symm
  let z := sq.desc _ _ w
  have zj : (j ▷ Δ[1]) ≫ z = ends := sq.inl_desc _ _ w
  have zk : (k ▷ Δ[1]) ≫ z = rim := sq.inr_desc _ _ w
  have hz : ι₁ ≫ z = D.ι ≫ K := by
    apply po.hom_ext
    · change j ≫ _ = j ≫ _
      rw [← ι₁_comp_assoc,zj]
      exact both_ext s t
    · change k ≫ _ = k ≫ _
      rw [← ι₁_comp_assoc,zk]
      exact e
  obtain ⟨H,h,m,_⟩ := prism D (terminal.from V) 1 K z (terminal.from _)
    (by simp) (by simp) hz
  refine ⟨swap T ≫ H,?_,?_,h,?_⟩
  · change (ins T 0 ▷ Δ[1]) ≫ (j ▷ Δ[1]) ≫ (D.ι ▷ Δ[1]) ≫ H = L
    rw [m,zj]
    rfl
  · change (ins T 1 ▷ Δ[1]) ≫ (j ▷ Δ[1]) ≫ (D.ι ▷ Δ[1]) ≫ H = N
    rw [m,zj]
    rfl
  · change swap S.toSSet ≫ (k ▷ Δ[1]) ≫ (D.ι ▷ Δ[1]) ≫ H = J
    rw [m,zk]
    rfl
end RimTransport

theorem RimTransport : Expected.general.{v} := by
  intro U V _ _ p T S C R b₀ L l₀ l₁ J jb j₀ j₁
  have jd : ι₁ ≫ J.d = S.ι ≫ C.d := congrArg Comparison.d j₁
  have jk : (ι₁ ▷ Δ[1]) ≫ J.K = (S.ι ▷ Δ[1]) ≫ C.K := congrArg Comparison.K j₁
  obtain ⟨d,d₁,dr,_⟩ := prism S (terminal.from U) 1 C.d J.d (terminal.from _)
    (by simp) (by simp) jd
  change ι₁ ≫ d = C.d at d₁
  obtain ⟨K,s,t,k₁,kr⟩ := extendSquare S C.K L (d ≫ p) J.K
    (l₁.trans C.startEq.symm) (by rw [← Category.assoc,d₁,C.endEq])
    (J.startEq.trans jb) (by rw [J.endEq,← Category.assoc,dr]) jk
  let W : Comparison p (T ⊗ Δ[1]) := ⟨L,d,K,s,t⟩
  have wr : W.restrict (S.ι ▷ Δ[1]) = J := Comparison.ext jb.symm dr kr
  refine ⟨W,rfl,Comparison.ext l₁ d₁ k₁,wr,l₀,?_⟩
  exact (congrArg (fun M => Comparison.restrict M ι₀) wr).trans j₀

theorem RimTransport.active : RimTransport.Expected.active.{v} := by
  intro A B D _ a T
  have kan (X : SSet.{v}) : (Active.space X D).KanComplex := by
    have : (Mot.Mapping X D).Quasicategory := MotMappingCore.exponentials.2 X D
    exact MotCategoriesQuasi.coreKan (C := Mot.Mapping X D)
  have := kan A
  have := kan B
  exact RimTransport (Active.pull D a) (T := T)

end GeoVolumeTwo.MotDay.Restriction
