import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayPanelCorrection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotKan
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayRimTransport
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayStrongTransitions

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open SSet MotKan RimTransport CategoryTheory.Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
variable {U V T : SSet.{v}} {q : U ⟶ V}

lemma comparisonExtension [U.KanComplex] [V.KanComplex]
    (S : T.Subcomplex) (hs : anodyneExtensions S.ι)
    (R : Comparison q S.toSSet) (b : T ⟶ V) (h : R.b = S.ι ≫ b) :
    ∃ D : Comparison q T, D.b = b ∧ D.restrict S.ι = R := by
  have : HasLiftingProperty S.ι (terminal.from U) :=
    hs _ ((HomotopicalAlgebra.fibration_iff _).mp (inferInstanceAs U.KanComplex))
  have s : CommSq R.d S.ι (terminal.from U) (terminal.from T) := ⟨by simp⟩
  let B := SSet.boundary.{v} 1
  let po := Subcomplex.unionProd.isPushout S B
  have w : (S.ι ▷ (B : SSet)) ≫ both b (s.lift ≫ q) = (S.toSSet ◁ B.ι) ≫ R.K := by
    apply both_ext
    · exact (R.startEq.trans h).symm
    · change S.ι ≫ s.lift ≫ q = ι₁ ≫ R.K
      rw [← Category.assoc,s.fac_left,R.endEq]
  have : HasLiftingProperty (S.unionProd B).ι (terminal.from V) :=
    anodyneExtensions_unionProd_ι' S B hs _
      ((HomotopicalAlgebra.fibration_iff _).mp (inferInstanceAs V.KanComplex))
  have t : CommSq (po.desc _ _ w) (S.unionProd B).ι (terminal.from V)
      (terminal.from _) := ⟨by simp⟩
  have e : (T ◁ B.ι) ≫ t.lift = both b (s.lift ≫ q) := by
    change (Subcomplex.unionProd.ι₁ S B ≫ (S.unionProd B).ι) ≫ _ = _
    rw [Category.assoc,t.fac_left]
    exact po.inl_desc _ _ w
  refine ⟨⟨b,s.lift,t.lift,congrArg (ins T 0 ≫ ·) e,congrArg (ins T 1 ≫ ·) e⟩,
    rfl,Comparison.ext h.symm s.fac_left ?_⟩
  change (Subcomplex.unionProd.ι₂ S B ≫ (S.unionProd B).ι) ≫ t.lift = _
  rw [Category.assoc,t.fac_left]
  exact po.inr_desc _ _ w

lemma comparisonPath [U.KanComplex] [V.KanComplex]
    (S : T.Subcomplex) (hs : anodyneExtensions S.ι)
    (D C : Comparison q T) (L : T ⊗ Δ[1] ⟶ V)
    (l₀ : ι₀ ≫ L = D.b) (l₁ : ι₁ ≫ L = C.b)
    (R : Comparison q (S.toSSet ⊗ Δ[1])) (rs : R.b = (S.ι ▷ Δ[1]) ≫ L)
    (r₀ : R.restrict ι₀ = D.restrict S.ι) (r₁ : R.restrict ι₁ = C.restrict S.ι) :
    ∃ J : Comparison q (T ⊗ Δ[1]), J.b = L ∧ J.restrict ι₀ = D ∧ J.restrict ι₁ = C ∧
      J.restrict (S.ι ▷ Δ[1]) = R := by
  let B := SSet.boundary.{v} 1
  let A := S.unionProd B
  let j := Subcomplex.unionProd.ι₁ S B
  let k := Subcomplex.unionProd.ι₂ S B
  let po := Subcomplex.unionProd.isPushout S B
  let sq := po.map (tensorRight Δ[1])
  have wd : (S.ι ▷ (B : SSet)) ≫ both D.d C.d = (S.toSSet ◁ B.ι) ≫ R.d :=
    both_ext (congrArg Comparison.d r₀.symm) (congrArg Comparison.d r₁.symm)
  have wk : ((S.ι ▷ (B : SSet)) ▷ Δ[1]) ≫ interchange T ≫ both D.K C.K =
      ((S.toSSet ◁ B.ι) ▷ Δ[1]) ≫ R.K :=
    sideExt (congrArg Comparison.K r₀.symm) (congrArg Comparison.K r₁.symm)
  let d := po.desc _ _ wd
  let K := sq.desc _ _ wk
  have dj : j ≫ d = both D.d C.d := po.inl_desc _ _ wd
  have dk : k ≫ d = R.d := po.inr_desc _ _ wd
  have kj : (j ▷ Δ[1]) ≫ K = interchange T ≫ both D.K C.K := sq.inl_desc _ _ wk
  have kk : (k ▷ Δ[1]) ≫ K = R.K := sq.inr_desc _ _ wk
  have z : ι₀ ≫ K = A.ι ≫ L := by
    apply po.hom_ext
    · change j ≫ _ = j ≫ _
      rw [← ι₀_comp_assoc,kj]
      exact both_ext (D.startEq.trans l₀.symm) (C.startEq.trans l₁.symm)
    · change k ≫ _ = k ≫ _
      rw [← ι₀_comp_assoc,kk]
      exact R.startEq.trans rs
  have o : ι₁ ≫ K = d ≫ q := by
    apply po.hom_ext
    · change j ≫ _ = j ≫ _
      rw [← ι₁_comp_assoc,kj,← Category.assoc j,dj]
      exact both_ext D.endEq C.endEq
    · change k ≫ _ = k ≫ _
      rw [← ι₁_comp_assoc,kk,← Category.assoc,dk,R.endEq]
  let Q : Comparison q A.toSSet := ⟨_,d,K,z,o⟩
  obtain ⟨J,b,e⟩ := comparisonExtension A (anodyneExtensions_unionProd_ι' S B hs)
    Q L rfl
  have a₀ : Q.restrict (ins T 0 ≫ j) = D :=
    Comparison.ext l₀ (congrArg (ins T 0 ≫ ·) dj)
      (congrArg ((ins T 0 ▷ Δ[1]) ≫ ·) kj)
  have a₁ : Q.restrict (ins T 1 ≫ j) = C :=
    Comparison.ext l₁ (congrArg (ins T 1 ≫ ·) dj)
      (congrArg ((ins T 1 ▷ Δ[1]) ≫ ·) kj)
  have ak : Q.restrict k = R := Comparison.ext rs.symm dk kk
  rw [← e] at a₀ a₁ ak
  exact ⟨J,b,a₀,a₁,ak⟩

lemma relativeComparison [U.KanComplex] [V.KanComplex]
    (S : T.Subcomplex) (hs : anodyneExtensions S.ι)
    (D C : Comparison q T) (hb : D.b = C.b) (h : D.restrict S.ι = C.restrict S.ι) :
    ∃ J : Comparison q (T ⊗ Δ[1]), J.b = fst _ _ ≫ D.b ∧
      J.restrict ι₀ = D ∧ J.restrict ι₁ = C ∧
      J.restrict (S.ι ▷ Δ[1]) = D.restrict (fst _ _ ≫ S.ι) := by
  exact comparisonPath S hs D C (fst _ _ ≫ D.b) rfl hb (D.restrict (fst _ _ ≫ S.ι)) rfl rfl h

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open SSet MotKan RimTransport CategoryTheory.Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
variable {U V T X Y Z : SSet.{v}} {q : U ⟶ V}
  {a : Z ⟶ X} {b : Z ⟶ Y} {i : X ⟶ T} {j : Y ⟶ T}

lemma pasteComparison (po : IsPushout a b i j)
    (D : Comparison q X) (C : Comparison q Y) (e : D.restrict a = C.restrict b) :
    ∃ J : Comparison q T, J.restrict i = D ∧ J.restrict j = C := by
  let sq := po.map (tensorRight Δ[1])
  have h : (a ▷ Δ[1]) ≫ D.K = (b ▷ Δ[1]) ≫ C.K := congrArg Comparison.K e
  let K := sq.desc _ _ h
  have ki : (i ▷ Δ[1]) ≫ K = D.K := sq.inl_desc _ _ h
  have kj : (j ▷ Δ[1]) ≫ K = C.K := sq.inr_desc _ _ h
  have g : a ≫ D.d = b ≫ C.d := congrArg Comparison.d e
  let d := po.desc _ _ g
  have di : i ≫ d = D.d := po.inl_desc _ _ g
  have dj : j ≫ d = C.d := po.inr_desc _ _ g
  have t : ι₁ ≫ K = d ≫ q := by
    apply po.hom_ext
    · rw [← ι₁_comp_assoc,ki,← Category.assoc i,di,D.endEq]
    · rw [← ι₁_comp_assoc,kj,← Category.assoc j,dj,C.endEq]
  refine ⟨⟨_,d,K,rfl,t⟩,Comparison.ext ?_ di ki,Comparison.ext ?_ dj kj⟩
  · change i ≫ ι₀ ≫ K = D.b
    rw [← ι₀_comp_assoc,ki,D.startEq]
  · change j ≫ ι₀ ≫ K = C.b
    rw [← ι₀_comp_assoc,kj,C.startEq]

lemma comparisonJoint (po : IsPushout a b i j) {D C : Comparison q T}
    (l : D.restrict i = C.restrict i) (r : D.restrict j = C.restrict j) : D = C :=
  Comparison.ext (po.hom_ext (congrArg Comparison.b l) (congrArg Comparison.b r))
    (po.hom_ext (congrArg Comparison.d l) (congrArg Comparison.d r))
    ((po.map (tensorRight Δ[1])).hom_ext (congrArg Comparison.K l) (congrArg Comparison.K r))

theorem correction_iff [U.KanComplex] [V.KanComplex]
    {A B S : T.Subcomplex} (sq : Subcomplex.BicartSq (A ⊓ B) A B S)
    (ha : anodyneExtensions A.ι) (D : Comparison q T) (R : Comparison q S.toSSet)
    (e : D.restrict A.ι = R.restrict (Subcomplex.homOfLE sq.le₂₄)) :
    Correction A B S sq.le₃₄ D R ↔
      ∃ C : Comparison q T, C.b = D.b ∧ C.restrict S.ι = R := by
  let po := Subcomplex.BicartSq.isPushout sq
  let l := Subcomplex.homOfLE sq.le₂₄
  let r := Subcomplex.homOfLE sq.le₃₄
  constructor
  · rintro ⟨J,b,u,v,w⟩
    let N := D.restrict (fst A.toSSet Δ[1] ≫ A.ι)
    obtain ⟨M,s,t⟩ := pasteComparison (po.map (tensorRight Δ[1])) N J w.symm
    change M.restrict (l ▷ Δ[1]) = N at s
    change M.restrict (r ▷ Δ[1]) = J at t
    have mb : M.b = (S.ι ▷ Δ[1]) ≫ fst _ _ ≫ D.b := by
      apply (po.map (tensorRight Δ[1])).hom_ext
      · exact congrArg Comparison.b s
      · exact (congrArg Comparison.b t).trans b
    have m₀ : M.restrict ι₀ = R := by
      apply comparisonJoint po
      · exact (congrArg (fun H => Comparison.restrict H ι₀) s).trans e
      · exact (congrArg (fun H => Comparison.restrict H ι₀) t).trans u
    have m₁ : M.restrict ι₁ = D.restrict S.ι := by
      apply comparisonJoint po
      · exact congrArg (fun H => Comparison.restrict H ι₁) s
      · exact (congrArg (fun H => Comparison.restrict H ι₁) t).trans v
    obtain ⟨W,_,_,_,z,g⟩ := RimTransport q S D R D.b (fst _ _ ≫ D.b) rfl rfl M mb m₀ m₁
    exact ⟨_,z,g⟩
  · rintro ⟨C,h,g⟩
    have c : C.restrict A.ι = D.restrict A.ι :=
      (congrArg (fun H => Comparison.restrict H l) g).trans e.symm
    obtain ⟨J,b,u,v,w⟩ := relativeComparison A ha C D h c
    refine ⟨J.restrict (B.ι ▷ Δ[1]),?_,?_,?_,?_⟩
    · change (B.ι ▷ Δ[1]) ≫ J.b = _
      rw [b,h]
      rfl
    · exact (congrArg (fun H => Comparison.restrict H B.ι) u).trans
        (congrArg (fun H => Comparison.restrict H r) g)
    · exact congrArg (fun H => Comparison.restrict H B.ι) v
    · have x := congrArg (fun H => Comparison.restrict H
        (Subcomplex.homOfLE sq.le₁₂ ▷ Δ[1])) w
      exact x.trans (congrArg (fun H => Comparison.restrict H
        (fst (A ⊓ B).toSSet Δ[1] ≫ Subcomplex.homOfLE sq.le₁₂)) c)

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open SSet MotKan RimTransport CategoryTheory.Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
variable {T : SSet.{v}}

theorem contractAnodyne (S : T.Subcomplex) (x : T _⦋0⦌) (hx : x ∈ S.obj _)
    (G : T ⊗ Δ[1] ⟶ T) (g : S.toSSet ⊗ Δ[1] ⟶ S.toSSet)
    (h : g ≫ S.ι = (S.ι ▷ Δ[1]) ≫ G)
    (g₀ : ι₀ ≫ g = SSet.const (show S.toSSet _⦋0⦌ from ⟨x,hx⟩)) (g₁ : ι₁ ≫ g = 𝟙 _)
    (G₀ : ι₀ ≫ G = SSet.const x) (G₁ : ι₁ ≫ G = 𝟙 _) :
    anodyneExtensions S.ι := by
  intro E B p hp
  have := (HomotopicalAlgebra.fibration_iff _).mpr hp
  constructor
  intro a b sq
  let d := SSet.const (X := T) (a.app _ ⟨x,hx⟩)
  have hd : d ≫ p = ι₀ ≫ G ≫ b := by
    rw [← Category.assoc,G₀,const_comp]
    rw [const_comp]
    exact congrArg (fun t => SSet.const (X := T) t)
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) ⟨x,hx⟩)
  have ha : (g ≫ a) ≫ p = (S.ι ▷ Δ[1]) ≫ G ≫ b := by
    rw [Category.assoc,sq.w,← Category.assoc,h,Category.assoc]
  have he : ι₀ ≫ g ≫ a = S.ι ≫ d := by
    unfold d
    rw [← Category.assoc,g₀,const_comp,comp_const]
  obtain ⟨H,_,s,t⟩ := MotKan.prism S p 0 d (g ≫ a) (G ≫ b) hd ha he
  exact ⟨⟨ι₁ ≫ H,by rw [← ι₁_comp_assoc,s,← Category.assoc,g₁,Category.id_comp],
    by rw [Category.assoc,t,← Category.assoc,G₁,Category.id_comp]⟩⟩
end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories Active SSet RimTransport SlotRealization
open scoped SSet.modelCategoryQuillen
variable {F G E : SymmetricMonoidal.{v}} {r l : ℕ} {φ : Fin r → Option (Fin l)}
  {f : value F.val 1 ⟶ value G.val 1} {a : value F.val r ⟶ value G.val r}

/-- Switching the chosen filler does not require recomputing the base
homotopy or any data on faces that omit an index. -/
theorem replaceTrack {T : SSet.{v}} (S : T.Subcomplex) (hs : anodyneExtensions S.ι)
    {R : Rule.{u,v} (F := F) (G := G) E φ f a}
    {D C : Comparison (Active.pull (value E.val l) a) T}
    {L : T ⊗ Δ[1] ⟶ Active.space (value F.val r) (value E.val l)}
    (A : Track R D L) (b : C.b = D.b) (e : C.restrict S.ι = D.restrict S.ι) :
    ∃ B : Track R C L, B.C = A.C ∧ B.J.restrict (S.ι ▷ Δ[1]) =
      A.J.restrict (S.ι ▷ Δ[1]) := by
  have := Transitions.valueQuasi E l
  have kan (X : SSet.{v}) : (Active.space X (value E.val l)).KanComplex := by
    have : (Mapping X (value E.val l)).Quasicategory := MotMappingCore.exponentials.2 _ _
    exact MotCategoriesQuasi.coreKan (C := Mapping X (value E.val l))
  have := kan (value F.val r)
  have := kan (value G.val r)
  obtain ⟨J,h,u,v,w⟩ := comparisonPath S hs C (R.run A.C) L
    (by rw [← A.over]; exact (congrArg Comparison.b A.first).trans b.symm)
    ((congrArg (fun g => ι₁ ≫ g) A.over.symm).trans (congrArg Comparison.b A.second))
    (A.J.restrict (S.ι ▷ Δ[1])) (congrArg (fun g => (S.ι ▷ Δ[1]) ≫ g) A.over)
    ((congrArg (fun H => Comparison.restrict H S.ι) A.first).trans e.symm)
    (congrArg (fun H => Comparison.restrict H S.ι) A.second)
  exact ⟨⟨A.C,J,h,u,v⟩,rfl,w⟩

end GeoVolumeTwo.MotDay.Restriction.PanelStages
