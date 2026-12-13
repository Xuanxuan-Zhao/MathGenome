import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSmashTerminal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingPointwise
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingEnriched
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowModification
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotSmashTerminal
open Mot Mot.Motivic MotSite MotMappingCore Pointwise Comparison
open SSet SSet.HomotopyCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open private projective_id from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowModification

/-- The identity on Spec k has a projective factorization. Transport its terminal property
through the full skeleton inclusion. -/
lemma sitePoint (k : Type u) [Field k] :
    ∃ t : Site k, ∀ a : Site k, Nonempty (a ⟶ t) ∧ Subsingleton (a ⟶ t) := by
  let S := Spec (CommRingCat.of k)
  let D : SchemeOverRing k := Over.mk (𝟙 S)
  obtain ⟨n,i,hi,w⟩ := projective_id (CommRingCat.of k)
  let T : Sm k := ⟨D, by
    refine ⟨?_,?_,?_,n,Over.homMk i w, ?_⟩
    · change Smooth (𝟙 S); infer_instance
    · change LocallyOfFiniteType (𝟙 S); infer_instance
    · change QuasiCompact (𝟙 S); infer_instance
    · change IsImmersion i; infer_instance⟩
  let t := toSkeleton T
  let e : obj t ≅ D := (smProperty k).ι.mapIso (fromSkeletonToSkeletonIso T)
  refine ⟨t,fun a => ⟨⟨(forgetSite k).preimage (Over.homMk (obj a).hom (Category.comp_id _) ≫ e.inv)⟩,⟨?_⟩⟩⟩
  intro f g
  apply (forgetSite k).map_injective
  apply (cancel_mono e.hom).mp
  suffices ∀ x y : obj a ⟶ D, x = y from this _ _
  intro x y
  apply Over.OverMorphism.ext
  simpa [D] using (Over.w x).trans (Over.w y).symm

open Mot.MappingUniversal Mot.MappingCore
section
variable {D : Type u} [Category.{v} D] {T : SSet.{max u v}} {t : D}

lemma nerveExt {F G : T ⟶ nerve D}
    (h₀ : ∀ z : Vertex T, F.app _ z = G.app _ z)
    (h₁ : ∀ z : T _⦋1⦌, F.app _ z = G.app _ z) : F = G := by
  ext n z
  have hv (i : Fin (n.unop.len+1)) :
      (F.app n z).obj i = (G.app n z).obj i := by
    have h := h₀ (T.map (SimplexCategory.const ⦋0⦌ n.unop i).op z)
    rw [NatTrans.naturality_apply,NatTrans.naturality_apply] at h
    exact congrArg nerveEquiv h
  apply ComposableArrows.ext hv
  intro i hi
  let f := SimplexCategory.mkOfLe (n := n.unop.len) ⟨i,by omega⟩ ⟨i+1,by omega⟩ (by exact Nat.le_succ _)
  have h := h₁ (T.map f.op z)
  rw [NatTrans.naturality_apply,NatTrans.naturality_apply] at h
  have aux (a b : ComposableArrows D 1) (e : a = b)
      (l : a.obj 0 = b.obj 0) (r : a.obj 1 = b.obj 1) :
      a.map' 0 1 = eqToHom l ≫ b.map' 0 1 ≫ eqToHom r.symm := by subst b; simp
  exact aux _ _ h (hv _) (hv _)

/-- On a prism edge ending at time zero both maps agree by the source condition. At time one
the target is terminal, so the edge is forced. -/
lemma uniqueFamily (ht : ∀ a : D, Subsingleton (a ⟶ t)) {x : Vertex (nerve D)}
    (a b : T ⟶ mappingSpace x (nerveEquiv.symm t)) : a = b := by
  apply mapExt
  apply uncurry_injective
  let F := uncurry (a ≫ forgetEndpoints _ _)
  let G := uncurry (b ≫ forgetEndpoints _ _)
  have same (i : Fin 2) : atEnd i T ≫ F = atEnd i T ≫ G := by
    unfold F G
    rw [end_uncurry,end_uncurry]
    fin_cases i
    · exact (mem a).1.trans (mem b).1.symm
    · exact (mem a).2.trans (mem b).2.symm
  have he (n : ℕ) (z : T _⦋n⦌) (i : Fin 2) :
      F.app _ (stdSimplex.const 1 i _,z) = G.app _ (stdSimplex.const 1 i _,z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (same i) _) z
  have hv (z : Vertex (Δ[1] ⊗ T)) : F.app _ z = G.app _ z := by
    obtain ⟨p,z⟩ := z
    have e : p = stdSimplex.const 1 (stdSimplex.asOrderHom p 0) _ := by
      apply stdSimplex.ext
      intro i
      rw [Fin.eq_zero i]; rfl
    rw [e]; exact he _ _ _
  apply nerveExt hv
  rintro ⟨p,z⟩
  by_cases e : stdSimplex.asOrderHom p 1 = 0
  · have ep : p = stdSimplex.const 1 0 _ := by
      apply stdSimplex.ext
      intro i
      exact Fin.le_zero_iff.mp (((stdSimplex.asOrderHom p).monotone (Fin.le_last i)).trans_eq e)
    rw [ep]; exact he _ _ _
  have ep : stdSimplex.asOrderHom p 1 = 1 := (by decide : ∀ a : Fin 2, a ≠ 0 → a = 1) _ e
  let v := (Δ[1] ⊗ T).δ 0 (p,z)
  have vt : F.app _ v = nerveEquiv.symm t := by
    have ev : v = (stdSimplex.const 1 1 _,T.δ 0 z) := by
      refine Prod.ext ?_ rfl
      apply stdSimplex.ext
      intro i
      rw [Fin.eq_zero i]; exact ep
    rw [ev]
    have h : atEnd 1 T ≫ F = SSet.const (nerveEquiv.symm t) :=
      (end_uncurry _ _).trans (mem a).2
    have k := ConcreteCategory.congr_hom (NatTrans.congr_app h _) (T.δ 0 z)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at k
    exact k.trans (by simp)
  have hs : Subsingleton (nerveEquiv (F.app _ ((Δ[1] ⊗ T).δ 1 (p,z))) ⟶ nerveEquiv (F.app _ v)) := by
    rw [vt,Equiv.apply_symm_apply]; apply ht
  let l : Edge (F.app _ ((Δ[1] ⊗ T).δ 1 (p,z))) (F.app _ v) :=
    ⟨F.app _ (p,z), (NatTrans.naturality_apply F _ _).symm, (NatTrans.naturality_apply F _ _).symm⟩
  let r : Edge (F.app _ ((Δ[1] ⊗ T).δ 1 (p,z))) (F.app _ v) :=
    ⟨G.app _ (p,z), (NatTrans.naturality_apply G _ _).symm.trans (hv _).symm,
      (NatTrans.naturality_apply G _ _).symm.trans (hv _).symm⟩
  exact congrArg Edge.edge (nerve.homEquiv.injective (Subsingleton.elim (nerve.homEquiv l) (nerve.homEquiv r)))

lemma familyOfEdge {C : SSet.{u}} {x y : Vertex C} (e : Edge x y) :
    ∃ a : 𝟙_ SSet ⟶ Mapping Δ[1] C,
      a ≫ src C = SSet.const x ∧ a ≫ tgt C = SSet.const y ∧
      SSet.yonedaEquiv ((ρ_ _).inv ≫ uncurry a) = e.edge := by
  let a := curry ((ρ_ _).hom ≫ SSet.yonedaEquiv.symm e.edge)
  refine ⟨a,?_,?_,?_⟩ <;> unfold a
  · rw [src,← end_uncurry,uncurry_curry,← Category.assoc]
    change SSet.const (stdSimplex.const 1 0 _) ≫ SSet.yonedaEquiv.symm e.edge = _
    have h := stdSimplex.δ_comp_yonedaEquiv_symm e.edge (i := 1)
    rw [stdSimplex.δ_one_eq_const, e.src_eq, yonedaEquiv_symm_zero] at h
    have w := congrArg (stdSimplex.isTerminalObj₀.from (𝟙_ SSet) ≫ ·) h
    rw [← Category.assoc,comp_const,comp_const] at w
    exact w
  · rw [tgt,← end_uncurry,uncurry_curry,← Category.assoc]
    change SSet.const (stdSimplex.const 1 1 _) ≫ SSet.yonedaEquiv.symm e.edge = _
    have h := stdSimplex.δ_comp_yonedaEquiv_symm e.edge (i := 0)
    rw [stdSimplex.δ_zero_eq_const, e.tgt_eq, yonedaEquiv_symm_zero] at h
    have w := congrArg (stdSimplex.isTerminalObj₀.from (𝟙_ SSet) ≫ ·) h
    rw [← Category.assoc,comp_const,comp_const] at w
    exact w
  · rw [uncurry_curry,Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]

lemma nerveContract (ht : ∀ a : D, Nonempty (a ⟶ t) ∧ Subsingleton (a ⟶ t))
    (x : Vertex (nerve D)) : Contractible (mappingSpace x (nerveEquiv.symm t)) := by
  obtain ⟨x,rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨f⟩ := (ht x).1
  obtain ⟨a,s,r,_⟩ := familyOfEdge (nerve.edgeMk f)
  intro n b
  exact ⟨toUnit _ ≫ restrictTo a s r,uniqueFamily (fun z => (ht z).2) _ _⟩
end
open MotMappingEnriched MotMappingPointwise MotKan
section
variable {A B : SSet.{u}}

lemma trivialOfContract (h : Contractible A) : Mot.Kan.Trivial (toUnit A) := by
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro a b _
  obtain ⟨t,ht⟩ := h n a
  exact ⟨⟨t,ht,isTerminalTensorUnit.hom_ext _ _⟩⟩

lemma pullContract [A.KanComplex] [B.KanComplex] {f : A ⟶ B}
    (w : Mot.WeakEquivalence f) (h : Contractible B) : Contractible A := by
  have := unitKan.{u}
  have hf : HomotopicalAlgebra.Fibration (toUnit A) :=
    (HomotopicalAlgebra.isFibrant_iff_of_isTerminal _ isTerminalTensorUnit).mp inferInstance
  have e := ((weakIso f).mp w).comp (trivialIso _ (trivialOfContract h))
  rw [show f ≫ toUnit B = toUnit A from isTerminalTensorUnit.hom_ext _ _] at e
  have ht := (MotKan.equivalence _).mpr ⟨hf,(weakIso _).mpr e⟩
  intro n a
  have := (MotKan.boundary _).mpr ht n
  have sq : CommSq a ∂Δ[n].ι (toUnit A) (toUnit _) := ⟨isTerminalTensorUnit.hom_ext _ _⟩
  exact ⟨_,sq.fac_left⟩

lemma pushContract [A.KanComplex] [B.KanComplex] {f : A ⟶ B}
    (w : Mot.WeakEquivalence f) (h : Contractible A) : Contractible B := by
  obtain ⟨_,hw⟩ := invertWeak f w
  exact pullContract hw h

/-- The boundary extension test is unchanged by lifting the sets of simplices. -/
lemma liftContract : Contractible (uliftFunctor.{u+1,u}.obj A) ↔ Contractible A := by
  constructor
  · intro h n p
    let q : (∂Δ[n] : SSet.{u+1}) ⟶ uliftFunctor.{u+1,u}.obj A :=
      { app m := ↾fun z => ⟨p.app m ⟨⟨z.val.down⟩,z.property⟩⟩
        naturality := by
          intro m l f
          ext z
          exact congrArg ULift.up (NatTrans.naturality_apply p f ⟨⟨z.val.down⟩,z.property⟩) }
    obtain ⟨r,e⟩ := h n q
    refine ⟨{ app m := ↾fun z => (r.app m ⟨z.down⟩).down
              naturality := by
                intro m l f
                ext z
                exact congrArg ULift.down (NatTrans.naturality_apply r f ⟨z.down⟩) },?_⟩
    ext m z
    exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app e m)
      ⟨⟨z.val.down⟩,z.property⟩)
  · intro h n p
    let q : (∂Δ[n] : SSet.{u}) ⟶ A :=
      { app m := ↾fun z => (p.app m ⟨⟨z.val.down⟩,z.property⟩).down
        naturality := by
          intro m l f
          ext z
          exact congrArg ULift.down (NatTrans.naturality_apply p f ⟨⟨z.val.down⟩,z.property⟩) }
    obtain ⟨r,e⟩ := h n q
    refine ⟨{ app m := ↾fun z => ⟨r.app m ⟨z.down⟩⟩
              naturality := by
                intro m l f
                ext z
                exact congrArg ULift.up (NatTrans.naturality_apply r f ⟨z.down⟩) },?_⟩
    ext m z
    exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app e m)
      ⟨⟨z.val.down⟩,z.property⟩)

lemma mapContract (h : Contractible B) : Contractible (Mapping A B) := by
  intro n a
  have : Mono (A ◁ ∂Δ[n].ι) := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    intro x y e
    have he := congrArg Prod.fst e
    have ke := congrArg Prod.snd e
    exact Prod.ext he (Subtype.ext ke)
  have : HasLiftingProperty (A ◁ ∂Δ[n].ι) (toUnit B) :=
    trivialOfContract h _ (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (uncurry a) (A ◁ ∂Δ[n].ι) (toUnit B) (toUnit _) :=
    ⟨isTerminalTensorUnit.hom_ext _ _⟩
  exact ⟨curry sq.lift,uncurry_injective (by rw [uncurry_natural_left,uncurry_curry,sq.fac_left])⟩
end

lemma terminalSpace (y : Vertex Spaces.{u}) (h : Contractible (Diagram.objectSpace y)) :
    Universal 1 y := by
  intro x
  obtain ⟨hk,e,w⟩ := MotMappingEnriched.homSpaces x y
  have := liftedKan (x.ob 0) (y.ob 0)
  change Contractible (mappingSpace x y)
  exact pullContract w (liftContract.mpr (mapContract h))

/-- Use the composite weak equivalence in the Yoneda datum to recover contractibility of the
evaluated space. -/
lemma evaluationContract {k : Type u} [Field k] (M : Model k) (a : Vertex (B k))
    (F : Vertex (P k)) (h : Contractible (mappingSpace (M.j.app _ a) F)) :
    Contractible (Diagram.objectSpace
      ((Diagram.evaluate Spaces.{u} (SSet.opObjEquiv.symm a)).app _ F)) := by
  have := MotMappingCore.spaces.{u}.1
  have := MotMappingCore.exponentials.2 (B k).op Spaces.{u}
  have := mappingKan (M.j.app _ a) F
  obtain ⟨pt,_,s,_,_,_,r⟩ := M.yoneda
  obtain ⟨e,_,g,_,_,w,_⟩ := r a F
  let y := (Diagram.evaluate Spaces.{u} (SSet.opObjEquiv.symm a)).app _ F
  have : (Diagram.objectSpace y).KanComplex := (y.ob 0).property
  have := liftKan (Diagram.objectSpace y)
  exact liftContract.mp (pushContract w h)

/-- Full faithfulness and Yoneda make the map to the terminal presheaf an equivalence at each
site object. Localization preserves the resulting isomorphism. -/
theorem represented_conditional : Mot.SmashTerminal.Expected.represented.{u} := by
  intro k _ M p
  obtain ⟨t,ht⟩ := sitePoint k
  let b : Vertex (B k) := nerveEquiv.symm t
  let X := M.j.app _ b
  have := MotMappingCore.spaces.{u}.1
  have := MotMappingCore.exponentials.2 (B k).op Spaces.{u}
  obtain ⟨d,_⟩ := obtainArrow (p.terminal X)
  let f := homMk (edgeOf (d ≫ forgetEndpoints _ _) (mem d).1 (mem d).2)
  have hf : IsIso f := by
    apply (MotMappingCore.pointwiseIso _).mpr
    intro j
    obtain ⟨a,rfl⟩ := SSet.opObjEquiv.symm.surjective j
    let ev := Diagram.evaluate Spaces.{u} (SSet.opObjEquiv.symm a)
    have hx : Contractible (mappingSpace (M.j.app _ a) X) := by
      obtain ⟨e,_,w⟩ := M.faithful a b
      have := mappingKan a b
      have := mappingKan (M.j.app _ a) X
      exact pushContract w (nerveContract (D := Site k) (t := t) ht a)
    have u := terminalSpace _ (evaluationContract M a X hx)
    have v := terminalSpace _ (evaluationContract M a p.pt (p.terminal _))
    unfold f
    rw [mapHomotopyCategory_map_homMk,← good_iff]
    obtain ⟨l,s,r,hl⟩ := familyOfEdge ((edgeOf (d ≫ forgetEndpoints _ _) (mem d).1 (mem d).2).map ev)
    exact hl ▸ goodBetween 1 v u l r s
  exact ⟨b,⟨(mapHomotopyCategory (localization M)).mapIso (asIso f)⟩⟩

end GeoVolumeTwo.MotSmashTerminal

theorem _root_.«GeoVolumeTwo».«MotSmashTerminal».«represented» : _root_.«GeoVolumeTwo».«Mot».«SmashTerminal».«Expected».«represented» :=
  @_root_.«GeoVolumeTwo».«MotSmashTerminal».«represented_conditional»
