import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StableCones
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

noncomputable section
open CategoryTheory CategoryTheory.Limits Topology Set
open scoped unitInterval
open JointGeometry JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableExcision
namespace IndexGeometry.TOP05.StableCones
open StableConesSpec
universe u
open private mappingCone_isCG weakHausdorff_quotient compactlyGenerated_interval_prod
  weakHausdorff_prod isClosed_point from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open private coneBottom coneLabel coneApex cone_quot_eq coneFamily from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExcision

private theorem sumWH {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (x : A) (y : B) (ha : WeakHausdorff.{u} A) (hb : WeakHausdorff.{u} B) :
    WeakHausdorff.{u} (A ⊕ B) := by
  let l : C(A ⊕ B,A) := ⟨Sum.elim id (fun _ => x),
    continuous_sum_dom.mpr ⟨continuous_id,continuous_const⟩⟩
  let r : C(A ⊕ B,B) := ⟨Sum.elim (fun _ => y) id,
    continuous_sum_dom.mpr ⟨continuous_const,continuous_id⟩⟩
  let t : C(A ⊕ B,Bool) := ⟨Sum.elim (fun _ => true) (fun _ => false),
    continuous_sum_dom.mpr ⟨continuous_const,continuous_const⟩⟩
  intro K a b
  convert (ha K (l.comp a) (l.comp b)).inter ((hb K (r.comp a) (r.comp b)).inter
    (isClosed_eq (t.comp a).continuous (t.comp b).continuous)) using 1
  ext z
  change a z = b z ↔ l (a z) = l (b z) ∧ r (a z) = r (b z) ∧ t (a z) = t (b z)
  cases a z <;> cases b z <;> simp [l,r,t]

theorem coneCGWH {X Y : BasedSpace.{u}} (f : BasedMap X Y) (hx : IsCGWH X) (hy : IsCGWH Y) :
    IsCGWH (mappingCone f) := by
  refine ⟨mappingCone_isCG f hx.1 hy.1, ?_⟩
  let := hx.1
  let := hy.1
  let : UCompactlyGeneratedSpace.{u} (I × X) := compactlyGenerated_interval_prod
  have wh := sumWH Y.point ((0 : I), X.point) hy.2 (weakHausdorff_prod weakHausdorff_of_t2 hx.2)
  have bot : IsClosed (coneBottom X Y) :=
    isClosed_sum_iff.mpr ⟨isClosed_univ,isClosed_eq continuous_fst continuous_const⟩
  have apex : IsClosed (coneApex f) := by
    refine isClosed_sum_iff.mpr ⟨isClosed_point hy.2 _, ?_⟩
    exact (isClosed_eq continuous_fst continuous_const).union
      (((isClosed_point hx.2 X.point).preimage continuous_snd).union
        ((isClosed_eq continuous_fst continuous_const).inter
          ((isClosed_point hy.2 Y.point).preimage (f.hom.continuous.comp continuous_snd))))
  apply weakHausdorff_quotient (q := Quot.mk (coneRel f)) isQuotientMap_quot_mk
  intro K a b
  convert (wh K a b).union (((bot.preimage a.continuous).inter
    ((bot.preimage b.continuous).inter (hy.2 K ((coneLabel f).comp a) ((coneLabel f).comp b)))).union
      ((apex.preimage a.continuous).inter (apex.preimage b.continuous))) using 1
  ext z
  exact cone_quot_eq f _ _

theorem reflectionIso {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) :
    IsIso (reflection f) := by
  let C : ConvenientSpectrum.{u} := ⟨mappingCofiber f.hom,
    fun n => coneCGWH _ (E.property n) (F.property n)⟩
  let cg := fun n => (C.property n).1
  let g := spectrumReflectionDesc cg (F := C) (𝟙 C.obj)
  have fac : reflection f ≫ g.hom = 𝟙 C.obj := spectrumReflectionDesc_fac cg (F := C) _
  refine ⟨⟨g.hom,fac,?_⟩⟩
  apply SpectrumMap.ext
  intro n x
  refine Quotient.inductionOn x ?_
  intro y
  exact congrArg ((reflection f).level n) (congrArg (fun k : C.obj ⟶ C.obj => k.level n y) fac)

theorem exactness : StableConesSpec.exactness.{u} := by
  obtain ⟨hs, _⟩ := StableExact.homotopyCofiberExact.{u}
  suffices h : ∀ {E F : ConvenientSpectrum.{u}} (f : E ⟶ F), sequence hs f from
    ⟨hs, h, fun f => h _⟩
  intro E F f
  have hr := reflectionIso f
  refine ⟨hr, fun j => ?_⟩
  let s := hs.choose
  let P := stablePiFunctor (j+1)
  let r := reflection f
  let e := (asIso (P.map (reflection f))).addCommGroupIsoToAddEquiv
  let d := P.map (convenientBoundary f).hom ≫ (s E.obj j).inv
  let b := P.map (StableExcision.Specs.cofiberBoundary f.hom)
  let c := P.map (StableExcision.Specs.suspendedMap f.hom)
  have h₁ := P.map_comp (cofiberInclusion f.hom) r
  have h₂ : P.map r ≫ d = b ≫ (s E.obj j).inv := by
    unfold d
    erw [← Category.assoc, ← P.map_comp]
    rfl
  have h₃ : (s E.obj j).inv ≫ stablePiMap f.hom j = c ≫ (s F.obj j).inv := by
    erw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact hs.choose_spec.1 f.hom j
  refine ⟨?_, ?_, ?_⟩
  · exact Function.Exact.of_ladder_addEquiv_of_exact (AddEquiv.refl _) (AddEquiv.refl _) e
      (show (P.map f.hom).hom = _ from rfl) (congrArg AddCommGrpCat.Hom.hom h₁)
      (stableCofiber_exact_at_target f.hom (j+1))
  · exact Function.Exact.of_ladder_addEquiv_of_exact (AddEquiv.refl _) e
      (s E.obj j).symm.addCommGroupIsoToAddEquiv
      (congrArg AddCommGrpCat.Hom.hom h₁) (congrArg AddCommGrpCat.Hom.hom h₂)
      (stableCofiber_exact_at_cone f.hom (j+1))
  · exact Function.Exact.of_ladder_addEquiv_of_exact e
      (s E.obj j).symm.addCommGroupIsoToAddEquiv (s F.obj j).symm.addCommGroupIsoToAddEquiv
      (congrArg AddCommGrpCat.Hom.hom h₂) (congrArg AddCommGrpCat.Hom.hom h₃)
      (stableCofiber_exact_at_suspension f.hom (j+1))

def collapse {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    BasedMap (mappingCone f) (quotientSpace f) where
  hom := ⟨Quot.lift (Sum.elim (Quot.mk (collapseRel (range f.hom)))
    (fun _ => (quotientSpace f).point)) (by
      intro a b h
      cases h with
      | bottom x => exact Quot.sound ⟨⟨X.point,f.point_eq⟩,x,rfl⟩
      | top | base => rfl),
    continuous_quot_lift _ (continuous_sum_dom.mpr ⟨continuous_quot_mk,continuous_const⟩)⟩
  point_eq := rfl

theorem comparison : StableConesSpec.comparison.{u} := by
  intro X Y f hx hy he
  let q := collapse f
  refine ⟨q, fun _ => rfl, fun _ _ => rfl, ?_⟩
  obtain ⟨H,h₀,hf⟩ := he _ (coneCGWH f hx hy) (coneInclusion f) (coneCylinder f)
    (coneCylinder_zero f) (coneCylinder_point f)
  have hp (t : I) : H (t,Y.point) = (mappingCone f).point := by
    rw [← f.point_eq,hf,coneCylinder_point]
  have endpt (y : Y) (hy' : y ∈ range f.hom) : H (1,y) = (mappingCone f).point := by
    obtain ⟨x,rfl⟩ := hy'
    exact (hf 1 x).trans (coneCylinder_one f x)
  let g : BasedMap (quotientSpace f) (mappingCone f) :=
    ⟨⟨Quot.lift (fun y => H (1,y)) (fun a b h => (endpt a h.1).trans (endpt b h.2).symm),
      continuous_quot_lift _ (H.continuous.comp (continuous_const.prodMk continuous_id))⟩, hp 1⟩
  refine ⟨g, ?_, ?_⟩
  · let B : C(I × (I × X),mappingCone f) :=
      ⟨fun z => coneCylinder f (max z.1 z.2.1,z.2.2),
        (coneCylinder f).continuous.comp
          ((continuous_fst.max (continuous_fst.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_snd))⟩
    let L := coneFamily f H B (by
        intro s x
        change coneCylinder f (max s 0,x) = _
        rw [max_eq_left (show (0 : I) ≤ s from s.property.1), hf])
      (by
        intro s x
        change coneCylinder f (max s 1,x) = _
        rw [max_eq_right (show s ≤ (1 : I) from s.property.2),coneCylinder_one,hp])
      (fun s t => (coneCylinder_point f _).trans (hp s).symm)
    apply ContinuousMap.HomotopicRel.symm
    refine ⟨⟨⟨L, ?_, ?_⟩, ?_⟩⟩
    · intro z
      refine Quot.inductionOn z ?_
      rintro (y | ⟨t,x⟩)
      · exact h₀ y
      · change coneCylinder f (max 0 t,x) = coneCylinder f (t,x)
        rw [max_eq_right (show (0 : I) ≤ t from t.property.1)]
    · intro z
      refine Quot.inductionOn z ?_
      rintro (y | ⟨t,x⟩)
      · rfl
      · change coneCylinder f (max 1 t,x) = g (quotientSpace f).point
        rw [max_eq_left (show t ≤ (1 : I) from t.property.2),coneCylinder_one,g.point_eq]
    · rintro t _ rfl
      exact hp t
  · have eq (t : I) (y : Y) (h : y ∈ range f.hom) : q (H (t,y)) = (quotientSpace f).point := by
      obtain ⟨x,rfl⟩ := h
      exact congrArg q (hf t x)
    let L := liftInterval (r := collapseRel (range f.hom)) (q.hom.comp H)
      (fun t a b h => (eq t a h.1).trans (eq t b h.2).symm)
    apply ContinuousMap.HomotopicRel.symm
    refine ⟨⟨⟨L, ?_, ?_⟩, ?_⟩⟩
    · intro z
      exact Quot.inductionOn z fun y => congrArg q (h₀ y)
    · intro z
      exact Quot.inductionOn z fun _ => rfl
    · rintro t _ rfl
      exact congrArg q (hp t)

section Filtration
variable {J : Type u} [Preorder J] [IsDirectedOrder J] [Nonempty J]
    {D : J ⥤ ConvenientSpectrum.{u}} {c : Cocone D} {n : ℕ}

omit [IsDirectedOrder J] [Nonempty J] in
private theorem factor {i k : J} (h : i ≤ k) (x : (D.obj i).obj.stage n) :
    (c.ι.app k).hom.level n ((D.map (homOfLE h)).hom.level n x) = (c.ι.app i).hom.level n x :=
  congrArg (fun a : D.obj i ⟶ c.pt => a.hom.level n x) (c.w (homOfLE h))

private theorem compactBound (U : CellUnion c n) {L : Type} [TopologicalSpace L]
    [CompactSpace L] (f : C(L,c.pt.obj.stage n)) :
    ∃ k, ∀ z, f z ∈ range ((c.ι.app k).hom.level n).hom := by
  have cg := (c.pt.property n).1
  have : T1Space (c.pt.obj.stage n) := ⟨isClosed_point (c.pt.property n).2⟩
  have closed (s : Set (c.pt.obj.stage n)) (h : InjOn U.cell s) : IsClosed s := by
    apply U.weak
    intro a ha
    apply Set.Finite.isClosed
    exact ha.of_injOn (f := fun x : U.cell ⁻¹' a => U.cell x.val) (fun x _ => x.property)
      (fun _ hx _ hy eq => Subtype.ext (h hx hy eq))
  obtain ⟨s,hs,hi,he⟩ := (show SurjOn U.cell (range f) (U.cell '' range f) from
    Subset.rfl).exists_subset_injOn_image_eq
  have hc : IsCompact s := (isCompact_range f.continuous).of_isClosed_subset (closed s hi) hs
  have hd : IsDiscrete s := isDiscrete_iff_forall_mem_exists_isClosed.mpr
    fun t ht => ⟨t, closed t (hi.mono ht), inter_eq_self_of_subset_left ht⟩
  choose i h using U.bounded
  obtain ⟨k,hk⟩ := (((hc.finite hd).image U.cell).image i).bddAbove
  refine ⟨k, fun z => ?_⟩
  have le : i (U.cell (f z)) ≤ k := hk (mem_image_of_mem _ (he.symm ▸
    (mem_image_of_mem U.cell (mem_range_self z))))
  obtain ⟨x,hx⟩ := h (U.cell (f z)) (show f z ∈ U.cell ⁻¹' {U.cell (f z)} from rfl)
  exact ⟨_, (factor (c := c) le x).trans hx⟩

private theorem loopLift (U : CellUnion c n) {d : ℕ} (a : CubicalLoop d (c.pt.obj.stage n)) :
    ∃ k, ∃ b : CubicalLoop d ((D.obj k).obj.stage n), mapLoop ((c.ι.app k).hom.level n) b = a := by
  obtain ⟨k,h⟩ := compactBound U a.val
  choose b hb using h
  let e := U.embedding k
  have cb : Continuous b := e.continuous_iff.mpr (by
    rw [show ((c.ι.app k).hom.level n).hom ∘ b = a.val from funext hb]
    exact a.val.continuous)
  refine ⟨k, ⟨⟨b,cb⟩,fun z hz => e.injective ?_⟩, GenLoop.ext _ _ hb⟩
  exact (hb z).trans ((a.property z hz).trans ((c.ι.app k).hom.level n).point_eq.symm)

private theorem nullLift (U : CellUnion c n) {d : ℕ} {i : J}
    (a : CubicalLoop d ((D.obj i).obj.stage n))
    (ha : GenLoop.Homotopic (mapLoop ((c.ι.app i).hom.level n) a) GenLoop.const) :
    ∃ k, ∃ h : i ≤ k, GenLoop.Homotopic
      (mapLoop ((D.map (homOfLE h)).hom.level n) a) GenLoop.const := by
  obtain ⟨H⟩ := ha
  obtain ⟨l,hl⟩ := compactBound U H.toHomotopy.toContinuousMap
  obtain ⟨k,hik,hlk⟩ := exists_ge_ge i l
  have mem (z) : H z ∈ range ((c.ι.app k).hom.level n).hom := by
    obtain ⟨x,hx⟩ := hl z
    exact ⟨_, (factor (c := c) hlk x).trans hx⟩
  choose b hb using mem
  let e := U.embedding k
  have cb : Continuous b := e.continuous_iff.mpr (by
    rw [show ((c.ι.app k).hom.level n).hom ∘ b = ⇑H from funext hb]
    exact H.continuous)
  refine ⟨k,hik,⟨⟨⟨⟨b,cb⟩,?_,?_⟩,?_⟩⟩⟩
  · intro z
    exact e.injective ((hb _).trans ((H.apply_zero z).trans (factor (c := c) hik (a z)).symm))
  · intro z
    exact e.injective ((hb _).trans ((H.apply_one z).trans ((c.ι.app k).hom.level n).point_eq.symm))
  · intro t z hz
    exact e.injective ((hb (t,z)).trans ((H.eq_fst t hz).trans (factor (c := c) hik (a z)).symm))

private theorem liftStage (U : ∀ n, Nonempty (CellUnion c n)) (j : ℤ) (m : ℕ)
    (x : (stablePiDiagram c.pt.obj j).obj m) :
    ∃ i, ∃ y : (stablePiDiagram (D.obj i).obj j).obj m,
      (stablePiNatTrans (c.ι.app i).hom j).app m y = x := by
  obtain ⟨a⟩ := x
  obtain ⟨i,b,h⟩ := loopLift (U _).some a
  exact ⟨i,Quotient.mk' b,congrArg Quotient.mk' h⟩

private theorem killStage (U : ∀ n, Nonempty (CellUnion c n)) (j : ℤ) (m : ℕ)
    (i : J) (x : (stablePiDiagram (D.obj i).obj j).obj m)
    (hx : (stablePiNatTrans (c.ι.app i).hom j).app m x = 0) :
    ∃ k, ∃ h : i ≤ k, (stablePiNatTrans (D.map (homOfLE h)).hom j).app m x = 0 := by
  obtain ⟨a⟩ := x
  obtain ⟨k,h,hk⟩ := nullLift (U _).some a (Quotient.exact hx)
  exact ⟨k,h,Quotient.sound hk⟩

end Filtration

theorem unions : StableConesSpec.unions.{u} := by
  intro J _ _ _ D c U j
  let : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits.{u, u} _
  let B := stablePiDiagram c.pt.obj j
  constructor
  · intro x
    obtain ⟨m,x,rfl⟩ := Concrete.colimit_exists_rep B x
    obtain ⟨i,y,hy⟩ := liftStage U j m x
    refine ⟨i,colimit.ι (stablePiDiagram (D.obj i).obj j) m y,?_⟩
    unfold stablePiMap
    erw [← ConcreteCategory.comp_apply, ι_colimMap, ConcreteCategory.comp_apply,hy]
    rfl
  · intro i x hx
    let A := stablePiDiagram (D.obj i).obj j
    let f := stablePiNatTrans (c.ι.app i).hom j
    obtain ⟨m,x,rfl⟩ := Concrete.colimit_exists_rep A x
    change colimMap f (colimit.ι A m x) = 0 at hx
    rw [← ConcreteCategory.comp_apply, ι_colimMap, ConcreteCategory.comp_apply] at hx
    have eq : colimit.ι B m (f.app m x) = colimit.ι B m 0 := by rwa [map_zero]
    obtain ⟨l,s,t,h⟩ := Concrete.colimit_exists_of_rep_eq B (f.app m x) 0 eq
    have hz : f.app l (A.map s x) = 0 := by
      erw [← ConcreteCategory.comp_apply, f.naturality, ConcreteCategory.comp_apply,h,map_zero]
    obtain ⟨k,hik,hk⟩ := killStage U j l i (A.map s x) hz
    refine ⟨k,hik,?_⟩
    unfold stablePiMap
    erw [← ConcreteCategory.comp_apply, ← colimit.w A s, Category.assoc, ι_colimMap,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,hk,map_zero]

/-- The comparison induced by the actual maps from the stages. -/
theorem unionComparison {J : Type u} [Preorder J] [IsDirectedOrder J] [Nonempty J]
    (D : J ⥤ ConvenientSpectrum.{u}) (c : Cocone D)
    (U : ∀ n, Nonempty (CellUnion c n)) (j : ℤ) :
    IsIso (colimit.desc (D ⋙ Sequential.stableGroupFunctor j)
      ((Sequential.stableGroupFunctor j).mapCocone c)) := by
  let A := D ⋙ Sequential.stableGroupFunctor j
  let s := (Sequential.stableGroupFunctor j).mapCocone c
  let p := colimit.desc A s
  have fac (i : J) (x : A.obj i) : p (colimit.ι A i x) = s.ι.app i x :=
    ConcreteCategory.congr_hom (colimit.ι_desc s i) x
  obtain ⟨sur,kill⟩ := unions D c U j
  apply (ConcreteCategory.isIso_iff_bijective p).mpr
  constructor
  · apply (injective_iff_map_eq_zero p.hom).mpr
    intro x
    obtain ⟨i,y,rfl⟩ := Concrete.colimit_exists_rep A x
    intro h
    obtain ⟨k,hik,hk⟩ := kill i y ((fac i y).symm.trans h)
    change A.map (homOfLE hik) y = 0 at hk
    rw [← colimit.w A (homOfLE hik), ConcreteCategory.comp_apply, hk, map_zero]
  · intro x
    obtain ⟨i,y,hy⟩ := sur x
    exact ⟨colimit.ι A i y, (fac i y).trans hy⟩

section Strict
variable {E F : Spectrum.{u}} (f : E ⟶ F)

private def proj (n : ℕ) : BasedMap (F.stage n) (quotientSpace (f.level n)) :=
  (collapse (f.level n)).comp (coneInclusion (f.level n))

private def action (n : ℕ) : C(I × quotientSpace (f.level n),quotientSpace (f.level (n+1))) :=
  liftInterval (r := collapseRel (range (f.level n).hom))
    ⟨fun z => proj f (n+1) (F.structureMap n (suspMk _ z.1 z.2)),
      (proj f (n+1)).hom.continuous.comp
        ((F.structureMap n).hom.continuous.comp (continuous_suspMk _))⟩ (by
      rintro t _ _ ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
      exact Quot.sound ⟨⟨_,f.commute n t x⟩,⟨_,f.commute n t y⟩⟩)

def strictCofiber : Spectrum.{u} where
  stage n := quotientSpace (f.level n)
  structureMap n := suspDesc (action f n) (by
    rintro ⟨t,z⟩ hz
    change t = 0 ∨ t = 1 ∨ z = (quotientSpace (f.level n)).point at hz
    have aux (y : F.stage n) (h : t = 0 ∨ t = 1 ∨ y = (F.stage n).point) :
        action f n (t,proj f n y) = (quotientSpace (f.level (n+1))).point := by
      change proj f (n+1) (F.structureMap n (suspMk _ t y)) = _
      rw [suspMk_eq_point h, BasedMap.point_eq, BasedMap.point_eq]
    rcases hz with h|h|rfl
    · exact Quot.inductionOn z fun y => aux y (Or.inl h)
    · exact Quot.inductionOn z fun y => aux y (Or.inr (Or.inl h))
    · exact aux _ (Or.inr (Or.inr rfl)))

def coneToStrict : mappingCofiber f ⟶ strictCofiber f where
  level n := collapse (f.level n)
  commute n t z := by
    refine Quot.inductionOn z ?_
    rintro (y | ⟨s,x⟩)
    · rfl
    · change (strictCofiber f |>.stage (n+1)).point =
        (strictCofiber f).structureMap n (suspMk _ t ((strictCofiber f).stage n).point)
      rw [suspMk_eq_point (Or.inr (Or.inr rfl)),BasedMap.point_eq]

open private piMap_bijective_of_basedInverse from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExcision

theorem coneToStrict_equivalence {A B : ConvenientSpectrum.{u}} (g : A ⟶ B)
    (h : ∀ n, hep (g.hom.level n)) : stableEquivalence (coneToStrict g.hom) := by
  intro j
  let η := stablePiNatTrans (coneToStrict g.hom) j
  have iso (n : ℕ) : IsIso (η.app n) := by
    let m := tailStart j + n
    obtain ⟨q,hq,hc,hi⟩ := comparison (g.hom.level m) (A.property m) (B.property m) (h m)
    have he : q = collapse (g.hom.level m) := by
      apply BasedMap.ext
      intro z
      refine Quot.inductionOn z ?_
      rintro (y | ⟨s,x⟩)
      · exact hq y
      · exact hc s x
    rw [he] at hi
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (piMap_bijective_of_basedInverse _ hi (excessDegree j + n))
  let := NatIso.isIso_of_isIso_app η
  exact Functor.map_isIso colim η

end Strict
end IndexGeometry.TOP05.StableCones
