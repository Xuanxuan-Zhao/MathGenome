import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableExcision
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeExcision
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeSimplexBoundary
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import Mathlib.CategoryTheory.Filtered.Final

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology Set
open scoped unitInterval
open JointGeometry.Spectra.Specs
open JointGeometry.CWReplacement.Specs
open JointGeometry.StableModels.Specs (suspendedSpectrum)
open JointGeometry.StableExcision.Specs

universe u

namespace JointGeometry.StableExcision

open private mappingCone_isCG weakHausdorff_quotient compactlyGenerated_interval_prod
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

private def coneBottom (X Y : BasedSpace.{u}) : Set (Y ⊕ (I × X)) :=
  {p | p.elim (fun _ => True) (fun z => z.1 = 0)}

private def coneLabel {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    C(Y ⊕ (I × X), Y) :=
  ⟨Sum.elim id (fun z => f z.2),
    continuous_sum_dom.mpr ⟨continuous_id, f.hom.continuous.comp continuous_snd⟩⟩

private def coneApex {X Y : BasedSpace.{u}} (f : BasedMap X Y) : Set (Y ⊕ (I × X)) :=
  {p | p.elim (fun y => y = Y.point)
    (fun z => z.1 = 1 ∨ z.2 = X.point ∨ (z.1 = 0 ∧ f z.2 = Y.point))}

private theorem coneApex_of_bottom {X Y : BasedSpace.{u}} {f : BasedMap X Y}
    {p : Y ⊕ (I × X)} (h : p ∈ coneBottom X Y) :
    p ∈ coneApex f ↔ coneLabel f p = Y.point := by
  cases p with
  | inl y => rfl
  | inr z =>
    change z.1 = 0 at h
    change z.1 = 1 ∨ z.2 = X.point ∨ (z.1 = 0 ∧ f z.2 = Y.point) ↔ f z.2 = Y.point
    rw [h]
    simp only [zero_ne_one, false_or, true_and]
    exact ⟨fun e => e.elim (fun hx => by rw [hx, f.point_eq]) id, Or.inr⟩

private theorem coneBottom_eq_label {X Y : BasedSpace.{u}} (f : BasedMap X Y)
    {p : Y ⊕ (I × X)} (h : p ∈ coneBottom X Y) :
    (Quot.mk (coneRel f) p : mappingCone f) = coneInclusion f (coneLabel f p) := by
  cases p with
  | inl y => rfl
  | inr z =>
    obtain ⟨t, x⟩ := z
    change t = 0 at h
    subst t
    exact Quot.sound (.bottom x)

private theorem coneApex_eq_point {X Y : BasedSpace.{u}} (f : BasedMap X Y)
    {p : Y ⊕ (I × X)} (h : p ∈ coneApex f) :
    (Quot.mk (coneRel f) p : mappingCone f) = (mappingCone f).point := by
  cases p with
  | inl y =>
    change y = Y.point at h
    subst y
    rfl
  | inr z =>
    obtain ⟨t, x⟩ := z
    change t = 1 ∨ x = X.point ∨ (t = 0 ∧ f x = Y.point) at h
    rcases h with rfl | rfl | ⟨rfl, hx⟩
    · exact Quot.sound (.top x)
    · exact Quot.sound (.base t)
    · exact (Quot.sound (.bottom x)).trans (congrArg (coneInclusion f) hx)

private theorem cone_quot_eq {X Y : BasedSpace.{u}} (f : BasedMap X Y)
    (p q : Y ⊕ (I × X)) :
    (Quot.mk (coneRel f) p : mappingCone f) = Quot.mk (coneRel f) q ↔
      p = q ∨ (p ∈ coneBottom X Y ∧ q ∈ coneBottom X Y ∧ coneLabel f p = coneLabel f q) ∨
        (p ∈ coneApex f ∧ q ∈ coneApex f) := by
  let R (p q : Y ⊕ (I × X)) :=
    p = q ∨ (p ∈ coneBottom X Y ∧ q ∈ coneBottom X Y ∧ coneLabel f p = coneLabel f q) ∨
      (p ∈ coneApex f ∧ q ∈ coneApex f)
  change _ ↔ R p q
  have hs {p q} (h : R p q) : R q p := by
    rcases h with rfl | ⟨hp, hq, h⟩ | ⟨hp, hq⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨hq, hp, h.symm⟩)
    · exact Or.inr (Or.inr ⟨hq, hp⟩)
  have ht {p q r} (h : R p q) (k : R q r) : R p r := by
    rcases h with rfl | ⟨hp, hq, hpq⟩ | ⟨hp, hq⟩
    · exact k
    · rcases k with rfl | ⟨_, hr, hqr⟩ | ⟨hq', hr⟩
      · exact Or.inr (Or.inl ⟨hp, hq, hpq⟩)
      · exact Or.inr (Or.inl ⟨hp, hr, hpq.trans hqr⟩)
      · exact Or.inr (Or.inr ⟨(coneApex_of_bottom hp).2
          (hpq.trans ((coneApex_of_bottom hq).1 hq')), hr⟩)
    · rcases k with rfl | ⟨hq', hr, hqr⟩ | ⟨_, hr⟩
      · exact Or.inr (Or.inr ⟨hp, hq⟩)
      · exact Or.inr (Or.inr ⟨hp, (coneApex_of_bottom hr).2
          (hqr.symm.trans ((coneApex_of_bottom hq').1 hq))⟩)
      · exact Or.inr (Or.inr ⟨hp, hr⟩)
  constructor
  · intro h
    let s : Setoid (Y ⊕ (I × X)) := ⟨R, ⟨fun _ => Or.inl rfl, hs, ht⟩⟩
    let lift : mappingCone f → Quotient s := Quot.lift (Quotient.mk s) (by
      intro p q h
      apply Quotient.sound
      cases h with
      | bottom x => exact Or.inr (Or.inl ⟨rfl, trivial, rfl⟩)
      | top x => exact Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩)
      | base t => exact Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), rfl⟩))
    exact Quotient.exact (congrArg lift h)
  · rintro (rfl | ⟨hp, hq, h⟩ | ⟨hp, hq⟩)
    · rfl
    · exact (coneBottom_eq_label f hp).trans
        ((congrArg (coneInclusion f) h).trans (coneBottom_eq_label f hq).symm)
    · exact (coneApex_eq_point f hp).trans (coneApex_eq_point f hq).symm

/-- The level cone is weak Hausdorff when its two inputs are compactly generated Hausdorff. -/
theorem mappingCone_weakHausdorff {X Y : BasedSpace.{u}} [T2Space X] [T2Space Y]
    (f : BasedMap X Y) (hX : IsCGWH X) (hY : IsCGWH Y) :
    WeakHausdorff.{u} (mappingCone f) := by
  let := hX.1
  let := hY.1
  let : UCompactlyGeneratedSpace.{u} (I × X) := compactlyGenerated_interval_prod
  have hbottom : IsClosed (coneBottom X Y) := by
    refine isClosed_sum_iff.mpr ⟨isClosed_univ, ?_⟩
    exact isClosed_eq continuous_fst continuous_const
  have hapex : IsClosed (coneApex f) := by
    refine isClosed_sum_iff.mpr ⟨isClosed_singleton, ?_⟩
    exact (isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_snd continuous_const).union
        ((isClosed_eq continuous_fst continuous_const).inter
          (isClosed_eq (f.hom.continuous.comp continuous_snd) continuous_const)))
  apply weakHausdorff_quotient (q := Quot.mk (coneRel f)) isQuotientMap_quot_mk
  intro K a b
  have hc : IsClosed ({p | a p = b p} ∪
      ((a ⁻¹' coneBottom X Y) ∩ (b ⁻¹' coneBottom X Y) ∩
        {p | coneLabel f (a p) = coneLabel f (b p)}) ∪
      ((a ⁻¹' coneApex f) ∩ (b ⁻¹' coneApex f))) :=
    ((isClosed_eq a.continuous b.continuous).union
      (((hbottom.preimage a.continuous).inter (hbottom.preimage b.continuous)).inter
        (isClosed_eq ((coneLabel f).continuous.comp a.continuous)
          ((coneLabel f).continuous.comp b.continuous)))).union
        ((hapex.preimage a.continuous).inter (hapex.preimage b.continuous))
  convert hc using 1
  ext p
  exact (cone_quot_eq f (a p) (b p)).trans (by
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_preimage]
    tauto)

private theorem stageT2 {E : Spectrum.{u}} (h : HasCWStructure E) (n : ℕ) :
    T2Space (E.stage n) := by
  obtain ⟨X, e, _⟩ := h
  let : T2Space (X n).toBasedSpace := (X n).hausdorff
  exact (e n).symm.isEmbedding.t2Space

/-- The level cone already satisfies the weak Hausdorff condition, so the
convenient model's reflection unit is an isomorphism of spectra. -/
theorem cofiberReflection_conditional : Specs.Expected.cofiberReflection.{u} := by
  intro E F f hE hF
  let C := mappingCofiber f.hom
  let hCG (n : ℕ) : UCompactlyGeneratedSpace.{u} (C.stage n) :=
    mappingCone_isCG (f.hom.level n) (E.property n).1 (F.property n).1
  let C' : ConvenientSpectrum.{u} := ⟨C, fun n => by
    let := stageT2 hE n
    let := stageT2 hF n
    exact ⟨hCG n, mappingCone_weakHausdorff (f.hom.level n) (E.property n) (F.property n)⟩⟩
  let ρ := spectrumReflectionMap C hCG
  let g := spectrumReflectionDesc hCG (F := C') (𝟙 C)
  have hg : ρ ≫ g.hom = 𝟙 C := spectrumReflectionDesc_fac hCG (F := C') (𝟙 C)
  have hρ : g.hom ≫ ρ = 𝟙 (reflectSpectrum C hCG).obj := by
    apply SpectrumMap.ext
    intro n x
    refine Quotient.inductionOn x ?_
    intro y
    exact congrArg (ρ.level n) (congrArg (fun k : C ⟶ C => k.level n y) hg)
  have : IsIso ρ := ⟨⟨g.hom, hg, hρ⟩⟩
  intro j
  exact (stablePiFunctor j).map_isIso ρ

/-- For sequential diagrams it suffices to lift a kernel representative after
advancing to some later stage. The choice of the later stage may depend on
the representative. -/
theorem exact_colimMap_of_eventual_lift
    {A B C : ℕ ⥤ AddCommGrpCat.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (hzero : ∀ n x, g.app n (f.app n x) = 0)
    (hlift : ∀ (n : ℕ) (x : B.obj n), g.app n x = 0 →
      ∃ (m : ℕ) (s : n ⟶ m) (y : A.obj m), f.app m y = B.map s x) :
    Function.Exact (colimMap f) (colimMap g) := by
  let : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits.{u, u} _
  intro x
  constructor
  · intro hx
    obtain ⟨n, x, rfl⟩ := Concrete.colimit_exists_rep B x
    rw [← ConcreteCategory.comp_apply, ι_colimMap, ConcreteCategory.comp_apply] at hx
    have hEq : colimit.ι C n (g.app n x) = colimit.ι C n 0 := by
      rwa [map_zero]
    obtain ⟨m, s, t, h⟩ := Concrete.colimit_exists_of_rep_eq C (g.app n x) 0 hEq
    have hz : g.app m (B.map s x) = 0 := by
      rw [← ConcreteCategory.comp_apply, g.naturality, ConcreteCategory.comp_apply, h, map_zero]
    obtain ⟨l, r, y, hy⟩ := hlift m (B.map s x) hz
    refine ⟨colimit.ι A l y, ?_⟩
    rw [← ConcreteCategory.comp_apply, ι_colimMap, ConcreteCategory.comp_apply, hy,
      ← ConcreteCategory.comp_apply, colimit.w, ← ConcreteCategory.comp_apply, colimit.w]
  · rintro ⟨y, rfl⟩
    obtain ⟨n, y, rfl⟩ := Concrete.colimit_exists_rep A y
    have h : colimit.ι A n ≫ colimMap f ≫ colimMap g = f.app n ≫ g.app n ≫ colimit.ι C n := by
      rw [ι_colimMap_assoc, ι_colimMap]
    exact (ConcreteCategory.congr_hom h y).trans (by
      simp only [ConcreteCategory.comp_apply, hzero, map_zero])

open JointGeometry.SpaceCofibers.Specs (IsExactAt)

private theorem nullhomotopic_of_exactAt {X Y Z : BasedSpace.{u}}
    {a : BasedMap X Y} {b : BasedMap Y Z} (h : IsExactAt a b) :
    (b.comp a).hom.HomotopicRel (BasedMap.const X Z).hom {X.point} :=
  (h Z b).mpr ⟨BasedMap.id Z, by
    convert ContinuousMap.HomotopicRel.refl b.hom using 1
    exact ContinuousMap.id_comp _⟩

open scoped Topology.Homotopy in
private theorem piMap_of_homotopy {X Y : BasedSpace.{u}} (f g : BasedMap X Y)
    (h : f.hom.HomotopicRel g.hom {X.point}) (d : ℕ) :
    piMap f d = piMap g d := by
  obtain ⟨H⟩ := h
  ext x
  refine Quotient.inductionOn x (fun a => ?_)
  apply Quotient.sound
  refine ⟨{
    toContinuousMap := H.toContinuousMap.comp (ContinuousMap.fst.prodMk (a.val.comp ContinuousMap.snd))
    map_zero_left := fun v => H.apply_zero (a v)
    map_one_left := fun v => H.apply_one (a v)
    prop' := ?_ }⟩
  intro t v hv
  change H (t, a v) = f (a v)
  exact H.eq_fst t (by rw [GenLoop.boundary a _ hv]; exact mem_singleton _)

private theorem piMap_eq_one_of_nullhomotopic {X Y : BasedSpace.{u}} (f : BasedMap X Y)
    (h : f.hom.HomotopicRel (BasedMap.const X Y).hom {X.point}) (d : ℕ)
    (x : HomotopyGroup.Pi (d + 2) X X.point) : piMap f d x = 1 := by
  rw [piMap_of_homotopy _ _ h]
  refine Quotient.inductionOn x (fun a => ?_)
  rw [HomotopyGroup.one_def]
  apply congrArg Quotient.mk'
  exact GenLoop.ext _ _ (fun _ => rfl)

/-- Levelwise based nullhomotopies kill the induced stable homotopy map. -/
theorem stablePiMap_eq_zero_of_level_nullhomotopic {E F : Spectrum.{u}}
    (f : E ⟶ F)
    (h : ∀ n, (f.level n).hom.HomotopicRel (BasedMap.const (E.stage n) (F.stage n)).hom
      {(E.stage n).point}) (j : ℤ) :
    stablePiMap f j = 0 := by
  apply colimit.hom_ext
  intro n
  change colimit.ι _ n ≫ colimMap (stablePiNatTrans f j) = colimit.ι _ n ≫ 0
  rw [ι_colimMap]
  ext x
  have he : (stablePiNatTrans f j).app n x = 0 :=
    congrArg Additive.ofMul (piMap_eq_one_of_nullhomotopic _ (h (tailStart j + n))
      (excessDegree j + n) (Additive.toMul x))
  change colimit.ι (stablePiDiagram F j) n ((stablePiNatTrans f j).app n x) = _
  rw [he, map_zero]
  rfl

/-- The three successive composites in the cone triangle vanish in stable homotopy. -/
theorem stableCofiber_composites_zero {E F : Spectrum.{u}} (f : E ⟶ F) (j : ℤ) :
    stablePiMap f j ≫ stablePiMap (cofiberInclusion f) j = 0 ∧
    stablePiMap (cofiberInclusion f) j ≫ stablePiMap (cofiberBoundary f) j = 0 ∧
    stablePiMap (cofiberBoundary f) j ≫ stablePiMap (suspendedMap f) j = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · change (stablePiFunctor j).map f ≫ (stablePiFunctor j).map (cofiberInclusion f) = _
    rw [← Functor.map_comp]
    exact stablePiMap_eq_zero_of_level_nullhomotopic _ (fun n =>
      nullhomotopic_of_exactAt (JointGeometry.SpaceCofibers.mappingConeExact (f.level n))) _
  · change (stablePiFunctor j).map (cofiberInclusion f) ≫
      (stablePiFunctor j).map (cofiberBoundary f) = _
    rw [← Functor.map_comp]
    exact stablePiMap_eq_zero_of_level_nullhomotopic _ (fun n =>
      nullhomotopic_of_exactAt (JointGeometry.SpaceCofibers.mappingConeBoundaryExact (f.level n))) _
  · change (stablePiFunctor j).map (cofiberBoundary f) ≫
      (stablePiFunctor j).map (suspendedMap f) = _
    rw [← Functor.map_comp]
    exact stablePiMap_eq_zero_of_level_nullhomotopic _ (fun n =>
      nullhomotopic_of_exactAt (JointGeometry.SpaceCofibers.suspensionExact (f.level n))) _

private theorem cofiberInclusion_natural {E F E' F' : Spectrum.{u}} {f : E ⟶ F}
    {f' : E' ⟶ F'} (a : E ⟶ E') (b : F ⟶ F') (h : f ≫ b = a ≫ f') :
    cofiberInclusion f ≫ cofiberMap a b h = b ≫ cofiberInclusion f' :=
  SpectrumMap.ext fun _ _ => rfl

private theorem cofiberBoundary_natural {E F E' F' : Spectrum.{u}} {f : E ⟶ F}
    {f' : E' ⟶ F'} (a : E ⟶ E') (b : F ⟶ F') (h : f ≫ b = a ≫ f') :
    cofiberBoundary f ≫ suspendedMap a = cofiberMap a b h ≫ cofiberBoundary f' := by
  apply SpectrumMap.ext
  intro n x
  refine Quot.inductionOn x ?_
  rintro (y | ⟨t, z⟩)
  · exact (suspMap (a.level n)).point_eq
  · rfl

private theorem suspendedMap_square {E F E' F' : Spectrum.{u}} {f : E ⟶ F}
    {f' : E' ⟶ F'} (a : E ⟶ E') (b : F ⟶ F') (h : f ≫ b = a ≫ f') :
    suspendedMap f ≫ suspendedMap b = suspendedMap a ≫ suspendedMap f' := by
  apply SpectrumMap.ext
  intro n x
  refine Quot.inductionOn x ?_
  rintro ⟨t, z⟩
  exact congrArg (suspMk (F'.stage n) t) (congrArg (fun g : E ⟶ F' => g.level n z) h)

/-- Exactness and preservation of stable equivalences by level suspension
give invariance of the actual cone by the five lemma. -/
private theorem cofiberComparison_of_exactness
    (hSusp : ∀ {E F : ConvenientSpectrum.{u}} (f : E ⟶ F),
      convenientStableEquivalence f → stableEquivalence (suspendedMap f.hom))
    (hExact : Specs.Expected.stableCofiberExact.{u}) :
    Specs.Expected.cofiberComparison.{u} := by
  intro E F E' F' f f' a b h hE hF hE' hF' hEb hFb hE'b hF'b ha hb j
  let T := stablePiFunctor j
  have mappedSquare {U V W L : Spectrum.{u}} (p : U ⟶ V) (q : V ⟶ W)
      (r : U ⟶ L) (s : L ⟶ W) (h : p ≫ q = r ≫ s) :
      (T.map q).hom.comp (T.map p).hom = (T.map s).hom.comp (T.map r).hom := by
    apply AddMonoidHom.ext
    intro x
    have he : T.map p ≫ T.map q = T.map r ≫ T.map s := by
      rw [← Functor.map_comp, ← Functor.map_comp, h]
    exact ConcreteCategory.congr_hom he x
  have hA : IsIso (T.map a.hom) := ha j
  have hB : IsIso (T.map b.hom) := hb j
  have hSA : IsIso (T.map (suspendedMap a.hom)) := hSusp a ha j
  have hSB : IsIso (T.map (suspendedMap b.hom)) := hSusp b hb j
  obtain ⟨h₁, h₂, h₃⟩ := hExact f hE hF hEb hFb j
  obtain ⟨h₁', h₂', h₃'⟩ := hExact f' hE' hF' hE'b hF'b j
  change IsIso (T.map (cofiberMap a.hom b.hom h))
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (T.map f.hom).hom (T.map (cofiberInclusion f.hom)).hom
    (T.map (cofiberBoundary f.hom)).hom (T.map (suspendedMap f.hom)).hom
    (T.map f'.hom).hom (T.map (cofiberInclusion f'.hom)).hom
    (T.map (cofiberBoundary f'.hom)).hom (T.map (suspendedMap f'.hom)).hom
    (T.map a.hom).hom (T.map b.hom).hom (T.map (cofiberMap a.hom b.hom h)).hom
    (T.map (suspendedMap a.hom)).hom (T.map (suspendedMap b.hom)).hom
    (mappedSquare _ _ _ _ h.symm)
    (mappedSquare _ _ _ _ (cofiberInclusion_natural _ _ h))
    (mappedSquare _ _ _ _ (cofiberBoundary_natural _ _ h).symm)
    (mappedSquare _ _ _ _ (suspendedMap_square a.hom b.hom h).symm)
    h₁ h₂ h₃ h₁' h₂' h₃'
    ((ConcreteCategory.isIso_iff_bijective _).mp hA).2
    ((ConcreteCategory.isIso_iff_bijective _).mp hB)
    ((ConcreteCategory.isIso_iff_bijective _).mp hSA)
    ((ConcreteCategory.isIso_iff_bijective _).mp hSB).1

section FirstCoordinate

open scoped Topology.Homotopy

private theorem suspendFirstLoop_homotopic {X : BasedSpace.{u}} {d : ℕ}
    {a b : CubicalLoop d X} (h : GenLoop.Homotopic a b) :
    GenLoop.Homotopic (suspendFirstLoop a) (suspendFirstLoop b) := by
  obtain ⟨H⟩ := h
  have ht : Continuous (Fin.tail : (Fin (d + 1) → I) → (Fin d → I)) :=
    continuous_pi fun i => continuous_apply i.succ
  let K : C(I × (Fin (d + 1) → I), suspension X) :=
    ⟨fun p => suspMk X (p.2 0) (H (p.1, Fin.tail p.2)),
      by
        have hs : Continuous (Prod.snd : I × (Fin (d + 1) → I) → (Fin (d + 1) → I)) :=
          continuous_snd
        exact (continuous_suspMk X).comp
          (((continuous_apply (0 : Fin (d + 1))).comp hs).prodMk
            (H.continuous.comp (continuous_fst.prodMk (ht.comp hs))))⟩
  refine ⟨⟨⟨K, ?_, ?_⟩, ?_⟩⟩
  · intro v
    change suspMk X (v 0) (H (0, Fin.tail v)) = suspMk X (v 0) (a (Fin.tail v))
    exact congrArg (suspMk X (v 0)) (H.apply_zero (Fin.tail v))
  · intro v
    change suspMk X (v 0) (H (1, Fin.tail v)) = suspMk X (v 0) (b (Fin.tail v))
    exact congrArg (suspMk X (v 0)) (H.apply_one (Fin.tail v))
  · rintro t v ⟨i, hi⟩
    change suspMk X (v 0) (H (t, Fin.tail v)) = suspendFirstLoop a v
    rw [GenLoop.boundary _ _ ⟨i, hi⟩]
    refine Fin.cases ?_ (fun k => ?_) i hi
    · intro h
      exact suspMk_eq_point (h.imp_right Or.inl)
    · intro hk
      have hb : Fin.tail v ∈ (Cube.boundary (Fin d)) := ⟨k, hk⟩
      exact suspMk_eq_point (Or.inr (Or.inr ((H.eq_fst t hb).trans (GenLoop.boundary a _ hb))))

private theorem suspendFirstLoop_apply {X : BasedSpace.{u}} {d : ℕ}
    (a : CubicalLoop d X) (v : Fin (d + 1) → I) :
    suspendFirstLoop a v = suspMk X (v 0) (a (Fin.tail v)) := rfl

private theorem suspendFirstLoop_transAt {X : BasedSpace.{u}} {d : ℕ}
    (i : Fin d) (a b : CubicalLoop d X) :
    suspendFirstLoop (GenLoop.transAt i a b) =
      GenLoop.transAt i.succ (suspendFirstLoop a) (suspendFirstLoop b) := by
  apply GenLoop.ext
  intro v
  have hv (z : I) : Function.update v i.succ z 0 = v 0 :=
    Function.update_of_ne (Fin.succ_ne_zero i).symm _ _
  by_cases h : (v i.succ : ℝ) ≤ (2 : ℝ)⁻¹
  all_goals
    simp [GenLoop.transAt, GenLoop.copy, suspendFirstLoop_apply, hv, Fin.tail, h]

/-- Suspension with the outer parameter first on cubical homotopy groups. -/
def suspendFirstPi (X : BasedSpace.{u}) (n : ℕ) :
    HomotopyGroup.Pi (n + 2) X X.point →*
      HomotopyGroup.Pi ((n + 1) + 2) (suspension X) (suspension X).point where
  toFun := Quotient.map suspendFirstLoop (fun _ _ h => suspendFirstLoop_homotopic h)
  map_one' := by
    rw [HomotopyGroup.one_def, HomotopyGroup.one_def]
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ (fun _ => suspMk_eq_point (Or.inr (Or.inr rfl)))
  map_mul' := by
    intro x y
    refine Quotient.inductionOn₂ x y (fun a b => ?_)
    let i : Fin (n + 2) := 0
    let ka : HomotopyGroup.Pi (n + 2) X X.point := Quotient.mk' a
    let kb : HomotopyGroup.Pi (n + 2) X X.point := Quotient.mk' b
    let k : HomotopyGroup.Pi (n + 2) X X.point →
        HomotopyGroup.Pi ((n + 1) + 2) (suspension X) (suspension X).point :=
      Quotient.map suspendFirstLoop (fun _ _ h => suspendFirstLoop_homotopic h)
    change k (ka * kb) = k ka * k kb
    have h₁ : ka * kb = ⟦GenLoop.transAt i b a⟧ := HomotopyGroup.mul_spec
    have h₂ : k ka * k kb =
        ⟦GenLoop.transAt i.succ (suspendFirstLoop b) (suspendFirstLoop a)⟧ :=
      HomotopyGroup.mul_spec
    rw [h₁, h₂]
    exact congrArg Quotient.mk' (suspendFirstLoop_transAt i b a)

/-- First-coordinate suspension commutes with the last-coordinate
stabilization when the stages of the two diagrams are aligned. -/
theorem suspendFirstLoop_stabilize (E : Spectrum.{u}) (n : ℕ) {d : ℕ}
    (a : CubicalLoop d (E.stage n)) :
    suspendFirstLoop (mapLoop (E.structureMap n) (suspendLoop a)) =
      mapLoop ((suspendedSpectrum E).structureMap n) (suspendLoop (suspendFirstLoop a)) := by
  apply GenLoop.ext
  intro v
  change suspMk _ (v 0) (E.structureMap n
      (suspMk _ (Fin.tail v (Fin.last d)) (a (Fin.init (Fin.tail v))))) =
    (suspendedSpectrum E).structureMap n
      (suspMk _ (v (Fin.last (d + 1))) (suspMk _ (Fin.init v 0) (a (Fin.tail (Fin.init v)))))
  rw [Fin.tail_init_eq_init_tail]
  rfl

end FirstCoordinate

section RelativeLifting

open scoped Topology.Homotopy
open JointGeometry.RelativeExcision (appendTime mapFiber)
open JointGeometry.RelativeExcision.Specs (collapsePi collapseLoop fiber)
open private curryAbsolute from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeExcision

/-- The two initial edges of a based square with constant opposite edges
give homotopic loops on adjoining the edge parameter as a last coordinate. -/
private theorem cubical_homotopy_of_square {X : BasedSpace.{u}} {d : ℕ}
    {a b : CubicalLoop (d + 1) X} (K : C((I × (Fin d → I)) × I, X))
    (ha : ∀ v t, K ((0, v), t) = a (Fin.snoc v t))
    (hb : ∀ v s, K ((s, v), 0) = b (Fin.snoc v s))
    (htop : ∀ v s, K ((s, v), 1) = X.point)
    (hright : ∀ v t, K ((1, v), t) = X.point)
    (hside : ∀ v ∈ Cube.boundary (Fin d), ∀ s t, K ((s, v), t) = X.point) :
    GenLoop.Homotopic a b := by
  let r : C(Fin (d + 1) → I, I) := ⟨fun v => v (Fin.last d), continuous_apply _⟩
  have hs (v : Fin (d + 1) → I) : Fin.snoc (Fin.init v) (r v) = v :=
    Fin.snoc_init_self v
  let diag : CubicalLoop (d + 1) X := ⟨
    ⟨fun v => K ((r v, Fin.init v), r v), K.continuous.comp
      ((r.continuous.prodMk (continuous_init d)).prodMk r.continuous)⟩,
    by
      rintro v ⟨i, hi⟩
      change K ((r v, Fin.init v), r v) = X.point
      rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
      · exact hside _ ⟨k, hi⟩ _ _
      · change r v = 0 ∨ r v = 1 at hi
        rcases hi with h | h
        · rw [h, ha, ← h, hs]
          exact GenLoop.boundary a _ ⟨Fin.last d, Or.inl h⟩
        · rw [h, htop]⟩
  have hc (e : CubicalLoop (d + 1) X)
      (h : ∀ v t, K ((0, v), t) = e (Fin.snoc v t)) :
      GenLoop.Homotopic e diag := by
    let P : C(I × (Fin (d + 1) → I), X) :=
      ⟨fun p => K ((p.1 * r p.2, Fin.init p.2), r p.2),
        K.continuous.comp
          (((continuous_fst.mul (r.continuous.comp continuous_snd)).prodMk
            ((continuous_init d).comp continuous_snd)).prodMk
            (r.continuous.comp continuous_snd))⟩
    refine ⟨⟨⟨P, ?_, ?_⟩, ?_⟩⟩
    · intro v
      change K ((0 * r v, Fin.init v), r v) = e v
      rw [zero_mul, h, hs]
    · intro v
      change K ((1 * r v, Fin.init v), r v) = K ((r v, Fin.init v), r v)
      rw [one_mul]
    · rintro s v ⟨i, hi⟩
      change K ((s * r v, Fin.init v), r v) = e v
      rw [GenLoop.boundary e _ ⟨i, hi⟩]
      rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
      · exact hside _ ⟨k, hi⟩ _ _
      · change r v = 0 ∨ r v = 1 at hi
        rcases hi with hr | hr
        · rw [hr, mul_zero, h, ← hr, hs]
          exact GenLoop.boundary e _ ⟨Fin.last d, Or.inl hr⟩
        · rw [hr, htop]
  have hd : GenLoop.Homotopic b diag := by
    let P : C(I × (Fin (d + 1) → I), X) :=
      ⟨fun p => K ((r p.2, Fin.init p.2), p.1 * r p.2),
        K.continuous.comp
          (((r.continuous.comp continuous_snd).prodMk
            ((continuous_init d).comp continuous_snd)).prodMk
            (continuous_fst.mul (r.continuous.comp continuous_snd)))⟩
    refine ⟨⟨⟨P, ?_, ?_⟩, ?_⟩⟩
    · intro v
      change K ((r v, Fin.init v), 0 * r v) = b v
      rw [zero_mul, hb, hs]
    · intro v
      change K ((r v, Fin.init v), 1 * r v) = K ((r v, Fin.init v), r v)
      rw [one_mul]
    · rintro s v ⟨i, hi⟩
      change K ((r v, Fin.init v), s * r v) = b v
      rw [GenLoop.boundary b _ ⟨i, hi⟩]
      rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
      · exact hside _ ⟨k, hi⟩ _ _
      · change r v = 0 ∨ r v = 1 at hi
        rcases hi with hr | hr
        · rw [hr, mul_zero, hb, ← hr, hs]
          exact GenLoop.boundary b _ ⟨Fin.last d, Or.inl hr⟩
        · rw [hr, hright]
  exact (hc a ha).trans hd.symm

/-- Injectivity of the relative collapse comparison makes the ambient
quotient map exact on the relevant homotopy group. -/
theorem exact_piMap_of_collapse_injective {A X Y : BasedSpace.{u}}
    (j : BasedMap A X) (q : BasedMap X Y) (hq : ∀ a, q (j a) = Y.point) (n : ℕ)
    (hinj : Function.Injective (collapsePi j q hq n)) :
    Function.MulExact (piMap j n) (piMap q n) := by
  intro x
  refine Quotient.inductionOn x (fun p => ?_)
  constructor
  · intro h
    let c : BasedMap (fiber (BasedMap.const zeroSpace X)) (fiber j) :=
      mapFiber (BasedMap.const zeroSpace A) (BasedMap.id X) (fun _ => j.point_eq.symm)
    let g := mapLoop c (curryAbsolute p)
    have hcollapse : collapseLoop j q hq g = mapLoop q p := by
      apply GenLoop.ext
      intro v
      change q (p (Fin.snoc (Fin.init v) (v (Fin.last (n + 1))))) = q (p v)
      rw [Fin.snoc_init_self]
    let gclass : HomotopyGroup.Pi (n + 1) (fiber j) (fiber j).point := ⟦g⟧
    have hrel : gclass = 1 := by
      apply hinj
      refine Eq.trans ?_ (map_one (collapsePi j q hq n)).symm
      exact (congrArg Quotient.mk' hcollapse).trans h
    have heq : (Quotient.mk' g) = Quotient.mk' GenLoop.const :=
      hrel.trans HomotopyGroup.one_def
    obtain ⟨H⟩ := Quotient.exact heq
    have hbase (s : I) (v : Fin (n + 1) → I) (hv : v ∈ Cube.boundary (Fin (n + 1))) :
        H (s, v) = (fiber j).point := (H.eq_fst s hv).trans (GenLoop.boundary g v hv)
    let π : BasedMap (fiber j) A := JointGeometry.RelativeExcision.projectFiber j
    have hstart (v : Fin (n + 1) → I) : π (H (0, v)) = A.point := by
      exact (congrArg π (H.apply_zero v)).trans rfl
    have hend (v : Fin (n + 1) → I) : H (1, v) = (fiber j).point :=
      H.apply_one v
    let w : CubicalLoop (n + 2) A := ⟨
      ⟨fun v => π (H (v (Fin.last (n + 1)), Fin.init v)),
       π.hom.continuous.comp (H.continuous.comp
         ((continuous_apply _).prodMk (continuous_init _)))⟩,
      by
        rintro v ⟨i, hi⟩
        change π (H (v (Fin.last (n + 1)), Fin.init v)) = A.point
        rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
        · rw [hbase _ _ ⟨k, hi⟩, π.point_eq]
        · rcases hi with h | h
          · rw [h, hstart]
          · rw [h, hend, π.point_eq]⟩
    let eval : C((fiber j) × I, X) :=
      ⟨fun z => z.1.val.2 z.2,
        continuous_eval.comp
          ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk
            continuous_snd)⟩
    let K := eval.comp (H.toContinuousMap.prodMap (ContinuousMap.id I))
    have ht : GenLoop.Homotopic p (mapLoop j w) := by
      apply cubical_homotopy_of_square K
      · intro v t
        change eval (H (0, v), t) = _
        rw [H.apply_zero]
        rfl
      · intro v s
        change eval (H (s, v), 0) = j (w (Fin.snoc v s))
        refine (H (s, v)).property.1.trans ?_
        let z : Fin (n + 2) → I := Fin.snoc v s
        have hz₁ : z (Fin.last (n + 1)) = s := by simp [z]
        have hz₂ : Fin.init z = v := by simp [z]
        change j (π (H (s, v))) = j (π (H (z (Fin.last (n + 1)), Fin.init z)))
        rw [hz₁, hz₂]
      · intro v s
        exact (H (s, v)).property.2
      · intro v t
        change eval (H (1, v), t) = _
        rw [hend]
        rfl
      · intro v hv s t
        change eval (H (s, v), t) = _
        rw [hbase _ _ hv]
        rfl
    exact ⟨⟦w⟧, Quotient.sound ht.symm⟩
  · rintro ⟨a, ha⟩
    revert ha
    refine Quotient.inductionOn a (fun w hw => ?_)
    rw [← hw, HomotopyGroup.one_def]
    apply congrArg Quotient.mk'
    apply GenLoop.ext
    intro v
    exact hq (w v)

end RelativeLifting

section OneStepLifting

open scoped Topology.Homotopy
open JointGeometry.SpaceCofibers.Specs (coneBoundary)
open private pushConeTime continuous_pushConeTime pushConeTime_zero
  pushConeTime_one pushConeTime_base pushConeTime_tip
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

private def coneSuspensionHomotopy {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    C(I × mappingCone f, suspension Y) :=
  let A : C(I × Y, suspension Y) :=
    ⟨fun z => suspMk Y z.1 z.2, continuous_suspMk Y⟩
  let B : C(I × (I × X), suspension Y) := A.comp
    ⟨fun z => (pushConeTime z.1 z.2.1, f z.2.2),
      (continuous_pushConeTime.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (f.hom.continuous.comp (continuous_snd.comp continuous_snd))⟩
  let P : C((I × Y) ⊕ (I × (I × X)), suspension Y) :=
    ⟨Sum.elim A B, continuous_sum_dom.mpr ⟨A.continuous, B.continuous⟩⟩
  liftInterval (P.comp ⟨Homeomorph.prodSumDistrib, Homeomorph.prodSumDistrib.continuous⟩)
    (r := coneRel f) (by
      intro s a b h
      cases h with
      | bottom x =>
        change suspMk Y (pushConeTime s 0) (f x) = suspMk Y s (f x)
        rw [pushConeTime_base]
      | top x =>
        change suspMk Y (pushConeTime s 1) (f x) = suspMk Y s Y.point
        rw [pushConeTime_tip, suspMk_eq_point (Or.inr (Or.inl rfl)),
          suspMk_eq_point (Or.inr (Or.inr rfl))]
      | base t =>
        change suspMk Y (pushConeTime s t) (f X.point) = suspMk Y s Y.point
        rw [f.point_eq, suspMk_eq_point (Or.inr (Or.inr rfl)),
          suspMk_eq_point (Or.inr (Or.inr rfl))])

private theorem coneSuspensionHomotopy_zero {X Y : BasedSpace.{u}} (f : BasedMap X Y)
    (z : mappingCone f) :
    coneSuspensionHomotopy f (0, z) = suspMap f (coneBoundary f z) := by
  refine Quot.inductionOn z ?_
  rintro (y | ⟨t, x⟩)
  · change suspMk Y 0 y = suspMap f (suspension X).point
    rw [suspMk_eq_point (Or.inl rfl), BasedMap.point_eq]
  · change suspMk Y (pushConeTime 0 t) (f x) = suspMk Y t (f x)
    rw [pushConeTime_zero]

private theorem coneSuspensionHomotopy_one {X Y : BasedSpace.{u}} (f : BasedMap X Y)
    (z : mappingCone f) :
    coneSuspensionHomotopy f (1, z) = (suspension Y).point := by
  refine Quot.inductionOn z ?_
  rintro (y | ⟨t, x⟩)
  · exact suspMk_eq_point (Or.inr (Or.inl rfl))
  · change suspMk Y (pushConeTime 1 t) (f x) = _
    rw [pushConeTime_one]
    exact suspMk_eq_point (Or.inr (Or.inl rfl))

/-- A class killed by the inclusion into a mapping cone lifts along the original
map after one suspension. This holds before any connectivity hypotheses. -/
theorem suspendLoop_lifts_of_cone_null {X Y : BasedSpace.{u}} (f : BasedMap X Y)
    {d : ℕ} (p : CubicalLoop d Y)
    (hp : GenLoop.Homotopic (mapLoop (coneInclusion f) p) GenLoop.const) :
    ∃ a : CubicalLoop (d + 1) (suspension X),
      GenLoop.Homotopic (mapLoop (suspMap f) a) (suspendLoop p) := by
  obtain ⟨H⟩ := hp
  let Q := coneBoundary f
  have hbase (t : I) (v : Fin d → I) (hv : v ∈ Cube.boundary (Fin d)) :
      H (t, v) = (mappingCone f).point :=
    (H.eq_fst t hv).trans (GenLoop.boundary (mapLoop (coneInclusion f) p) _ hv)
  let a : CubicalLoop (d + 1) (suspension X) :=
    ⟨⟨fun v => Q (H (v (Fin.last d), Fin.init v)),
        Q.hom.continuous.comp (H.continuous.comp
          ((continuous_apply _).prodMk (continuous_init d)))⟩,
      by
        rintro v ⟨i, hi⟩
        change Q (H (v (Fin.last d), Fin.init v)) = _
        rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
        · rw [hbase _ _ ⟨k, hi⟩, Q.point_eq]
        · rcases hi with h | h
          · rw [h, H.apply_zero]
            rfl
          · rw [h, H.apply_one]
            exact Q.point_eq⟩
  let G := coneSuspensionHomotopy f
  let K : C((I × (Fin d → I)) × I, suspension Y) :=
    G.comp ((ContinuousMap.snd : C((I × (Fin d → I)) × I, I)).prodMk
      (H.toContinuousMap.comp ContinuousMap.fst))
  refine ⟨a, (cubical_homotopy_of_square (a := suspendLoop p)
    (b := mapLoop (suspMap f) a) K ?_ ?_ ?_ ?_ ?_).symm⟩
  · intro v t
    change G (t, H (0, v)) = suspendLoop p (Fin.snoc v t)
    rw [suspendLoop_apply, Fin.snoc_last, Fin.init_snoc, H.apply_zero]
    rfl
  · intro v s
    let w : Fin (d + 1) → I := Fin.snoc v s
    have hw₁ : w (Fin.last d) = s := by simp [w]
    have hw₂ : Fin.init w = v := by simp [w]
    change G (0, H (s, v)) = suspMap f (Q (H (w (Fin.last d), Fin.init w)))
    rw [hw₁, hw₂]
    exact coneSuspensionHomotopy_zero f _
  · intro v s
    exact coneSuspensionHomotopy_one f _
  · intro v t
    change G (t, H (1, v)) = _
    rw [H.apply_one]
    exact suspMk_eq_point (Or.inr (Or.inr rfl))
  · intro v hv s t
    change G (t, H (s, v)) = _
    rw [hbase _ _ hv]
    exact suspMk_eq_point (Or.inr (Or.inr rfl))

/-- Exactness at the target of a strict spectrum map. The next transition
carries an unstable kernel representative to an actual image. -/
theorem stableCofiber_exact_at_target {E F : Spectrum.{u}} (f : E ⟶ F) (j : ℤ) :
    Function.Exact (stablePiMap f j) (stablePiMap (cofiberInclusion f) j) := by
  apply exact_colimMap_of_eventual_lift
  · intro n x
    let D := stablePiNatTrans (f ≫ cofiberInclusion f) j
    have hn : (stablePiNatTrans f j).app n ≫ (stablePiNatTrans (cofiberInclusion f) j).app n =
        D.app n := by
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      rintro ⟨p⟩
      apply congrArg Quotient.mk'
      exact GenLoop.ext _ _ (fun _ => rfl)
    change ((stablePiNatTrans f j).app n ≫ (stablePiNatTrans (cofiberInclusion f) j).app n) x = _
    rw [hn]
    exact congrArg Additive.ofMul (piMap_eq_one_of_nullhomotopic _
      (nullhomotopic_of_exactAt (JointGeometry.SpaceCofibers.mappingConeExact
        (f.level (tailStart j + n)))) (excessDegree j + n) (Additive.toMul x))
  · intro n x hx
    let d := excessDegree j + n
    let l := tailStart j + n
    obtain ⟨p, hp⟩ := Quotient.mk_surjective (Additive.toMul x)
    have hh : GenLoop.Homotopic (mapLoop (coneInclusion (f.level l)) p) GenLoop.const := by
      have hx' : piMap (coneInclusion (f.level l)) d (Additive.toMul x) = 1 :=
        congrArg Additive.toMul hx
      have hq : Quotient.mk' (mapLoop (coneInclusion (f.level l)) p) =
          Quotient.mk' GenLoop.const :=
        (congrArg (piMap (coneInclusion (f.level l)) d) hp).trans
          (hx'.trans HomotopyGroup.one_def)
      exact Quotient.exact hq
    obtain ⟨a, ha⟩ := suspendLoop_lifts_of_cone_null (f.level l) p hh
    let y : (stablePiDiagram E j).obj (n + 1) := Additive.ofMul
      (⟦mapLoop (E.structureMap l) a⟧ :
        HomotopyGroup.Pi (d + 3) (E.stage (l + 1)) (E.stage (l + 1)).point)
    refine ⟨n + 1, homOfLE (Nat.le_succ n), y, ?_⟩
    simp only [stablePiDiagram, Functor.ofSequence_map_homOfLE_succ]
    have hcomm : mapLoop (f.level (l + 1)) (mapLoop (E.structureMap l) a) =
        mapLoop (F.structureMap l) (mapLoop (suspMap (f.level l)) a) := by
      apply GenLoop.ext
      intro v
      change f.level (l + 1) (E.structureMap l (a v)) =
        F.structureMap l (suspMap (f.level l) (a v))
      refine Quot.inductionOn (a v) ?_
      rintro ⟨t, z⟩
      exact f.commute l t z
    have hs : GenLoop.Homotopic
        (mapLoop (f.level (l + 1)) (mapLoop (E.structureMap l) a))
        (mapLoop (F.structureMap l) (suspendLoop p)) :=
      hcomm.symm ▸ mapLoop_homotopic (F.structureMap l) ha
    exact (congrArg Additive.ofMul (Quotient.sound hs)).trans
      (congrArg (fun z : HomotopyGroup.Pi (d + 2) (F.stage l) (F.stage l).point =>
        Additive.ofMul ((piMap (F.structureMap l) (d + 1)).comp (suspendPi (F.stage l) d) z)) hp)

end OneStepLifting

section CofiberRotation

open scoped Topology.Homotopy
open JointGeometry.SpaceCofibers.Specs (coneBoundary HasBasedInverse)
open private coneHomotopyFamily coneHomotopyFamily_inclusion coneHomotopyFamily_zero
  pushConeTime continuous_pushConeTime pushConeTime_zero pushConeTime_one pushConeTime_base
  pushConeTime_tip from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

private def collapseConeOfInclusion {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    BasedMap (mappingCone (coneInclusion f)) (suspension X) where
  hom :=
    ⟨Quot.lift (Sum.elim (coneBoundary f) (fun _ => (suspension X).point)) (by
        intro p q h
        cases h <;> rfl),
      continuous_quot_lift _ (continuous_sum_dom.mpr
        ⟨(coneBoundary f).hom.continuous, continuous_const⟩)⟩
  point_eq := rfl

/-- The cone of the level cone inclusion collapses to the level suspension. -/
def cofiberOfInclusion {E F : Spectrum.{u}} (f : E ⟶ F) :
    mappingCofiber (cofiberInclusion f) ⟶ suspendedSpectrum E where
  level n := collapseConeOfInclusion (f.level n)
  commute n t z := by
    refine Quot.inductionOn z ?_
    rintro (y | ⟨s, x⟩)
    · exact (cofiberBoundary f).commute n t y
    · change (suspension (E.stage (n + 1))).point =
        (suspendedSpectrum E).structureMap n
          (suspMk (suspension (E.stage n)) t (suspension (E.stage n)).point)
      have h : suspMk (suspension (E.stage n)) t (suspension (E.stage n)).point =
          (suspension ((suspendedSpectrum E).stage n)).point :=
        suspMk_eq_point (Or.inr (Or.inr rfl))
      exact ((congrArg ((suspendedSpectrum E).structureMap n) h).trans
        ((suspendedSpectrum E).structureMap n).point_eq).symm

/-- The collapse of the contractible cone on the target has a based homotopy inverse. -/
private theorem collapseConeOfInclusion_inverse {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    HasBasedInverse (collapseConeOfInclusion f) := by
  let i := coneInclusion f
  let T := mappingCone i
  let a := coneInclusion i
  let B := coneCylinder i
  let r := collapseConeOfInclusion f
  have h₀ (y : Y) : B (0, y) = a (i y) := coneCylinder_zero i y
  have hpoint (s : I) : B (s, Y.point) = T.point := coneCylinder_point i s
  let G := coneHomotopyFamily f a B h₀ hpoint
  let b : BasedMap (suspension X) T :=
    suspDesc (G.comp ((ContinuousMap.const _ 1).prodMk (coneCylinder f))) (by
      rintro ⟨t,x⟩ (ht | ht | hx)
      · change G (1, coneCylinder f (t,x)) = _
        change t = 0 at ht
        rw [ht, coneCylinder_zero]
        exact coneCylinder_one i _
      · change G (1, coneCylinder f (t,x)) = _
        change t = 1 at ht
        rw [ht, coneCylinder_one]
        exact hpoint 1
      · change G (1, coneCylinder f (t,x)) = _
        change x = X.point at hx
        rw [hx, coneCylinder_point]
        exact hpoint 1)
  let J : C(I × (I × Y), T) := B.comp
    ⟨fun z => (pushConeTime z.1 z.2.1, z.2.2), (continuous_pushConeTime.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)⟩
  let P : C((I × mappingCone f) ⊕ (I × (I × Y)), T) :=
    ⟨Sum.elim G J, continuous_sum_dom.mpr ⟨G.continuous, J.continuous⟩⟩
  let H : C(I × T, T) :=
    liftInterval (P.comp ⟨Homeomorph.prodSumDistrib, Homeomorph.prodSumDistrib.continuous⟩)
      (r := coneRel i) (by
        intro s _ _ h
        cases h with
        | bottom y =>
          change B (pushConeTime s 0, y) = B (s, y)
          rw [pushConeTime_base]
        | top y =>
          change B (pushConeTime s 1, y) = B (s, Y.point)
          rw [pushConeTime_tip, coneCylinder_one, hpoint]
        | base t =>
          change B (pushConeTime s t, Y.point) = B (s, Y.point)
          rw [hpoint, hpoint])
  have Hzero (z : T) : H (0, z) = z := by
    refine Quot.inductionOn z ?_
    rintro (y | ⟨t, x⟩)
    · exact coneHomotopyFamily_zero f a B h₀ hpoint y
    · change B (pushConeTime 0 t, x) = B (t, x)
      rw [pushConeTime_zero]
  have Hone (z : T) : H (1, z) = b (r z) := by
    refine Quot.inductionOn z ?_
    rintro (y | ⟨t, x⟩)
    · refine Quot.inductionOn y ?_
      rintro (y | ⟨s, z⟩)
      · change B (1, y) = b (suspension X).point
        exact (coneCylinder_one i y).trans b.point_eq.symm
      · rfl
    · change B (pushConeTime 1 t, x) = b (suspension X).point
      rw [pushConeTime_one, coneCylinder_one, b.point_eq]
  have Hpoint (s : I) : H (s, T.point) = T.point := hpoint s
  refine ⟨b, ContinuousMap.HomotopicRel.symm ⟨⟨⟨H, Hzero, Hone⟩, ?_⟩⟩, ?_⟩
  · intro t z hz
    obtain rfl := mem_singleton_iff.mp hz
    exact Hpoint t
  · let K : C(I × suspension X, suspension X) :=
      liftInterval (r.hom.comp (H.comp (ContinuousMap.fst.prodMk
        (a.hom.comp ((coneCylinder f).comp ContinuousMap.snd)))))
        (r := collapseRel fun p : I × X => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point)
        (by
          have hz (s : I) (p : I × X)
              (hp : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point) :
              r (H (s, a (coneCylinder f p))) = (suspension X).point := by
            obtain ⟨t,x⟩ := p
            rcases hp with ht | ht | hx
            · change t = 0 at ht
              subst t
              rw [coneCylinder_zero]
              rfl
            · change t = 1 at ht
              subst t
              rw [coneCylinder_one, a.point_eq, Hpoint, r.point_eq]
            · change x = X.point at hx
              subst x
              rw [coneCylinder_point, a.point_eq, Hpoint, r.point_eq]
          exact fun s p q h => (hz s p h.1).trans (hz s q h.2).symm)
    refine ContinuousMap.HomotopicRel.symm ⟨⟨⟨K, ?_, ?_⟩, ?_⟩⟩
    · intro z
      refine Quot.inductionOn z ?_
      rintro ⟨t, x⟩
      change r (H (0, a (coneCylinder f (t, x)))) = suspMk X t x
      rw [Hzero]
      rfl
    · intro z
      refine Quot.inductionOn z ?_
      rintro ⟨t, x⟩
      change r (H (1, a (coneCylinder f (t, x)))) = r (b (suspMk X t x))
      rw [Hone]
      rfl
    · intro s z hz
      obtain rfl := mem_singleton_iff.mp hz
      change r (H (s, a (coneCylinder f (0, X.point)))) = (suspension X).point
      rw [coneCylinder_point, a.point_eq, Hpoint, r.point_eq]

end CofiberRotation

private theorem piMap_bijective_of_basedInverse {X Y : BasedSpace.{u}} (f : BasedMap X Y)
    (hf : JointGeometry.SpaceCofibers.Specs.HasBasedInverse f) (d : ℕ) :
    Function.Bijective (piMap f d) := by
  obtain ⟨g, h₁, h₂⟩ := hf
  have he {A B C : BasedSpace.{u}} (a : BasedMap A B) (b : BasedMap B C)
      (z : HomotopyGroup.Pi (d + 2) A A.point) :
      piMap b d (piMap a d z) = piMap (b.comp a) d z := by
    refine Quotient.inductionOn z (fun p => ?_)
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ (fun _ => rfl)
  have hid (A : BasedSpace.{u}) (z : HomotopyGroup.Pi (d + 2) A A.point) :
      piMap (BasedMap.id A) d z = z := by
    refine Quotient.inductionOn z (fun p => ?_)
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ (fun _ => rfl)
  have left : Function.LeftInverse (piMap g d) (piMap f d) := fun x =>
    (he f g x).trans (congrFun (congrArg DFunLike.coe (piMap_of_homotopy _ _ h₁ d)) x
      |>.trans (hid X x))
  have right : Function.RightInverse (piMap g d) (piMap f d) := fun y =>
    (he g f y).trans (congrFun (congrArg DFunLike.coe (piMap_of_homotopy _ _ h₂ d)) y
      |>.trans (hid Y y))
  exact ⟨left.injective, right.surjective⟩

/-- The first rotation is a level homotopy equivalence and hence a stable equivalence. -/
theorem cofiberOfInclusion_stableEquivalence {E F : Spectrum.{u}} (f : E ⟶ F) :
    stableEquivalence (cofiberOfInclusion f) := by
  intro j
  let η := stablePiNatTrans (cofiberOfInclusion f) j
  have (n : ℕ) : IsIso (η.app n) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      (piMap_bijective_of_basedInverse _ (collapseConeOfInclusion_inverse
        (f.level (tailStart j + n))) (excessDegree j + n))
  let := NatIso.isIso_of_isIso_app η
  exact Functor.map_isIso colim η

/-- Exactness at the actual level mapping cone follows by applying exactness
at the target to the cone inclusion and collapsing its next cone. -/
theorem stableCofiber_exact_at_cone {E F : Spectrum.{u}} (f : E ⟶ F) (j : ℤ) :
    Function.Exact (stablePiMap (cofiberInclusion f) j) (stablePiMap (cofiberBoundary f) j) := by
  let r := cofiberOfInclusion f
  let T := stablePiFunctor j
  have hr : IsIso (T.map r) := cofiberOfInclusion_stableEquivalence f j
  have he : cofiberInclusion (cofiberInclusion f) ≫ r = cofiberBoundary f :=
    SpectrumMap.ext (fun _ _ => rfl)
  have he' : T.map (cofiberInclusion (cofiberInclusion f)) ≫ T.map r =
      T.map (cofiberBoundary f) := by rw [← Functor.map_comp, he]
  have hx := Function.Exact.comp_injective (T.map r).hom
    (stableCofiber_exact_at_target (cofiberInclusion f) j)
    ((ConcreteCategory.isIso_iff_bijective _).mp hr).1 (map_zero (T.map r).hom)
  intro x
  have heval := ConcreteCategory.congr_hom he' x
  exact (Iff.of_eq (congrArg (fun z => z = 0) heval.symm)).trans (hx x)

section LastTerm

open scoped Topology.Homotopy
open JointGeometry.SpaceCofibers.Specs (coneBoundary)
open private clamp continuous_clamp clamp_eq clamp_zero clamp_coe clamp_one
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

private def reverseSuspension (X : BasedSpace.{u}) : BasedMap (suspension X) (suspension X) :=
  suspDesc ⟨fun p => suspMk X (unitInterval.symm p.1) p.2,
    (continuous_suspMk X).comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      continuous_snd)⟩ (by
        rintro ⟨t,x⟩ (h | h | h)
        · change t = 0 at h
          exact suspMk_eq_point (Or.inr (Or.inl (h ▸ unitInterval.symm_zero)))
        · change t = 1 at h
          exact suspMk_eq_point (Or.inl (h ▸ unitInterval.symm_one))
        · exact suspMk_eq_point (Or.inr (Or.inr h)))

private def reverseSuspendedSpectrum (E : Spectrum.{u}) :
    suspendedSpectrum E ⟶ suspendedSpectrum E where
  level n := reverseSuspension (E.stage n)
  commute n t z := by
    refine Quot.inductionOn z ?_
    rintro ⟨s, x⟩
    rfl

private instance reverseSuspendedSpectrum_isIso (E : Spectrum.{u}) :
    IsIso (reverseSuspendedSpectrum E) := by
  have h : reverseSuspendedSpectrum E ≫ reverseSuspendedSpectrum E =
      𝟙 (suspendedSpectrum E) := by
    apply SpectrumMap.ext
    intro n z
    refine Quot.inductionOn z ?_
    rintro ⟨s, x⟩
    change suspMk _ (unitInterval.symm (unitInterval.symm s)) x = suspMk _ s x
    rw [unitInterval.symm_symm]
  exact ⟨⟨reverseSuspendedSpectrum E, h, h⟩⟩

private def coneFamily {X Y Z : BasedSpace.{u}} (f : BasedMap X Y)
    (onTarget : C(I × Y, Z)) (onCylinder : C(I × (I × X), Z))
    (h₀ : ∀ s x, onCylinder (s, 0, x) = onTarget (s, f x))
    (h₁ : ∀ s x, onCylinder (s, 1, x) = onTarget (s, Y.point))
    (hpt : ∀ s t, onCylinder (s, t, X.point) = onTarget (s, Y.point)) :
    C(I × mappingCone f, Z) :=
  let pieces : C((I × Y) ⊕ (I × (I × X)), Z) :=
    ⟨Sum.elim onTarget onCylinder, continuous_sum_dom.mpr
      ⟨onTarget.continuous, onCylinder.continuous⟩⟩
  liftInterval (pieces.comp ⟨Homeomorph.prodSumDistrib, Homeomorph.prodSumDistrib.continuous⟩)
    (r := coneRel f) (by
      intro s _ _ h
      cases h with
      | bottom x => exact h₀ s x
      | top x => exact h₁ s x
      | base t => exact hpt s t)

private theorem clamp_eq_zero_of_nonpos {x : ℝ} (h : x ≤ 0) : clamp x = 0 := by
  apply Subtype.ext
  change max 0 (min 1 x) = 0
  rw [min_eq_right (by linarith), max_eq_left h]

private theorem clamp_eq_one_of_one_le {x : ℝ} (h : 1 ≤ x) : clamp x = 1 := by
  apply Subtype.ext
  change max 0 (min 1 x) = 1
  rw [min_eq_left h, max_eq_right zero_le_one]

/-- The boundary of the first cone inclusion is the reflected suspension
of the original map, after collapsing the contractible cone. -/
private theorem rotatedBoundary_homotopy {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    (coneBoundary (coneInclusion f)).hom.HomotopicRel
      (((reverseSuspension Y).comp (suspMap f)).comp (collapseConeOfInclusion f)).hom
      {(mappingCone (coneInclusion f)).point} := by
  let A : C(I × Y, suspension Y) := ⟨fun z => suspMk Y z.1 z.2, continuous_suspMk Y⟩
  let B : C(I × (I × X), suspension Y) :=
    A.comp ⟨fun z => (clamp ((z.1 : ℝ) - (z.2.1 : ℝ)), f z.2.2),
      (continuous_clamp.comp (by fun_prop)).prodMk (f.hom.continuous.comp (by fun_prop))⟩
  let C : C(I × (I × Y), suspension Y) :=
    A.comp ⟨fun z => (clamp ((z.1 : ℝ) + (z.2.1 : ℝ)), z.2.2),
      (continuous_clamp.comp (by fun_prop)).prodMk (by fun_prop)⟩
  let G := coneFamily f A B (by
    intro s x
    change suspMk Y (clamp ((s : ℝ) - (0 : I).val)) (f x) = suspMk Y s (f x)
    change suspMk Y (clamp ((s : ℝ) - 0)) (f x) = suspMk Y s (f x)
    rw [sub_zero, clamp_coe]) (by
    intro s x
    change suspMk Y (clamp ((s : ℝ) - (1 : I).val)) (f x) = suspMk Y s Y.point
    rw [clamp_eq_zero_of_nonpos (by simpa using s.property.2)]
    exact (suspMk_eq_point (Or.inl rfl)).trans (suspMk_eq_point (Or.inr (Or.inr rfl))).symm)
    (by
      intro s t
      change suspMk Y _ (f X.point) = suspMk Y s Y.point
      rw [f.point_eq, suspMk_eq_point (Or.inr (Or.inr rfl)), suspMk_eq_point (Or.inr (Or.inr rfl))])
  let H := coneFamily (coneInclusion f) G C (by
    intro s y
    change suspMk Y (clamp ((s : ℝ) + (0 : I).val)) y = suspMk Y s y
    change suspMk Y (clamp ((s : ℝ) + 0)) y = suspMk Y s y
    rw [add_zero, clamp_coe]) (by
    intro s y
    change suspMk Y (clamp ((s : ℝ) + (1 : I).val)) y = suspMk Y s Y.point
    rw [clamp_eq_one_of_one_le (by simpa using s.property.1)]
    exact (suspMk_eq_point (Or.inr (Or.inl rfl))).trans
      (suspMk_eq_point (Or.inr (Or.inr rfl))).symm) (by
    intro s t
    change suspMk Y _ Y.point = suspMk Y s Y.point
    rw [suspMk_eq_point (Or.inr (Or.inr rfl)), suspMk_eq_point (Or.inr (Or.inr rfl))])
  refine ⟨⟨⟨H, ?_, ?_⟩, ?_⟩⟩
  · intro z
    refine Quot.inductionOn z ?_
    rintro (y | ⟨t,x⟩)
    · refine Quot.inductionOn y ?_
      rintro (y | ⟨t,x⟩)
      · exact suspMk_eq_point (Or.inl rfl)
      · change suspMk Y (clamp ((0 : I).val - t)) (f x) = (suspension Y).point
        rw [clamp_eq_zero_of_nonpos (by simpa using t.property.1)]
        exact suspMk_eq_point (Or.inl rfl)
    · change suspMk Y (clamp ((0 : I).val + t)) x = suspMk Y t x
      change suspMk Y (clamp (0 + (t : ℝ))) x = suspMk Y t x
      rw [zero_add, clamp_coe]
  · intro z
    refine Quot.inductionOn z ?_
    rintro (y | ⟨t,x⟩)
    · refine Quot.inductionOn y ?_
      rintro (y | ⟨t,x⟩)
      · change suspMk Y 1 y = ((reverseSuspension Y).comp (suspMap f)) (suspension X).point
        rw [BasedMap.point_eq]
        exact suspMk_eq_point (Or.inr (Or.inl rfl))
      · change suspMk Y (clamp ((1 : I).val - t)) (f x) = suspMk Y (unitInterval.symm t) (f x)
        exact congrArg (fun s => suspMk Y s (f x)) (clamp_coe (unitInterval.symm t))
    · change suspMk Y (clamp ((1 : I).val + t)) x =
        ((reverseSuspension Y).comp (suspMap f)) (suspension X).point
      rw [clamp_eq_one_of_one_le (by simpa using t.property.1), BasedMap.point_eq]
      exact suspMk_eq_point (Or.inr (Or.inl rfl))
  · intro s z hz
    obtain rfl := mem_singleton_iff.mp hz
    exact suspMk_eq_point (Or.inr (Or.inr rfl))

private theorem stablePiMap_of_level_homotopy {E F : Spectrum.{u}}
    (f g : E ⟶ F) (h : ∀ n, (f.level n).hom.HomotopicRel (g.level n).hom {(E.stage n).point})
    (j : ℤ) : stablePiMap f j = stablePiMap g j := by
  have hη : stablePiNatTrans f j = stablePiNatTrans g j := by
    apply NatTrans.ext
    funext n
    exact congrArg (fun p => AddCommGrpCat.ofHom p.toAdditive)
      (piMap_of_homotopy _ _ (h (tailStart j + n)) (excessDegree j + n))
  exact congrArg colimMap hη

/-- Exactness at the suspension term follows from the next cone triangle and
the reflected suspension description of its boundary. -/
theorem stableCofiber_exact_at_suspension {E F : Spectrum.{u}} (f : E ⟶ F) (j : ℤ) :
    Function.Exact (stablePiMap (cofiberBoundary f) j) (stablePiMap (suspendedMap f) j) := by
  let i := cofiberInclusion f
  let ii := cofiberInclusion i
  let r := cofiberOfInclusion f
  let S := stablePiFunctor j
  let rev := reverseSuspendedSpectrum F
  have hi : S.map ii ≫ S.map r = S.map (cofiberBoundary f) := by
    rw [← Functor.map_comp]
    congr 1
  have hb : S.map (cofiberBoundary i) = S.map r ≫ S.map (suspendedMap f) ≫ S.map rev := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact stablePiMap_of_level_homotopy _ _ (fun n => rotatedBoundary_homotopy (f.level n)) j
  have hr : IsIso (S.map r) := cofiberOfInclusion_stableEquivalence f j
  have hrev : IsIso (S.map rev) := S.map_isIso rev
  have hr' := (ConcreteCategory.isIso_iff_bijective _).mp hr
  have hrev' := ((ConcreteCategory.isIso_iff_bijective _).mp hrev).1
  intro y
  obtain ⟨x,rfl⟩ := hr'.2 y
  have hleft : S.map (cofiberBoundary i) x = 0 ↔ S.map (suspendedMap f) (S.map r x) = 0 := by
    rw [hb]
    simp only [ConcreteCategory.comp_apply]
    exact ⟨fun h => hrev' (h.trans (map_zero (S.map rev).hom).symm),
      fun h => h ▸ map_zero (S.map rev).hom⟩
  have hright : x ∈ range (S.map ii) ↔ S.map r x ∈ range (S.map (cofiberBoundary f)) := by
    rw [← hi]
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u,rfl⟩
    · rintro ⟨u,h⟩
      exact ⟨u, hr'.1 h⟩
  exact hleft.symm.trans ((stableCofiber_exact_at_cone i j x).trans hright)

theorem stableCofiberExact_conditional : Specs.Expected.stableCofiberExact.{u} := by
  intro E F f _ _ _ _ j
  exact ⟨stableCofiber_exact_at_target f.hom j, stableCofiber_exact_at_cone f.hom j,
    stableCofiber_exact_at_suspension f.hom j⟩

end LastTerm

section AlignedSuspension

/-- The homotopy groups of the level suspension in shifted degree, sampled
at exactly the same levels as the source stable homotopy diagram. -/
def alignedSuspensionDiagram (E : Spectrum.{u}) (j : ℤ) : ℕ ⥤ AddCommGrpCat.{u} :=
  let X (n : ℕ) := (suspendedSpectrum E).stage (tailStart j + n)
  Functor.ofSequence (X := fun n => AddCommGrpCat.of <| Additive <|
      HomotopyGroup.Pi ((excessDegree j + n + 1) + 2) (X n) (X n).point)
    (fun n => AddCommGrpCat.ofHom
      ((piMap ((suspendedSpectrum E).structureMap (tailStart j + n)) (excessDegree j + n + 2)).comp
        (suspendPi (X n) (excessDegree j + n + 1))).toAdditive)

/-- First-coordinate suspension gives a natural transformation on the
aligned stable diagrams. -/
def firstSuspensionNatTrans (E : Spectrum.{u}) (j : ℤ) :
    stablePiDiagram E j ⟶ alignedSuspensionDiagram E j :=
  NatTrans.ofSequence
    (fun n => AddCommGrpCat.ofHom
      (suspendFirstPi (E.stage (tailStart j + n)) (excessDegree j + n)).toAdditive) (by
        intro n
        simp only [stablePiDiagram, alignedSuspensionDiagram, Functor.ofSequence_map_homOfLE_succ]
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        rintro ⟨a⟩
        apply congrArg Quotient.mk'
        exact suspendFirstLoop_stabilize E (tailStart j + n) a)

/-- A pointwise interleaving with the successor transition suffices for a
natural transformation to induce a bijection of sequential colimits. -/
theorem colimMap_bijective_of_successor_interleaving
    {A B : ℕ ⥤ AddCommGrpCat.{u}} (f : A ⟶ B)
    (g : ∀ n : ℕ, B.obj n → A.obj (n + 1))
    (hgA : ∀ n x, g n (f.app n x) = A.map (homOfLE (Nat.le_succ n)) x)
    (hgB : ∀ n y, f.app (n + 1) (g n y) = B.map (homOfLE (Nat.le_succ n)) y) :
    Function.Bijective (colimMap f) := by
  let : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits.{u, u} _
  constructor
  · apply (injective_iff_map_eq_zero (colimMap f).hom).mpr
    intro x hx
    obtain ⟨n, y, rfl⟩ := Concrete.colimit_exists_rep A x
    have hy : colimit.ι B n (f.app n y) = colimit.ι B n 0 := by
      rw [map_zero]
      exact (ConcreteCategory.congr_hom (ι_colimMap f n) y).symm.trans hx
    obtain ⟨m, s, _, hs⟩ := Concrete.colimit_exists_of_rep_eq B (f.app n y) 0 hy
    have hz : f.app m (A.map s y) = f.app m 0 := by
      rw [← ConcreteCategory.comp_apply, f.naturality, ConcreteCategory.comp_apply, hs, map_zero, map_zero]
    have hstep := congrArg (g m) hz
    rw [hgA, hgA, map_zero] at hstep
    have h : colimit.ι A (m + 1) (A.map (homOfLE (Nat.le_succ m)) (A.map s y)) = 0 := by
      rw [hstep, map_zero]
    rwa [← ConcreteCategory.comp_apply, colimit.w, ← ConcreteCategory.comp_apply, colimit.w] at h
  · intro y
    obtain ⟨n, x, rfl⟩ := Concrete.colimit_exists_rep B y
    refine ⟨colimit.ι A (n + 1) (g n x), ?_⟩
    rw [← ConcreteCategory.comp_apply, ι_colimMap, ConcreteCategory.comp_apply, hgB,
      ← ConcreteCategory.comp_apply, colimit.w]

open scoped Topology.Homotopy

private def lastToFirst (d : ℕ) : C((Fin (d + 1) → I), (Fin (d + 1) → I)) :=
  ⟨fun v => Fin.cons (v (Fin.last d)) (Fin.init v), continuous_pi fun i =>
    Fin.cases (by simpa only [Fin.cons_zero] using (continuous_apply (Fin.last d)))
      (fun k => by simpa only [Fin.cons_succ, Fin.init] using (continuous_apply k.castSucc)) i⟩

private theorem lastToFirst_boundary (d : ℕ) :
    MapsTo (lastToFirst d) (Cube.boundary (Fin (d + 1))) (Cube.boundary (Fin (d + 1))) := by
  rintro v ⟨i, hi⟩
  rcases Fin.eq_castSucc_or_eq_last i with ⟨k,rfl⟩ | rfl
  · exact ⟨k.succ, hi⟩
  · exact ⟨0, hi⟩

private def moveLastLoop {X : BasedSpace.{u}} {d : ℕ} (a : CubicalLoop (d + 1) X) :
    CubicalLoop (d + 1) X :=
  ⟨a.val.comp (lastToFirst d), fun _ hv => a.property _ (lastToFirst_boundary d hv)⟩

private theorem moveLastLoop_homotopic {X : BasedSpace.{u}} {d : ℕ}
    {a b : CubicalLoop (d + 1) X} (h : GenLoop.Homotopic a b) :
    GenLoop.Homotopic (moveLastLoop a) (moveLastLoop b) := by
  obtain ⟨H⟩ := h
  exact ⟨⟨H.toHomotopy.compContinuousMap (lastToFirst d),
    fun t v hv => H.eq_fst t (lastToFirst_boundary d hv)⟩⟩

private def suspendedBackStep (E : Spectrum.{u}) (j : ℤ) (n : ℕ) :
    (alignedSuspensionDiagram E j).obj n → (stablePiDiagram E j).obj (n + 1) :=
  Quotient.map (fun a => mapLoop (E.structureMap (tailStart j + n)) (moveLastLoop a))
    (fun _ _ h => mapLoop_homotopic _ (moveLastLoop_homotopic h))

private theorem suspendedBackStep_firstSuspension (E : Spectrum.{u}) (j : ℤ)
    (n : ℕ) (x : (stablePiDiagram E j).obj n) :
    suspendedBackStep E j n ((firstSuspensionNatTrans E j).app n x) =
      (stablePiDiagram E j).map (homOfLE (Nat.le_succ n)) x := by
  refine Quotient.inductionOn x (fun a => ?_)
  simp only [stablePiDiagram, Functor.ofSequence_map_homOfLE_succ]
  apply congrArg Quotient.mk'
  apply GenLoop.ext
  intro v
  let d := excessDegree j + n + 2
  let w : Fin (d + 1) → I := Fin.cons (v (Fin.last d)) (Fin.init v)
  have h₁ : w 0 = v (Fin.last d) := by simp [w]
  have h₂ : Fin.tail w = Fin.init v := by simp [w]
  change E.structureMap (tailStart j + n) (suspMk (E.stage (tailStart j + n)) (w 0)
      (a (Fin.tail w))) =
    E.structureMap (tailStart j + n) (suspMk (E.stage (tailStart j + n))
      (v (Fin.last d)) (a (Fin.init v)))
  rw [h₁, h₂]

open private squareTurn squareTurn_continuous squareTurn_zero squareTurn_one squareTurn_boundary
  turnAt turnAt_continuous turnAt_zero turnAt_boundary turn turn_apply
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeSimplexBoundary

set_option maxHeartbeats 300000 in
private def rotateSuspensionTransition (E : Spectrum.{u}) (n : ℕ) :
    C((I × I) × suspension (E.stage n), suspension (E.stage (n + 1))) :=
  let M : C((I × I) × (I × E.stage n), suspension (E.stage (n + 1))) :=
    ⟨fun z =>
      let p := squareTurn z.1.1 z.2.1 z.1.2
      suspMk _ p.1 (E.structureMap n (suspMk _ p.2 z.2.2)), by
        let T := (I × I) × (I × E.stage n)
        have h₁ : Continuous (fun z : T => z.1.1) := continuous_fst.fst
        have h₂ : Continuous (fun z : T => z.2.1) := continuous_snd.fst
        have h₃ : Continuous (fun z : T => z.1.2) := continuous_fst.snd
        have h : Continuous (fun z : T => squareTurn z.1.1 z.2.1 z.1.2) :=
          Continuous.comp (g := fun p : I × I × I => squareTurn p.1 p.2.1 p.2.2)
            (f := fun z : T => (z.1.1, z.2.1, z.1.2)) squareTurn_continuous
            (h₁.prodMk (h₂.prodMk h₃))
        have hx : Continuous (fun z : T => z.2.2) := continuous_snd.snd
        exact (continuous_suspMk (E.stage (n + 1))).comp
          (h.fst.prodMk ((E.structureMap n).hom.continuous.comp
            ((continuous_suspMk (E.stage n)).comp (h.snd.prodMk hx))))⟩
  ⟨fun p => Quot.lift (r := collapseRel fun z : I × E.stage n =>
      z.1 = 0 ∨ z.1 = 1 ∨ z.2 = (E.stage n).point) (fun z => M (p.1,z)) (by
      intro a b h
      have hc (z : I × E.stage n) (hz : z.1 = 0 ∨ z.1 = 1 ∨ z.2 = (E.stage n).point) :
          M (p.1,z) = (suspension (E.stage (n + 1))).point := by
        change suspMk _ (squareTurn p.1.1 z.1 p.1.2).1
          (E.structureMap n (suspMk _ (squareTurn p.1.1 z.1 p.1.2).2 z.2)) = _
        rcases hz with h | h | h
        · rcases squareTurn_boundary p.1.1 z.1 p.1.2 (Or.inl (Or.inl h)) with ht | ht
          · exact suspMk_eq_point (ht.imp_right Or.inl)
          · rw [suspMk_eq_point (ht.imp_right Or.inl), BasedMap.point_eq]
            exact suspMk_eq_point (Or.inr (Or.inr rfl))
        · rcases squareTurn_boundary p.1.1 z.1 p.1.2 (Or.inl (Or.inr h)) with ht | ht
          · exact suspMk_eq_point (ht.imp_right Or.inl)
          · rw [suspMk_eq_point (ht.imp_right Or.inl), BasedMap.point_eq]
            exact suspMk_eq_point (Or.inr (Or.inr rfl))
        · rw [suspMk_eq_point (Or.inr (Or.inr h)), BasedMap.point_eq]
          exact suspMk_eq_point (Or.inr (Or.inr rfl))
      exact (hc a h.1).trans (hc b h.2).symm) p.2,
    isQuotientMap_quot_mk.continuous_lift_prod_right M.continuous⟩

private theorem rotateSuspensionTransition_point (E : Spectrum.{u}) (n : ℕ) (s t : I) :
    rotateSuspensionTransition E n ((s,t),(suspension (E.stage n)).point) =
      (suspension (E.stage (n + 1))).point := by
  change suspMk _ _ (E.structureMap n (suspMk _ _ (E.stage n).point)) = _
  rw [suspMk_eq_point (Or.inr (Or.inr rfl)), BasedMap.point_eq]
  exact suspMk_eq_point (Or.inr (Or.inr rfl))

private theorem rotateSuspensionTransition_boundary (E : Spectrum.{u}) (n : ℕ)
    (s t : I) (ht : t = 0 ∨ t = 1) (z : suspension (E.stage n)) :
    rotateSuspensionTransition E n ((s,t),z) = (suspension (E.stage (n + 1))).point := by
  refine Quot.inductionOn z ?_
  rintro ⟨u,x⟩
  change suspMk _ (squareTurn s u t).1 (E.structureMap n (suspMk _ (squareTurn s u t).2 x)) = _
  rcases squareTurn_boundary s u t (Or.inr ht) with h | h
  · exact suspMk_eq_point (h.imp_right Or.inl)
  · rw [suspMk_eq_point (h.imp_right Or.inl), BasedMap.point_eq]
    exact suspMk_eq_point (Or.inr (Or.inr rfl))

private theorem rotateSuspensionTransition_zero (E : Spectrum.{u}) (n : ℕ) (t : I)
    (z : suspension (E.stage n)) :
    rotateSuspensionTransition E n ((0,t),z) =
      (suspendedSpectrum E).structureMap n (suspMk _ t z) := by
  refine Quot.inductionOn z ?_
  rintro ⟨u,x⟩
  change suspMk _ (squareTurn 0 u t).1 (E.structureMap n (suspMk _ (squareTurn 0 u t).2 x)) =
    suspMk _ u (E.structureMap n (suspMk _ t x))
  rw [squareTurn_zero]

private theorem rotateSuspensionTransition_one (E : Spectrum.{u}) (n : ℕ) (t : I)
    (z : suspension (E.stage n)) :
    rotateSuspensionTransition E n ((1,t),z) = suspMk _ (unitInterval.symm t) (E.structureMap n z) := by
  refine Quot.inductionOn z ?_
  rintro ⟨u,x⟩
  change suspMk _ (squareTurn 1 u t).1 (E.structureMap n (suspMk _ (squareTurn 1 u t).2 x)) =
    suspMk _ (unitInterval.symm t) (E.structureMap n (suspMk _ u x))
  rw [squareTurn_one]

private theorem firstSuspension_backStep_loop (E : Spectrum.{u}) (n : ℕ) {d : ℕ}
    (a : CubicalLoop (d + 1) (suspension (E.stage n))) :
    GenLoop.Homotopic (mapLoop ((suspendedSpectrum E).structureMap n) (suspendLoop a))
      (suspendFirstLoop (mapLoop (E.structureMap n) (moveLastLoop a))) := by
  let l := Fin.last (d + 1)
  have hne : l ≠ 0 := Fin.ne_of_gt (by simp [l, Fin.lt_def])
  let K : C(I × (Fin (d + 2) → I), (Fin (d + 2) → I)) :=
    ⟨fun p => turnAt l 0 p.1 p.2, turnAt_continuous l 0⟩
  let init : C((Fin (d + 2) → I), (Fin (d + 1) → I)) := ⟨Fin.init, continuous_init (d + 1)⟩
  let H : C(I × (Fin (d + 2) → I), suspension (E.stage (n + 1))) :=
    (rotateSuspensionTransition E n).comp
      (((ContinuousMap.fst : C(I × (Fin (d + 2) → I), I)).prodMk
        ((ContinuousMap.eval l).comp K)).prodMk
        (a.val.comp (init.comp K)))
  refine ⟨⟨⟨H, ?_, ?_⟩, ?_⟩⟩
  · intro v
    change rotateSuspensionTransition E n
      ((0, turnAt l 0 0 v l), a (Fin.init (turnAt l 0 0 v))) = _
    rw [turnAt_zero, rotateSuspensionTransition_zero]
    rfl
  · intro v
    have hr : turnAt l 0 1 v l = unitInterval.symm (v 0) := by
      change turn l 0 v l = _
      rw [turn_apply, Function.update_of_ne hne, Function.update_self]
    have hi : Fin.init (turnAt l 0 1 v) = Fin.cons (v l) (Fin.init (Fin.tail v)) := by
      change Fin.init (turn l 0 v) = _
      rw [turn_apply]
      funext k
      refine Fin.cases ?_ (fun i => ?_) k
      · simp [Fin.init]
      · have hz : i.succ.castSucc ≠ 0 := Fin.ne_of_gt (by simp)
        have hl : i.succ.castSucc ≠ l := Fin.castSucc_ne_last _
        simp only [Fin.init, Fin.cons_succ, Function.update_of_ne hz, Function.update_of_ne hl]
        rfl
    change rotateSuspensionTransition E n
      ((1, turnAt l 0 1 v l), a (Fin.init (turnAt l 0 1 v))) =
        suspMk _ (v 0) (E.structureMap n (a (Fin.cons (Fin.tail v (Fin.last d)) (Fin.init (Fin.tail v)))))
    rw [rotateSuspensionTransition_one, hr, hi, unitInterval.symm_symm]
    rfl
  · intro s v hv
    change rotateSuspensionTransition E n
      ((s, turnAt l 0 s v l), a (Fin.init (turnAt l 0 s v))) =
        mapLoop ((suspendedSpectrum E).structureMap n) (suspendLoop a) v
    rw [GenLoop.boundary _ _ hv]
    obtain ⟨i, hi⟩ := turnAt_boundary hne s hv
    rcases Fin.eq_castSucc_or_eq_last i with ⟨k,rfl⟩ | rfl
    · rw [GenLoop.boundary a _ ⟨k, hi⟩, rotateSuspensionTransition_point]
      rfl
    · exact rotateSuspensionTransition_boundary E n _ _ hi _

private theorem firstSuspension_suspendedBackStep (E : Spectrum.{u}) (j : ℤ)
    (n : ℕ) (x : (alignedSuspensionDiagram E j).obj n) :
    (firstSuspensionNatTrans E j).app (n + 1) (suspendedBackStep E j n x) =
      (alignedSuspensionDiagram E j).map (homOfLE (Nat.le_succ n)) x := by
  refine Quotient.inductionOn x (fun a => ?_)
  simp only [alignedSuspensionDiagram, Functor.ofSequence_map_homOfLE_succ]
  exact Quotient.sound (firstSuspension_backStep_loop E (tailStart j + n) a).symm

/-- First-coordinate suspension is invertible after taking the aligned colimits. -/
theorem firstSuspension_colimMap_bijective (E : Spectrum.{u}) (j : ℤ) :
    Function.Bijective (colimMap (firstSuspensionNatTrans E j)) :=
  colimMap_bijective_of_successor_interleaving _ (suspendedBackStep E j)
    (suspendedBackStep_firstSuspension E j) (firstSuspension_suspendedBackStep E j)

private def suspensionIndex (j : ℤ) : ℕ ⥤ ℕ :=
  (show Monotone (fun n : ℕ => tailStart j - tailStart (j + 1) + n) from
    fun _ _ h => Nat.add_le_add_left h _).functor

private instance (j : ℤ) : (suspensionIndex j).Final :=
  (Monotone.final_functor_iff _).2 (fun n => ⟨n, Nat.le_add_left _ _⟩)

private theorem suspensionIndex_stage (j : ℤ) (n : ℕ) :
    tailStart j + n = tailStart (j + 1) + (suspensionIndex j).obj n := by
  change _ = tailStart (j + 1) + (tailStart j - tailStart (j + 1) + n)
  unfold tailStart
  omega

private theorem suspensionIndex_degree (j : ℤ) (n : ℕ) :
    excessDegree j + n + 1 = excessDegree (j + 1) + (suspensionIndex j).obj n := by
  have h₁ := tail_degree j n
  have h₂ := tail_degree (j + 1) ((suspensionIndex j).obj n)
  rw [← suspensionIndex_stage] at h₂
  omega

private abbrev stagePiGroup (E : Spectrum.{u}) (n d : ℕ) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (Additive (HomotopyGroup.Pi (d + 2) (E.stage n) (E.stage n).point))

private def stagePiStep (E : Spectrum.{u}) (n d : ℕ) :
    stagePiGroup E n d ⟶ stagePiGroup E (n + 1) (d + 1) :=
  AddCommGrpCat.ofHom (((piMap (E.structureMap n) (d + 1)).comp
    (suspendPi (E.stage n) d)).toAdditive)

private theorem stagePiStep_transport (E : Spectrum.{u}) {n m d e : ℕ}
    (hn : n = m) (hd : d = e) :
    stagePiStep E n d ≫ eqToHom (by rw [hn, hd]) =
      eqToHom (by rw [hn, hd]) ≫ stagePiStep E m e := by
  subst m
  subst e
  simp

private def alignedSuspensionComparison (E : Spectrum.{u}) (j : ℤ) :
    alignedSuspensionDiagram E j ⟶ suspensionIndex j ⋙
      stablePiDiagram (suspendedSpectrum E) (j + 1) :=
  NatTrans.ofSequence
    (fun n => eqToHom (congrArg₂ (stagePiGroup (suspendedSpectrum E))
      (suspensionIndex_stage j n) (suspensionIndex_degree j n))) (by
      intro n
      simp only [Functor.comp_map, alignedSuspensionDiagram, stablePiDiagram,
        Functor.ofSequence_map_homOfLE_succ]
      change stagePiStep (suspendedSpectrum E) (tailStart j + n) (excessDegree j + n + 1) ≫ _ =
        _ ≫ (stablePiDiagram (suspendedSpectrum E) (j + 1)).map
          (homOfLE (Nat.le_succ ((suspensionIndex j).obj n)))
      simp only [stablePiDiagram, Functor.ofSequence_map_homOfLE_succ]
      exact stagePiStep_transport (suspendedSpectrum E) (suspensionIndex_stage j n)
        (suspensionIndex_degree j n))

private instance (E : Spectrum.{u}) (j : ℤ) :
    IsIso (alignedSuspensionComparison E j) := by
  have (n : ℕ) : IsIso ((alignedSuspensionComparison E j).app n) := by
    change IsIso (eqToHom (congrArg₂ (stagePiGroup (suspendedSpectrum E))
      (suspensionIndex_stage j n) (suspensionIndex_degree j n)))
    infer_instance
  exact NatIso.isIso_of_isIso_app _

private instance (E : Spectrum.{u}) (j : ℤ) :
    IsIso (colimMap (firstSuspensionNatTrans E j)) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (firstSuspension_colimMap_bijective E j)

private def suspensionIso (E : Spectrum.{u}) (j : ℤ) :
    colimit (stablePiDiagram E j) ≅ colimit (stablePiDiagram (suspendedSpectrum E) (j + 1)) :=
  asIso (colimMap (firstSuspensionNatTrans E j)) ≪≫
    colim.mapIso (asIso (alignedSuspensionComparison E j)) ≪≫
    Functor.Final.colimitIso (suspensionIndex j) (stablePiDiagram (suspendedSpectrum E) (j + 1))

private theorem stagePiGroup_transport_loop (E : Spectrum.{u}) {n m d e : ℕ}
    (hn : n = m) (hd : d = e) (a : CubicalLoop (d + 2) (E.stage n)) :
    ∃ b : CubicalLoop (e + 2) (E.stage m), HEq b a ∧
      (eqToHom (congrArg₂ (stagePiGroup E) hn hd) : stagePiGroup E n d ⟶
        stagePiGroup E m e) (Quotient.mk' a) = Quotient.mk' b := by
  subst m
  subst e
  exact ⟨a, HEq.rfl, rfl⟩

set_option maxHeartbeats 800000 in
private theorem firstSuspension_rep (E : Spectrum.{u}) (j : ℤ) (n : ℕ)
    (a : CubicalLoop (excessDegree j + n + 2) (E.stage (tailStart j + n))) :
    ∃ b : CubicalLoop (excessDegree (j + 1) + (suspensionIndex j).obj n + 2)
        ((suspendedSpectrum E).stage (tailStart (j + 1) + (suspensionIndex j).obj n)),
      HEq b (suspendFirstLoop a) ∧
      (colimit.ι (stablePiDiagram E j) n ≫ (suspensionIso E j).hom) (Quotient.mk' a) =
        colimit.ι (stablePiDiagram (suspendedSpectrum E) (j + 1)) ((suspensionIndex j).obj n)
          (Quotient.mk' b) := by
  obtain ⟨b, hb, he⟩ := stagePiGroup_transport_loop (suspendedSpectrum E)
    (suspensionIndex_stage j n) (suspensionIndex_degree j n) (suspendFirstLoop a)
  refine ⟨b, hb, ?_⟩
  have h : colimit.ι (stablePiDiagram E j) n ≫ (suspensionIso E j).hom =
      (firstSuspensionNatTrans E j).app n ≫ (alignedSuspensionComparison E j).app n ≫
        colimit.ι (stablePiDiagram (suspendedSpectrum E) (j + 1)) ((suspensionIndex j).obj n) := by
    simp only [suspensionIso, Iso.trans_hom, asIso_hom, Functor.mapIso_hom]
    change colimit.ι (stablePiDiagram E j) n ≫ colimMap (firstSuspensionNatTrans E j) ≫
      colimMap (alignedSuspensionComparison E j) ≫
      (Functor.Final.colimitIso (suspensionIndex j)
        (stablePiDiagram (suspendedSpectrum E) (j + 1))).hom = _
    rw [ι_colimMap_assoc, ι_colimMap_assoc, Functor.Final.ι_colimitIso_hom]
  let z : (stablePiDiagram E j).obj n := Quotient.mk' a
  let ι := colimit.ι (stablePiDiagram (suspendedSpectrum E) (j + 1)) ((suspensionIndex j).obj n)
  have h' : ι ((alignedSuspensionComparison E j).app n ((firstSuspensionNatTrans E j).app n z)) =
      ι (Quotient.mk' b) := congrArg (fun x => ι x) he
  exact (ConcreteCategory.congr_hom h z).trans h'

private theorem suspendFirstLoop_natural {E F : Spectrum.{u}} (f : E ⟶ F) (n d : ℕ)
    (a : CubicalLoop d (E.stage n)) :
    suspendFirstLoop (mapLoop (f.level n) a) =
      mapLoop ((suspendedMap f).level n) (suspendFirstLoop a) :=
  GenLoop.ext _ _ (fun _ => rfl)

private theorem mapLoop_heq_stage {E F : Spectrum.{u}} (f : E ⟶ F)
    {n m d e : ℕ} (hn : n = m) (hd : d = e)
    {a : CubicalLoop d (E.stage n)} {b : CubicalLoop e (E.stage m)} (h : HEq a b) :
    HEq (mapLoop (f.level n) a) (mapLoop (f.level m) b) := by
  subst m
  subst e
  exact (eq_of_heq h) ▸ HEq.rfl

theorem stableSuspensionComparison_conditional : Specs.Expected.stableSuspensionComparison.{u} := by
  refine ⟨suspensionIso, ?_, ?_⟩
  · intro E F f j
    apply colimit.hom_ext
    intro n
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    rintro ⟨a⟩
    obtain ⟨b, hb, hb'⟩ := firstSuspension_rep E j n a
    obtain ⟨c, hc, hc'⟩ := firstSuspension_rep F j n (mapLoop (f.level (tailStart j + n)) a)
    have hbc : mapLoop ((suspendedMap f).level (tailStart (j + 1) + (suspensionIndex j).obj n)) b = c := by
      apply eq_of_heq
      refine (mapLoop_heq_stage (suspendedMap f) (suspensionIndex_stage j n).symm ?_ hb).trans ?_
      · have h := suspensionIndex_degree j n
        omega
      · rw [← suspendFirstLoop_natural]
        exact hc.symm
    let v := (Quotient.mk' a : HomotopyGroup.Pi (excessDegree j + n + 2)
      (E.stage (tailStart j + n)) (E.stage (tailStart j + n)).point)
    let x : (stablePiDiagram E j).obj n := Additive.ofMul v
    let L := colimit.ι (stablePiDiagram E j) n
    let M := colimit.ι (stablePiDiagram F j) n
    let BS := colimit.ι (stablePiDiagram (suspendedSpectrum E) (j + 1)) ((suspensionIndex j).obj n)
    let CS := colimit.ι (stablePiDiagram (suspendedSpectrum F) (j + 1)) ((suspensionIndex j).obj n)
    let Amap := stablePiNatTrans f j
    let Bmap := stablePiNatTrans (suspendedMap f) (j + 1)
    have h₁ : colimMap Amap (L x) = M (Amap.app n x) :=
      ConcreteCategory.congr_hom (ι_colimMap Amap n) x
    have h₂ : colimMap Bmap (BS (Quotient.mk' b)) =
        CS (Quotient.mk' (mapLoop ((suspendedMap f).level
          (tailStart (j + 1) + (suspensionIndex j).obj n)) b)) :=
      ConcreteCategory.congr_hom (ι_colimMap Bmap ((suspensionIndex j).obj n)) (Quotient.mk' b)
    change (suspensionIso F j).hom (colimMap Amap (L x)) =
      colimMap Bmap ((suspensionIso E j).hom (L x))
    exact (congrArg (suspensionIso F j).hom h₁).trans (hc'.trans
      ((congrArg CS (congrArg Quotient.mk' hbc.symm)).trans
        (h₂.symm.trans (congrArg (colimMap Bmap) hb'.symm))))
  · intro E j n a
    have hi : (suspensionIndex j).obj n = tailStart j + n - tailStart (j + 1) := by
      have h := suspensionIndex_stage j n
      omega
    rw [← hi]
    exact firstSuspension_rep E j n a

end AlignedSuspension

private theorem suspension_preserves_stableEquivalence
    {E F : ConvenientSpectrum.{u}} (f : E ⟶ F)
    (hf : convenientStableEquivalence f) : stableEquivalence (suspendedMap f.hom) := by
  obtain ⟨e, hnat, _⟩ := stableSuspensionComparison_conditional.{u}
  intro j
  let k := j - 1
  have hk : k + 1 = j := by dsimp [k]; omega
  rw [← hk]
  have := hf k
  have : IsIso ((e E.obj k).hom ≫ stablePiMap (suspendedMap f.hom) (k + 1)) := by
    rw [← hnat f.hom k]
    infer_instance
  exact IsIso.of_isIso_comp_left (e E.obj k).hom _

theorem cofiberComparison_conditional : Specs.Expected.cofiberComparison.{u} :=
  cofiberComparison_of_exactness suspension_preserves_stableEquivalence stableCofiberExact_conditional

end JointGeometry.StableExcision

theorem _root_.«JointGeometry».«StableExcision».«cofiberComparison» : _root_.«JointGeometry».«StableExcision».«Specs».«Expected».«cofiberComparison» :=
  @_root_.«JointGeometry».«StableExcision».«cofiberComparison_conditional»
theorem _root_.«JointGeometry».«StableExcision».«cofiberReflection» : _root_.«JointGeometry».«StableExcision».«Specs».«Expected».«cofiberReflection» :=
  @_root_.«JointGeometry».«StableExcision».«cofiberReflection_conditional»
theorem _root_.«JointGeometry».«StableExcision».«stableCofiberExact» : _root_.«JointGeometry».«StableExcision».«Specs».«Expected».«stableCofiberExact» :=
  @_root_.«JointGeometry».«StableExcision».«stableCofiberExact_conditional»
theorem _root_.«JointGeometry».«StableExcision».«stableSuspensionComparison» : _root_.«JointGeometry».«StableExcision».«Specs».«Expected».«stableSuspensionComparison» :=
  @_root_.«JointGeometry».«StableExcision».«stableSuspensionComparison_conditional»
