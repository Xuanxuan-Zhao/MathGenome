import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableModels_SuspensionRectification
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_LoopTelescope

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels_SuspensionGeometry
noncomputable section

open CategoryTheory Topology TopologicalSpace
open scoped unitInterval Topology.Homotopy
open JointGeometry.Spectra.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs

universe u

namespace JointGeometry.StableModels.SuspensionRectification

open private continuous_from_kification_id compactlyGenerated_kification
  compactlyGenerated_interval_prod weakHausdorff_kification from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open private continuous_into_kification continuous_kification_to_kification from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CWReplacement_LoopTelescope
open private kification_piMap_bijective from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_LoopTelescope

private def pathGraph {X Y : BasedSpace.{u}} (a : BasedMap X Y) : BasedSpace.{u} :=
  based {z : X × C(I, Y) // z.2 0 = a z.1}
    ⟨(X.point, ContinuousMap.const I Y.point), a.point_eq.symm⟩

private def graphFirst {X Y : BasedSpace.{u}} (a : BasedMap X Y) :
    BasedMap (pathGraph a) X :=
  ⟨⟨fun z => z.val.1, continuous_fst.comp continuous_subtype_val⟩, rfl⟩

private def graphEval {X Y : BasedSpace.{u}} (a : BasedMap X Y) :
    C(pathGraph a × I, Y) :=
  ⟨fun p => p.1.val.2 p.2, continuous_eval.comp
    ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)⟩

private def graphEnd {X Y : BasedSpace.{u}} (a : BasedMap X Y) :
    BasedMap (pathGraph a) Y :=
  ⟨(graphEval a).comp ⟨fun z => (z, 1), continuous_id.prodMk continuous_const⟩, rfl⟩

private theorem graph_ext {X Y : BasedSpace.{u}} {a : BasedMap X Y} {x y : pathGraph a}
    (h₁ : x.val.1 = y.val.1) (h₂ : ∀ t, x.val.2 t = y.val.2 t) : x = y :=
  Subtype.ext (Prod.ext h₁ (ContinuousMap.ext h₂))

private theorem pathGraph_weakHausdorff {X Y : BasedSpace.{u}} (a : BasedMap X Y)
    (hX : WeakHausdorff.{u} X) (hY : WeakHausdorff.{u} Y) : WeakHausdorff.{u} (pathGraph a) := by
  intro K f g
  have heq : {x | f x = g x} =
      {x | (f x).val.1 = (g x).val.1} ∩ ⋂ t : I, {x | (f x).val.2 t = (g x).val.2 t} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨congrArg (fun z : pathGraph a => z.val.1) h,
      fun t => congrArg (fun z : pathGraph a => z.val.2 t) h⟩, fun h => graph_ext h.1 h.2⟩
  rw [heq]
  refine (hX K ((graphFirst a).hom.comp f) ((graphFirst a).hom.comp g)).inter
    (isClosed_iInter fun t => ?_)
  let ev : C(pathGraph a, Y) :=
    (graphEval a).comp ⟨fun z => (z, t), continuous_id.prodMk continuous_const⟩
  exact hY K (ev.comp f) (ev.comp g)

private def kStage (X : BasedSpace.{u}) : BasedSpace.{u} :=
  @based X (compactlyGenerated.{u} X) X.point

private def forgetK (X : BasedSpace.{u}) : BasedMap (kStage X) X :=
  ⟨⟨id, @continuous_from_kification_id.{u} X _⟩, rfl⟩

private def kMap {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    BasedMap (kStage X) (kStage Y) :=
  ⟨⟨f, @continuous_kification_to_kification X Y _ _ _ f.hom.continuous⟩, f.point_eq⟩

private def kInterval {X Y : BasedSpace.{u}} (f : C(I × X, Y)) :
    C(I × kStage X, kStage Y) :=
  letI : UCompactlyGeneratedSpace.{u} (kStage X) := @compactlyGenerated_kification.{u} X _
  letI : UCompactlyGeneratedSpace.{u} (I × kStage X) := compactlyGenerated_interval_prod
  ⟨f, @continuous_into_kification (I × kStage X) Y _ _ _ _
    (f.comp ((ContinuousMap.id I).prodMap (forgetK X).hom)).continuous⟩

private def graphConstant {X Y : BasedSpace.{u}} (a : BasedMap X Y) :
    BasedMap X (pathGraph a) where
  hom :=
    ⟨fun x => ⟨(x, ContinuousMap.const I (a x)), rfl⟩,
      (continuous_id.prodMk (ContinuousMap.continuous_const'.comp a.hom.continuous)).subtype_mk _⟩
  point_eq := graph_ext rfl (fun _ => a.point_eq)

private def graphShortening {X Y : BasedSpace.{u}} (a : BasedMap X Y) :
    ((graphConstant a).comp (graphFirst a)).hom.HomotopyRel (BasedMap.id (pathGraph a)).hom
      {(pathGraph a).point} := by
  let γ : C((I × pathGraph a) × I, Y) := (graphEval a).comp
    ⟨fun p => (p.1.2, p.1.1 * p.2), (continuous_snd.comp continuous_fst).prodMk
      (((continuous_fst.comp continuous_fst).subtype_val.mul continuous_snd.subtype_val).subtype_mk _)⟩
  have h (p : I × pathGraph a) : γ.curry p 0 = a p.2.val.1 := by
    change p.2.val.2 (p.1 * 0) = _
    rw [mul_zero]
    exact p.2.property
  have hfirst : Continuous (fun p : I × pathGraph a => p.2.val.1) :=
    (graphFirst a).hom.continuous.comp continuous_snd
  refine
    { toFun := fun p => ⟨(p.2.val.1, γ.curry p), h p⟩
      continuous_toFun := (hfirst.prodMk γ.curry.continuous).subtype_mk (p := fun z => z.2 0 = a z.1) h
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }
  · intro z
    apply @graph_ext X Y a
    · rfl
    · intro t
      change z.val.2 (0 * t) = a z.val.1
      rw [zero_mul]
      exact z.property
  · intro z
    exact graph_ext rfl (fun t => congrArg z.val.2 (one_mul t))
  · intro t z hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    exact graph_ext rfl (fun _ => a.point_eq.symm)

private theorem graphFirst_piMap_bijective {X Y : BasedSpace.{u}} (a : BasedMap X Y) (k : ℕ) :
    Function.Bijective (piMap (graphFirst a) k) := by
  have hl : Function.LeftInverse (piMap (graphConstant a) k) (piMap (graphFirst a) k) := by
    rintro ⟨z⟩
    apply Quotient.sound
    let H := graphShortening a
    refine ⟨{
      toFun := fun p => H (p.1, z p.2)
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk (z.val.continuous.comp continuous_snd))
      map_zero_left := fun v => H.apply_zero (z v)
      map_one_left := fun v => H.apply_one (z v)
      prop' := ?_ }⟩
    intro t v hv
    change H (t, z v) = ((graphConstant a).comp (graphFirst a)) (z v)
    rw [GenLoop.boundary z v hv]
    exact H.eq_fst t (Set.mem_singleton _)
  have hr : Function.RightInverse (piMap (graphConstant a) k) (piMap (graphFirst a) k) := by
    rintro ⟨z⟩
    exact congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)
  exact ⟨hl.injective, hr.surjective⟩


private abbrev S := suspensionFunctor.{u}
private abbrev T := forwardShiftFunctor.{u}

private abbrev rawStage (E : ConvenientSpectrum.{u}) (n : ℕ) :=
  pathGraph (suspensionShiftLevel E n)

private abbrev param (E : ConvenientSpectrum.{u}) (n : ℕ) := I × rawStage E n

private abbrev sourceStep (E : ConvenientSpectrum.{u}) (n : ℕ) (p : param E n) :=
  (S.obj E).obj.structureMap n (suspMk _ p.1 p.2.val.1)

private abbrev targetStep (E : ConvenientSpectrum.{u}) (n : ℕ) (p : param E n) (s : I) :=
  (T.obj E).obj.structureMap n (suspMk _ p.1 (p.2.val.2 s))

private def squarePath (H : SuspensionShiftCoherence.{u}) (E : ConvenientSpectrum.{u}) (n : ℕ)
    (p : param E n) :
    Path (suspensionShiftLevel E (n + 1) (sourceStep E n p)) (targetStep E n p 0) where
  toFun s := H.homotopy E n (s, suspMk _ p.1 p.2.val.1)
  continuous_toFun := (H.homotopy E n).continuous.comp (continuous_id.prodMk continuous_const)
  source' := (H.homotopy E n).apply_zero _
  target' := by
    rw [(H.homotopy E n).apply_one]
    change (T.obj E).obj.structureMap n
      (suspMk _ p.1 (suspensionShiftLevel E n p.2.val.1)) = targetStep E n p 0
    rw [targetStep, p.2.property]

private def targetPath (E : ConvenientSpectrum.{u}) (n : ℕ) (p : param E n) :
    Path (targetStep E n p 0) (targetStep E n p 1) where
  toFun := targetStep E n p
  continuous_toFun := ((T.obj E).obj.structureMap n).hom.continuous.comp
    ((continuous_suspMk _).comp (continuous_const.prodMk p.2.val.2.continuous))
  source' := rfl
  target' := rfl

private def structurePath (H : SuspensionShiftCoherence.{u}) (E : ConvenientSpectrum.{u}) (n : ℕ)
    (p : param E n) :=
  (squarePath H E n p).trans (targetPath E n p)

/-- Before passing to the reduced suspension, use the original source structure
map and concatenate the coherence path with the image of the stored path. -/
private def rawStructure (H : SuspensionShiftCoherence.{u}) (E : ConvenientSpectrum.{u}) (n : ℕ) :
    C(param E n, rawStage E (n + 1)) := by
  have hfirst : Continuous (sourceStep E n) :=
    ((S.obj E).obj.structureMap n).hom.continuous.comp
      ((continuous_suspMk _).comp (continuous_fst.prodMk
        ((graphFirst (suspensionShiftLevel E n)).hom.continuous.comp continuous_snd)))
  have hsusp : Continuous (fun p : param E n => suspMk _ p.1 p.2.val.1) :=
    (continuous_suspMk _).comp (continuous_fst.prodMk
      ((graphFirst (suspensionShiftLevel E n)).hom.continuous.comp continuous_snd))
  have hpath : Continuous (fun p : param E n × I => structurePath H E n p.1 p.2) := by
    apply Path.trans_continuous_family
    · exact (H.homotopy E n).continuous.comp (continuous_snd.prodMk (hsusp.comp continuous_fst))
    · exact ((T.obj E).obj.structureMap n).hom.continuous.comp
        ((continuous_suspMk _).comp ((continuous_fst.comp continuous_fst).prodMk
          ((graphEval (suspensionShiftLevel E n)).continuous.comp
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
  let paths : C(param E n, C(I, (T.obj E).obj.stage (n + 1))) :=
    (⟨fun p => structurePath H E n p.1 p.2, hpath⟩ :
      C(param E n × I, (T.obj E).obj.stage (n + 1))).curry
  exact ⟨fun p => ⟨(sourceStep E n p, paths p), (structurePath H E n p).source⟩,
    (hfirst.prodMk paths.continuous).subtype_mk
      (p := fun z => z.2 0 = suspensionShiftLevel E (n + 1) z.1)
      fun p => (structurePath H E n p).source⟩

private theorem rawStructure_boundary (H : SuspensionShiftCoherence.{u}) (E : ConvenientSpectrum.{u})
    (n : ℕ) (p : param E n) (hp : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = (rawStage E n).point) :
    rawStructure H E n p = (rawStage E (n + 1)).point := by
  have hsource : suspMk ((S.obj E).obj.stage n) p.1 p.2.val.1 =
      (suspension ((S.obj E).obj.stage n)).point := by
    apply suspMk_eq_point
    rcases hp with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (congrArg (fun z : rawStage E n => z.val.1) h))
  have htarget (s : I) : suspMk ((T.obj E).obj.stage n) p.1 (p.2.val.2 s) =
      (suspension ((T.obj E).obj.stage n)).point := by
    apply suspMk_eq_point
    rcases hp with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (congrArg (fun z : rawStage E n => z.val.2 s) h))
  apply @graph_ext _ _ (suspensionShiftLevel E (n + 1))
  · change sourceStep E n p = _
    dsimp [sourceStep]
    rw [hsource]
    exact ((S.obj E).obj.structureMap n).point_eq
  · intro s
    change structurePath H E n p s = ((T.obj E).obj.stage (n + 1)).point
    rw [structurePath, Path.trans_apply]
    split
    · rename_i hs
      change H.homotopy E n (_, suspMk _ p.1 p.2.val.1) = _
      rw [hsource, (H.homotopy E n).eq_fst _ (Set.mem_singleton _)]
      exact (coherenceSource E n).point_eq
    · change targetStep E n p _ = _
      rw [targetStep, htarget]
      exact ((T.obj E).obj.structureMap n).point_eq

private def comparisonObj (H : SuspensionShiftCoherence.{u}) (E : ConvenientSpectrum.{u}) :
    ConvenientSpectrum.{u} where
  obj :=
    { stage := fun n => kStage (rawStage E n)
      structureMap := fun n => suspDesc (kInterval (rawStructure H E n))
        (rawStructure_boundary H E n) }
  property n :=
    ⟨@compactlyGenerated_kification.{u} (rawStage E n) _,
      @weakHausdorff_kification.{u} (rawStage E n) _
        (pathGraph_weakHausdorff (suspensionShiftLevel E n) ((S.obj E).property n).2
          ((T.obj E).property n).2)⟩


private def graphMap {X Y X' Y' : BasedSpace.{u}} {a : BasedMap X Y} {b : BasedMap X' Y'}
    (f : BasedMap X X') (g : BasedMap Y Y') (comm : ∀ x, g (a x) = b (f x)) :
    BasedMap (pathGraph a) (pathGraph b) := by
  let paths : C(pathGraph a, C(I, Y')) := (g.hom.comp (graphEval a)).curry
  have h (z : pathGraph a) : paths z 0 = b (f z.val.1) :=
    (congrArg g z.property).trans (comm z.val.1)
  have hfirst : Continuous (fun z : pathGraph a => f z.val.1) :=
    (f.hom.comp (graphFirst a).hom).continuous
  exact ⟨⟨fun z => ⟨(f z.val.1, paths z), h z⟩,
    (hfirst.prodMk paths.continuous).subtype_mk
      (p := fun z => z.2 0 = b z.1) h⟩, @graph_ext X' Y' b _ _ f.point_eq (fun _ => g.point_eq)⟩

private def rawMap (hn : Expected.suspensionShiftLevel_naturality.{u})
    {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) (n : ℕ) :
    BasedMap (rawStage E n) (rawStage F n) :=
  graphMap ((S.map f).hom.level n) ((T.map f).hom.level n)
    (fun x => congrArg (fun g : BasedMap ((S.obj E).obj.stage n) ((T.obj F).obj.stage n) => g x)
      (hn f n))

private theorem rawStructure_natural (H : SuspensionShiftCoherence.{u})
    (hn : Expected.suspensionShiftLevel_naturality.{u})
    {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) (n : ℕ) (t : I) (z : rawStage E n) :
    rawMap hn f (n + 1) (rawStructure H E n (t, z)) =
      rawStructure H F n (t, rawMap hn f n z) := by
  apply @graph_ext _ _ (suspensionShiftLevel F (n + 1))
  · exact (S.map f).hom.commute n t z.val.1
  · intro s
    change (T.map f).hom.level (n + 1) (structurePath H E n (t, z) s) =
      structurePath H F n (t, rawMap hn f n z) s
    simp only [structurePath, Path.trans_apply]
    split
    · exact H.naturality f n _ (suspMk _ t z.val.1)
    · exact (T.map f).hom.commute n t (z.val.2 _)

private def comparisonFunctor (H : SuspensionShiftCoherence.{u})
    (hn : Expected.suspensionShiftLevel_naturality.{u}) :
    ConvenientSpectrum.{u} ⥤ ConvenientSpectrum.{u} where
  obj := comparisonObj H
  map f := ⟨{
    level := fun n => kMap (rawMap hn f n)
    commute := fun n t z => rawStructure_natural H hn f n t z }⟩
  map_id E := by
    apply ObjectProperty.hom_ext convenientStages
    apply SpectrumMap.ext
    intro n z
    apply @graph_ext _ _ (suspensionShiftLevel E n)
    · change (S.map (𝟙 E)).hom.level n z.val.1 = z.val.1
      exact congrArg (fun m : S.obj E ⟶ S.obj E => m.hom.level n z.val.1) (S.map_id E)
    · intro s
      change (T.map (𝟙 E)).hom.level n (z.val.2 s) = z.val.2 s
      exact congrArg (fun m : T.obj E ⟶ T.obj E => m.hom.level n (z.val.2 s)) (T.map_id E)
  map_comp {E F G} f g := by
    apply ObjectProperty.hom_ext convenientStages
    apply SpectrumMap.ext
    intro n z
    apply @graph_ext _ _ (suspensionShiftLevel G n)
    · change (S.map (f ≫ g)).hom.level n z.val.1 =
        (S.map g).hom.level n ((S.map f).hom.level n z.val.1)
      rw [Functor.map_comp]
      rfl
    · intro s
      change (T.map (f ≫ g)).hom.level n (z.val.2 s) =
        (T.map g).hom.level n ((T.map f).hom.level n (z.val.2 s))
      rw [Functor.map_comp]
      rfl

private def firstProjection (H : SuspensionShiftCoherence.{u})
    (hn : Expected.suspensionShiftLevel_naturality.{u}) : comparisonFunctor H hn ⟶ S where
  app E := ⟨{
    level := fun n => (graphFirst (suspensionShiftLevel E n)).comp (forgetK (rawStage E n))
    commute := fun _ _ _ => rfl }⟩
  naturality _ _ _ := ObjectProperty.hom_ext _ (SpectrumMap.ext fun _ _ => rfl)

private def endpointProjection (H : SuspensionShiftCoherence.{u})
    (hn : Expected.suspensionShiftLevel_naturality.{u}) : comparisonFunctor H hn ⟶ T where
  app E := ⟨{
    level := fun n => (graphEnd (suspensionShiftLevel E n)).comp (forgetK (rawStage E n))
    commute := fun n t z => (structurePath H E n (t, z)).target }⟩
  naturality _ _ _ := ObjectProperty.hom_ext _ (SpectrumMap.ext fun _ _ => rfl)

private theorem firstProjection_stableEquivalence (H : SuspensionShiftCoherence.{u})
    (hn : Expected.suspensionShiftLevel_naturality.{u}) (E : ConvenientSpectrum.{u}) :
    stableEquivalence ((firstProjection H hn).app E).hom := by
  apply JointGeometry.CWReplacement.stableEquivalence_of_piMap_bijective
  intro n k
  have hcomp : ⇑(piMap (((firstProjection H hn).app E).hom.level n) k) =
      ⇑(piMap (graphFirst (suspensionShiftLevel E n)) k) ∘
        ⇑(piMap (forgetK (rawStage E n)) k) := by
    funext x
    obtain ⟨z⟩ := x
    exact congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)
  rw [hcomp]
  exact (graphFirst_piMap_bijective (suspensionShiftLevel E n) k).comp
    (kification_piMap_bijective (rawStage E n) k)

private def projectionHomotopy (H : SuspensionShiftCoherence.{u})
    (hn : Expected.suspensionShiftLevel_naturality.{u}) (E : ConvenientSpectrum.{u}) (n : ℕ) :
    ((suspensionShiftLevel E n).comp (((firstProjection H hn).app E).hom.level n)).hom.HomotopyRel
      (((endpointProjection H hn).app E).hom.level n).hom
      {(((comparisonFunctor H hn).obj E).obj.stage n).point} where
  toFun p := p.2.val.2 p.1
  continuous_toFun := (graphEval (suspensionShiftLevel E n)).continuous.comp
    (((forgetK (rawStage E n)).hom.continuous.comp continuous_snd).prodMk continuous_fst)
  map_zero_left z := z.property
  map_one_left _ := rfl
  prop' _ _ h := by
    rcases Set.mem_singleton_iff.mp h with rfl
    exact (suspensionShiftLevel E n).point_eq.symm

theorem rectifiedComparison_conditional
    (hc : Expected.suspensionShiftCoherence.{u})
    (hn : Expected.suspensionShiftLevel_naturality.{u}) :
    Specs.Expected.rectifiedComparison.{u} := by
  obtain ⟨H⟩ := hc
  exact ⟨comparisonFunctor H hn, firstProjection H hn, endpointProjection H hn,
    firstProjection_stableEquivalence H hn, fun E n => ⟨(projectionHomotopy H hn E n).symm⟩⟩

end JointGeometry.StableModels.SuspensionRectification

universe v8_closure_b131735cb285d722_u0
theorem _root_.«JointGeometry».«StableModels».«SuspensionRectification».«rectifiedComparison» : _root_.«JointGeometry».«StableModels».«SuspensionRectification».«Specs».«Expected».«rectifiedComparison».{v8_closure_b131735cb285d722_u0} :=
  @_root_.«JointGeometry».«StableModels».«SuspensionRectification».«rectifiedComparison_conditional».{v8_closure_b131735cb285d722_u0} (@_root_.«JointGeometry».«StableModels».«SuspensionGeometry».«suspensionShiftCoherence».{v8_closure_b131735cb285d722_u0}) (@_root_.«JointGeometry».«StableModels».«SuspensionGeometry».«suspensionShiftLevel_naturality».{v8_closure_b131735cb285d722_u0})
