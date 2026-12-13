import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaGenericSection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFormalChart
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaHigherCover
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.TensorProduct.Pi

open AlgebraicGeometry CategoryTheory Limits IsLocalRing AdvCommAlg
open scoped TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.EtaHigherCover
open EtaGenericSection EtaFormalCover EtaPuncturedSections
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

variable {D E : Type u} [CommRing D] [IsLocalRing D] [CommRing E] [IsLocalRing E]

lemma depthChange (f : D →+* E) [IsLocalHom f] (hf : f.FaithfullyFlat)
    (h : 2 ≤ Depth.depth D D) : 2 ≤ Depth.depth E E := by
  let := f.toAlgebra
  have : Module.FaithfullyFlat D E := hf
  have hn (A : Type u) [CommRing A] [IsLocalRing A] :
      maximalIdeal A • (⊤ : Submodule A A) ≠ ⊤ := by
    change maximalIdeal A * (⊤ : Ideal A) ≠ ⊤
    rw [Ideal.mul_top]
    exact (maximalIdeal.isMaximal A).ne_top
  rw [Depth.depth, Depth.grade_of_smul_ne_top _ _ (hn D)] at h
  rw [Depth.depth, Depth.grade_of_smul_ne_top _ _ (hn E)]
  apply h.trans
  apply sSup_le
  rintro _ ⟨l,hl,hm,rfl⟩
  apply le_sSup
  refine ⟨_, hl.of_faithfullyFlat (S := E), ?_, by simp⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact fun hu => hm b hb (isUnit_of_map_unit f b hu)

/-- Every point of the closed fibre specializes within an affine chart to a point
with finite residue extension. The field quotient of the chart provides the
containing algebra in the Jacobson ring version of Zariski’s lemma. -/
lemma specializeFinite {S : Scheme.{u}} (p : S ⟶ Spec (.of D)) [LocallyOfFiniteType p]
    (x : S) (hx : p x = closedPoint D) :
    ∃ y : S, x ⤳ y ∧ p y = closedPoint D ∧ (p.residueFieldMap y).hom.Finite := by
  obtain ⟨R,j,hj,a,rfl⟩ := S.exists_Spec_apply_eq x
  obtain ⟨m,hm,ha⟩ := Ideal.exists_le_maximal a.asIdeal a.isPrime.ne_top
  let k := R ⧸ m
  let : Field k := Ideal.Quotient.field m
  let t := sp (Ideal.Quotient.mk m) ≫ j
  let z := closedPoint k
  have hz : j a ⤳ t z := by
    apply Specializes.map _ j.continuous
    apply (PrimeSpectrum.le_iff_specializes _ _).mp
    intro b hb
    change Ideal.Quotient.mk m b ∈ z.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (ha hb)]
    exact z.asIdeal.zero_mem
  refine ⟨_,hz,?_,?_⟩
  · have e := hz.map p.continuous
    rw [hx] at e
    exact ((specializes_closedPoint _).antisymm e).eq
  apply RingHom.finite_of_algHom_finiteType_of_isJacobsonRing _
    (t.residueFieldMap z).hom
  change ((p.residueFieldMap (t z) ≫ t.residueFieldMap z).hom).FiniteType
  rw [← Scheme.residueFieldMap_comp]
  apply RingHom.FiniteType.of_comp_finiteType (f := ((Spec (.of D)).Γevaluation _).hom)
  change (((Spec (.of D)).Γevaluation _ ≫ (t ≫ p).residueFieldMap z).hom).FiniteType
  rw [Scheme.Γevaluation_naturality]
  have : IsFinite (sp (Ideal.Quotient.mk m)) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective)
  exact (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso
    ((Spec (.of k)).Γevaluation z)).2).finiteType.comp
    (HasRingHomProperty.appTop (P := @LocallyOfFiniteType) (t ≫ p) (by unfold t; infer_instance))

lemma sheetsChange {A B : Type u} [CommRing A] [CommRing B] (g : A →+* B)
    (I : Type u) [Finite I] :
    Nonempty ((baseChange (sp g)).obj (sheets A I) ≅ sheets B I) := by
  classical
  let := g.toAlgebra
  let := Fintype.ofFinite I
  have sq := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct A B (I → A))).flip
  let e := Algebra.TensorProduct.piScalarRight A B B I
  refine ⟨Over.isoMk (sq.isoPullback.symm ≪≫
    Scheme.Spec.mapIso e.symm.toRingEquiv.toCommRingCatIso.op) ?_⟩
  rw [Iso.trans_hom, Category.assoc]
  change sq.isoPullback.inv ≫ Spec.map _ ≫ sp (algebraMap B (I → B)) = _
  rw [sp, ← Spec.map_comp]
  have eq : CommRingCat.ofHom (algebraMap B (I → B)) ≫
      e.symm.toRingEquiv.toCommRingCatIso.op.hom.unop =
      CommRingCat.ofHom (algebraMap B (B ⊗[A] (I → A))) := by
    ext b : 2
    exact e.symm.commutes b
  rw [eq]
  exact sq.isoPullback_inv_snd

/-- Flatness lifts generalizations. Since the extended maximal ideal is already
prime, no strictly smaller prime can lie over the old closed point. -/
lemma genericImage {S : Scheme.{u}} (p : S ⟶ Spec (.of D))
    (ir : IsIrreducible (p ⁻¹' {closedPoint D}))
    (g : Spec (.of (PowerSeries E)) ⟶ S) [Flat g] (f : D →+* E)
    (hf : ∀ q : PrimeSpectrum E, sp f q = closedPoint D ↔ q = closedPoint E)
    (w : g ≫ p = sp PowerSeries.C ≫ sp f)
    (q : PrimeSpectrum (PowerSeries E))
    (hq : q.asIdeal = (maximalIdeal E).map (algebraMap E (PowerSeries E))) :
    g q = ir.genericPoint := by
  have hg := ir.isGenericPoint_genericPoint
    ((isClosed_singleton_closedPoint D).preimage p.continuous)
  have eq (a : PrimeSpectrum (PowerSeries E)) :
      g a ∈ p ⁻¹' {closedPoint D} ↔ q ≤ a := by
    change (g ≫ p) a = closedPoint D ↔ q.asIdeal ≤ a.asIdeal
    rw [w, Scheme.Hom.comp_apply, hf, hq, Ideal.map_le_iff_le_comap]
    exact ⟨fun h => (congrArg PrimeSpectrum.asIdeal h.symm).le,
      fun h => PrimeSpectrum.ext (le_antisymm (le_maximalIdeal
        (PrimeSpectrum.comap (PowerSeries.C (R := E)) a).isPrime.ne_top) h)⟩
  obtain ⟨b,hb,hbg⟩ := Flat.generalizingMap g (hg.specializes ((eq q).mpr le_rfl))
  have he := (eq b).mp (hbg.symm ▸ hg.mem)
  exact (le_antisymm he ((PrimeSpectrum.le_iff_specializes _ _).mpr hb) ▸ hbg :
    g q = ir.genericPoint)

abbrev Good {S : Scheme.{u}} (Y : Over S) (x : S) :=
  Etale (structureMap Y (S.fromSpecStalk x))

def iter {S T U V : Scheme.{u}} (Y : Over S) {a : T ⟶ S} {b : U ⟶ S}
    {i : V ⟶ T} {j : V ⟶ U} (w : i ≫ a = j ≫ b) :
    (baseChange i).obj ((baseChange a).obj Y) ≅
    (baseChange j).obj ((baseChange b).obj Y) :=
  (baseChangeComp i a).symm.app Y ≪≫
    eqToIso (congrArg (fun k => (baseChange k).obj Y) w) ≪≫
    (baseChangeComp j b).app Y

lemma goodPull {S T : Scheme.{u}} (Y : Over S) (a : T ⟶ S) (x : T)
    (h : Good Y (a x)) : Good ((baseChange a).obj Y) x := by
  let e := iter Y (Scheme.SpecMap_stalkMap_fromSpecStalk a (x := x)).symm
  rw [Good, structureMap, ← Over.w e.hom]
  have : Etale ((baseChange (Spec.map (a.stalkMap x))).obj
      ((baseChange (S.fromSpecStalk (a x))).obj Y)).hom :=
    MorphismProperty.pullback_snd _ _ h
  infer_instance

lemma goodGen {S : Scheme.{u}} (Y : Over S) {x y : S} (h : x ⤳ y)
    (hy : Good Y y) : Good Y x := by
  rw [Good, ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk h]
  let e := (baseChangeComp (Spec.map (S.presheaf.stalkSpecializes h))
    (S.fromSpecStalk y)).app Y
  rw [structureMap, ← Over.w e.hom]
  have : Etale ((baseChange (Spec.map (S.presheaf.stalkSpecializes h))).obj
      ((baseChange (S.fromSpecStalk y)).obj Y)).hom :=
    MorphismProperty.pullback_snd _ _ hy
  change Etale (e.hom.left ≫ ((baseChange (Spec.map (S.presheaf.stalkSpecializes h))).obj ((baseChange (S.fromSpecStalk y)).obj Y)).hom)
  infer_instance

lemma flatStalk (R : CommRingCat.{u}) (x : Spec R) : Flat ((Spec R).fromSpecStalk x) := by
  rw [Spec.fromSpecStalk_eq']
  apply (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
  exact RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat (S := (Spec.structureSheaf R).presheaf.stalk x) x.asIdeal.primeCompl)

lemma flatLift {S T U : Scheme.{u}} (i : T ⟶ S) [Mono i] (g : U ⟶ S) [Flat g]
    (h : U ⟶ T) (w : h ≫ i = g) : Flat h :=
  MorphismProperty.of_isPullback (P := @Flat)
    (IsPullback.of_horiz_isIso_mono (show CommSq (𝟙 U) h g i from ⟨by simp [w]⟩))
    inferInstance

lemma flatChart {S : Scheme.{u}} (g : Spec (.of E) ⟶ S) [Flat g] :
    ∃ (R : CommRingCat.{u}) (_ : Nontrivial R) (j : Spec R ⟶ S) (_ : IsOpenImmersion j)
      (a : Spec (.of E) ⟶ Spec R), Flat a ∧ a ≫ j = g := by
  obtain ⟨R,j,hj,x,hx⟩ := S.exists_Spec_apply_eq (g (closedPoint E))
  have hr : Set.range g ⊆ Set.range j := by
    rintro _ ⟨y,rfl⟩
    exact ((specializes_closedPoint y).map g.continuous).mem_open
      j.opensRange.isOpen ⟨x,hx⟩
  have : Nontrivial R := PrimeSpectrum.nontrivial x
  exact ⟨R,this,j,hj,_,flatLift j g _ (IsOpenImmersion.lift_fac j g hr),
    IsOpenImmersion.lift_fac j g hr⟩

lemma compareTube {T : Scheme.{u}} (X : SchemeOverRing (PowerSeries E))
    (Z : Over (punctured E).toScheme)
    (e : (baseChange (tube E).ι).obj X ≅ (baseChange (project E)).obj Z)
    (a b : T ⟶ Spec (.of (PowerSeries E))) (w : a ≫ sp PowerSeries.C = b ≫ sp PowerSeries.C)
    (W : T.Opens) (ha : W ≤ a ⁻¹ᵁ tube E) (hb : W ≤ b ⁻¹ᵁ tube E) :
    Nonempty ((baseChange W.ι).obj ((baseChange a).obj X) ≅
      (baseChange W.ι).obj ((baseChange b).obj X)) := by
  let i := a.resLE _ _ ha
  let j := b.resLE _ _ hb
  have h : i ≫ project E = j ≫ project E := by
    apply (cancel_mono (punctured E).ι).mp
    unfold i j project tube
    rw [Category.assoc, Category.assoc, morphismRestrict_ι,
      ← Category.assoc, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι,
      Category.assoc, Category.assoc]
    exact congrArg (W.ι ≫ ·) w
  exact ⟨iter X (Scheme.Hom.resLE_comp_ι a ha).symm ≪≫ (baseChange i).mapIso e ≪≫
    iter Z h ≪≫ (baseChange j).mapIso e.symm ≪≫ iter X (Scheme.Hom.resLE_comp_ι b hb)⟩

lemma goodDown {S : Scheme.{u}} (Y : Over S) {R : CommRingCat.{u}}
    (a : Spec R ⟶ S) [Flat a] (x : Spec R) (h : Good ((baseChange a).obj Y) x) :
    Good Y (a x) := by
  have := flatStalk R x
  have he := transport ((baseChangeComp ((Spec R).fromSpecStalk x) a).app Y) h
  have hd := descend Y (_ ≫ a) he (closedPoint _)
  rw [Scheme.Hom.comp_apply, Scheme.fromSpecStalk_closedPoint] at hd
  exact hd

lemma restrictEtale {S T : Scheme.{u}} (Y : Over S) (W : S.Opens)
    (he : Etale (structureMap Y W.ι)) (g : T ⟶ S) (V : T.Opens)
    (hv : V ≤ g ⁻¹ᵁ W) :
    Etale (structureMap ((baseChange g).obj Y) V.ι) :=
  transport (iter Y (Scheme.Hom.resLE_comp_ι g hv).symm)
    (MorphismProperty.pullback_snd _ _ he)

variable [IsDomain D] [IsNoetherianRing D] [IsIntegrallyClosed D]

/-- Transport recovery from the affine normalization to any flat affine test scheme. -/
lemma recoverChart (X : SchemeOverRing D) (Y : Over X.left) (hn : NormalCharts X Y)
    (hd : 2 ≤ ringKrullDim D) {B T : CommRingCat.{u}} [Nontrivial B]
    (j : Spec B ⟶ X.left) [IsOpenImmersion j] (a : Spec T ⟶ Spec B) [Flat a]
    (W : (Spec T).Opens) (hw : W = (a ≫ j ≫ X.hom) ⁻¹ᵁ punctured D) :
    IsIso (projection ((baseChange a).obj ((baseChange j).obj Y)) W.ι).appTop := by
  obtain ⟨d,hd'⟩ := Spec.map_surjective (j ≫ X.hom)
  let := d.hom.toAlgebra
  obtain ⟨_,_,_,_,C,_,_,hc,⟨e⟩⟩ := hn B j hd'.symm
  obtain ⟨b,rfl⟩ := Spec.map_surjective a
  let := b.hom.toAlgebra
  have : Module.Flat B T := (HasRingHomProperty.Spec_iff (P := @Flat)).mp ‹Flat (Spec.map b)›
  let N := integralClosure B C
  let i : T →+* N ⊗[B] T := Algebra.TensorProduct.includeRight.toRingHom
  have sq := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct B N T)
  let Z := Over.mk (sp i)
  let u : Z ≅ (baseChange (Spec.map b)).obj (Over.mk (sp (algebraMap B N))) :=
    Over.isoMk sq.isoPullback sq.isoPullback_hom_snd
  apply compareRecovered _ _ (u ≪≫ (baseChange (Spec.map b)).mapIso e.symm)
  apply projectionIso
  rw [hw, ← hd']
  change IsIso (sp i ⁻¹ᵁ (Spec.map b ≫ Spec.map d) ⁻¹ᵁ punctured D).ι.appTop
  rw [← Scheme.Hom.comp_preimage, ← Category.assoc, sp, ← Spec.map_comp]
  have h : b ≫ CommRingCat.ofHom i = CommRingCat.ofHom (algebraMap B N) ≫
      CommRingCat.ofHom (algebraMap N (N ⊗[B] T)) :=
    (CommRingCat.isPushout_tensorProduct B N T).w.symm
  rw [h, ← Spec.map_comp]
  exact recoveredOpen _ ((EtaNormalRecovery.recovery D B C hd hc).2.2 T)

lemma recoveredSeries (X : SchemeOverRing D) (Y : Over X.left) (hn : NormalCharts X Y)
    (hd : 2 ≤ ringKrullDim D) (g : Spec (.of E) ⟶ X.left) [Flat g]
    {T : CommRingCat.{u}} (a : Spec T ⟶ Spec (.of E)) [Flat a]
    (W : (Spec T).Opens) (hw : W = (a ≫ g ≫ X.hom) ⁻¹ᵁ punctured D) :
    IsIso (projection ((baseChange a).obj ((baseChange g).obj Y)) W.ι).appTop := by
  obtain ⟨B,_,j,_,c,_,hc⟩ := flatChart g
  have w : (a ≫ c) ≫ j = a ≫ g := by rw [Category.assoc,hc]
  apply compareRecovered _ _ (iter Y w)
  apply recoverChart X Y hn hd j (a ≫ c)
  rw [Category.assoc, ← Category.assoc c, hc, hw]

lemma completion [IsNoetherianRing E] (X : SchemeOverRing E)
    [SmoothOfRelativeDimension 1 X.hom] (s : Spec (.of E) ⟶ X.left) (hs : s ≫ X.hom = 𝟙 _) :
    ∃ (g : Spec (.of (PowerSeries E)) ⟶ X.left), Flat g ∧
      g ≫ X.hom = sp PowerSeries.C ∧ sp PowerSeries.constantCoeff ≫ g = s ∧
      Flat (sp (PowerSeries.C (R := E))) ∧
      ∃ q : PrimeSpectrum (PowerSeries E),
        q.asIdeal = (maximalIdeal E).map (algebraMap E (PowerSeries E)) := by
  obtain ⟨B,_,_,j,r,_,hj,hs',e,he,hf,hp,-⟩ := EtaFormalChart.completionChart X s hs
  let c := e.toRingEquiv.toRingHom.comp (algebraMap B _)
  have : Flat (sp c) := (HasRingHomProperty.Spec_iff (P := @Flat)).mpr hf
  have h : (sp c ≫ j) ≫ X.hom = sp PowerSeries.C := by
    rw [Category.assoc,hj,sp,sp,← Spec.map_comp]
    congr 1
    ext x : 2
    change e (algebraMap B _ (algebraMap E B x)) = _
    rw [← IsScalarTower.algebraMap_apply,e.commutes]
    rfl
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  refine ⟨sp c ≫ j,inferInstance,h,?_,h ▸ (inferInstance : Flat ((sp c ≫ j) ≫ X.hom)),
    ⟨_,hp⟩,rfl⟩
  rw [← Category.assoc,sp,sp,← Spec.map_comp,← hs']
  exact congrArg (fun b : B →+* E => sp b ≫ j) he

omit [IsDomain D] [IsNoetherianRing D] [IsIntegrallyClosed D] in
lemma tubeEq (X : SchemeOverRing D) (g : Spec (.of (PowerSeries E)) ⟶ X.left)
    (f : D →+* E)
    (hf : ∀ q : PrimeSpectrum E, sp f q = closedPoint D ↔ q = closedPoint E)
    (w : g ≫ X.hom = sp PowerSeries.C ≫ sp f) :
    tube E = (g ≫ X.hom) ⁻¹ᵁ punctured D := by
  have e : punctured E = sp f ⁻¹ᵁ punctured D := by
    apply TopologicalSpace.Opens.ext
    apply Set.ext
    intro a
    exact not_congr (hf a).symm
  rw [w, Scheme.Hom.comp_preimage, ← e]
  rfl

/-- Compare the two copies of the completed model over the product of
the formal charts. On the tube they both come from the same zero section.
Both affine models are recovered, so the comparison extends. -/
lemma doubleIso [IsNoetherianRing E] (X : SchemeOverRing D) (Y : Over X.left)
    [IsFinite Y.hom] (hn : NormalCharts X Y) (hd : 2 ≤ ringKrullDim D)
    (he : Etale (structureMap Y (X.hom ⁻¹ᵁ punctured D).ι))
    (g : Spec (.of (PowerSeries E)) ⟶ X.left) [Flat g]
    (hv : tube E = (g ≫ X.hom) ⁻¹ᵁ punctured D)
    (dep : 2 ≤ Depth.depth E E)
    {T : CommRingCat.{u}} (a b : Spec T ⟶ Spec (.of (PowerSeries E))) [Flat a] [Flat b]
    (w : a ≫ sp PowerSeries.C = b ≫ sp PowerSeries.C) :
    let M := (baseChange g).obj Y
    Nonempty ((baseChange a).obj M ≅ (baseChange b).obj M) := by
  intro M
  let V := (baseChange (tube E).ι).obj M
  have fm : IsFinite M.hom := MorphismProperty.pullback_snd _ _ ‹IsFinite Y.hom›
  have : IsFinite V.hom := MorphismProperty.pullback_snd _ _ fm
  have : Etale V.hom := restrictEtale Y _ he g _ hv.le
  obtain ⟨_,_,⟨e⟩⟩ := fromZero E dep V
  let W := a ⁻¹ᵁ tube E
  have wb : W = b ⁻¹ᵁ tube E := by
    unfold W tube
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage]
    exact congrArg (fun u => u ⁻¹ᵁ punctured E) w
  obtain ⟨i⟩ := compareTube M _ e a b w W le_rfl wb.le
  have ra : IsIso (projection ((baseChange a).obj M) W.ι).appTop :=
    recoveredSeries X Y hn hd g a W (by rw [Scheme.Hom.comp_preimage,← hv])
  have rb : IsIso (projection ((baseChange b).obj M) W.ι).appTop :=
    recoveredSeries X Y hn hd g b W (by rw [Scheme.Hom.comp_preimage,← hv,wb])
  have aff (k : Spec T ⟶ Spec (.of (PowerSeries E))) :
      IsAffine ((baseChange k).obj M).left := by
    have : IsFinite ((baseChange k).obj M).hom := MorphismProperty.pullback_snd _ _ fm
    exact isAffine_of_isAffineHom ((baseChange k).obj M).hom
  have := aff a
  have := aff b
  exact extendIso _ _ W i

lemma doublePoint {S : Scheme.{u}} {R : CommRingCat.{u}} (u : Spec R ⟶ S) [Flat u]
    (x y : Spec R) (h : u x = u y) :
    ∃ (T : CommRingCat.{u}) (a b : Spec T ⟶ Spec R) (_ : Flat a) (_ : Flat b),
      a ≫ u = b ≫ u ∧ ∃ z : Spec T, a z = x ∧ b z = y := by
  obtain ⟨v,hv,hv'⟩ := Scheme.Pullback.exists_preimage_pullback x y h
  obtain ⟨T,j,hj,z,hz⟩ := (pullback u u).exists_Spec_apply_eq v
  refine ⟨T,j ≫ pullback.fst u u,j ≫ pullback.snd u u,inferInstance,inferInstance,
    by rw [Category.assoc, Category.assoc,pullback.condition],z,?_,?_⟩
  · rw [Scheme.Hom.comp_apply,hz,hv]
  · rw [Scheme.Hom.comp_apply,hz,hv']

/-- Use the comparison on an affine neighbourhood of a point of the fibre product
over the pair (x,y). The first projection pulls étaleness up and the second descends it. -/
lemma propagate [IsNoetherianRing E] (X : SchemeOverRing D) (Y : Over X.left)
    [IsFinite Y.hom] (hn : NormalCharts X Y) (hd : 2 ≤ ringKrullDim D)
    (he : Etale (structureMap Y (X.hom ⁻¹ᵁ punctured D).ι))
    (g : Spec (.of (PowerSeries E)) ⟶ X.left) [Flat g]
    (hv : tube E = (g ≫ X.hom) ⁻¹ᵁ punctured D)
    (dep : 2 ≤ Depth.depth E E) [Flat (sp (PowerSeries.C (R := E)))]
    (x y : Spec (.of (PowerSeries E))) (h : sp PowerSeries.C x = sp PowerSeries.C y)
    (hx : Good Y (g x)) : Good Y (g y) := by
  obtain ⟨T,a,b,_,_,w,z,rfl,rfl⟩ := doublePoint _ x y h
  obtain ⟨i⟩ := doubleIso X Y hn hd he g hv dep a b w
  apply goodDown Y g
  apply goodDown _ b
  exact transport ((baseChange ((Spec T).fromSpecStalk z)).mapIso i.symm)
    (goodPull _ a z (goodPull Y g _ hx))

def genericCompare (M : SchemeOverRing (PowerSeries D)) :
    let k := sp (algebraMap D (FractionRing D))
    let t := sp (PowerSeries.constantCoeff (R := D))
    (genericZero D).obj M ≅ (baseChange (pullback.snd (punctured D).ι k)).obj
      ((baseChange k).obj ((baseChange t).obj M)) := by
  intro k t
  let j := pullback.fst (punctured D).ι k
  have h : zero D ≫ (tube D).ι = (punctured D).ι ≫ t := Scheme.Hom.resLE_comp_ι _ _
  exact (baseChange j).mapIso (iter M h) ≪≫
    iter ((baseChange t).obj M) (pullback.condition (f := (punctured D).ι) (g := k))

/-- On the original section the generic trivialization identifies the two generic
zero restrictions. Apply the formal splitting theorem with recovery on both sides. -/
lemma initialSplit (X : SchemeOverRing D) (Y : Over X.left) [IsFinite Y.hom]
    (hn : NormalCharts X Y) (hd : 2 ≤ ringKrullDim D)
    (he : Etale (structureMap Y (X.hom ⁻¹ᵁ punctured D).ι))
    (dep : 2 ≤ Depth.depth D D)
    (s : Spec (.of D) ⟶ X.left) (I : Type u) [Finite I]
    (hs : (baseChange (sp (algebraMap D (FractionRing D)) ≫ s)).obj Y ≅
        sheets (FractionRing D) I)
    (g : Spec (.of (PowerSeries D)) ⟶ X.left) [Flat g]
    (wg : g ≫ X.hom = sp PowerSeries.C) (ws : sp PowerSeries.constantCoeff ≫ g = s)
    [Flat (sp (PowerSeries.C (R := D)))] :
    Etale (structureMap Y g) := by
  let M := (baseChange g).obj Y
  let Z := sheets (PowerSeries D) I
  let k := sp (algebraMap D (FractionRing D))
  let t := sp (PowerSeries.constantCoeff (R := D))
  have ei : (baseChange t).obj M ≅ (baseChange s).obj Y :=
    (baseChangeComp t g).symm.app Y ≪≫ eqToIso (congrArg (fun a => (baseChange a).obj Y) ws)
  obtain ⟨et⟩ := sheetsChange (PowerSeries.constantCoeff (R := D)) I
  obtain ⟨ek⟩ := sheetsChange (algebraMap D (FractionRing D)) I
  let r := (baseChange k).mapIso ei ≪≫ (baseChangeComp k s).symm.app Y ≪≫
    hs ≪≫ ek.symm ≪≫ (baseChange k).mapIso et.symm
  let i : (genericZero D).obj M ≅ (genericZero D).obj Z :=
    genericCompare M ≪≫ (baseChange (pullback.snd (punctured D).ι k)).mapIso r ≪≫
      (genericCompare Z).symm
  have : Module.Flat D (PowerSeries D) :=
    RingHom.flat_algebraMap_iff.mp ((HasRingHomProperty.Spec_iff (P := @Flat)).mp
      (show Flat (sp (algebraMap D (PowerSeries D))) from ‹Flat (sp (PowerSeries.C (R := D)))›))
  have fm : IsFinite M.hom := MorphismProperty.pullback_snd _ _ ‹IsFinite Y.hom›
  have fz : IsFinite Z.hom := finiteSp (PowerSeries D) (I → PowerSeries D)
  have ez : Etale Z.hom := etaleSheets _ _
  have : Etale (structureMap Z (tube D).ι) := MorphismProperty.pullback_snd _ _ ez
  have : Etale (structureMap M (tube D).ι) :=
    restrictEtale Y _ he g _ (by rw [← Scheme.Hom.comp_preimage,wg]; exact le_rfl)
  have : IsIso (projection Z (tube D).ι).appTop := sheetsRecovered D I hd
  have : IsIso (projection M (tube D).ι).appTop := by
    apply compareRecovered _ _ ((baseChangeId _).app M)
    exact recoveredSeries X Y hn hd g (𝟙 _) _ (by rw [Category.id_comp,wg]; rfl)
  obtain ⟨e⟩ := formalSplit D hd dep M Z i
  exact transport e ez

lemma aboveGeneric (X : SchemeOverRing D) [SmoothOfRelativeDimension 1 X.hom]
    (ir : IsIrreducible (X.hom ⁻¹' {closedPoint D}))
    (Y : Over X.left) [IsFinite Y.hom]
    (hn : NormalCharts X Y) (hd : 2 ≤ ringKrullDim D)
    (he : Etale (structureMap Y (X.hom ⁻¹ᵁ punctured D).ι))
    (dep : 2 ≤ Depth.depth D D)
    (s : Spec (.of D) ⟶ X.left) (hs : s ≫ X.hom = 𝟙 _) (I : Type u) [Finite I]
    (hi : (baseChange (sp (algebraMap D (FractionRing D)) ≫ s)).obj Y ≅
        sheets (FractionRing D) I) : Good Y ir.genericPoint := by
  obtain ⟨g,_,wg,ws,_,q,hq⟩ := completion X s hs
  have w : g ≫ X.hom = sp PowerSeries.C ≫ sp (RingHom.id D) := by
    rw [wg, show sp (RingHom.id D) = 𝟙 _ from Spec.map_id _,Category.comp_id]
  rw [← genericImage X.hom ir g (RingHom.id D) (fun _ => Iff.rfl) w q hq]
  exact descend Y g (initialSplit X Y hn hd he dep s I hi g wg ws) q

lemma atFinite (X : SchemeOverRing D) [SmoothOfRelativeDimension 1 X.hom]
    (ir : IsIrreducible (X.hom ⁻¹' {closedPoint D}))
    (Y : Over X.left) [IsFinite Y.hom]
    (hn : NormalCharts X Y) (hd : 2 ≤ ringKrullDim D)
    (he : Etale (structureMap Y (X.hom ⁻¹ᵁ punctured D).ι))
    (dep : 2 ≤ Depth.depth D D) (hg : Good Y ir.genericPoint)
    (x : X.left) (hx : X.hom x = closedPoint D)
    (hfin : (X.hom.residueFieldMap x).hom.Finite) : Good Y x := by
  obtain ⟨E,_,_,_,f,s,_,_,hf,hs,hx',hp,-⟩ := EtaFormalChart.liftSection X x hx hfin
  have : Flat (sp f) := (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
    (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hf).1
  let X' := (baseChange (sp f)).obj X
  let p := projection X (sp f)
  have : Flat p := inferInstanceAs (Flat (pullback.fst X.hom (sp f)))
  have : SmoothOfRelativeDimension 1 X'.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd X.hom (sp f)))
  let s' : Spec (.of E) ⟶ X'.left :=
    pullback.lift s (𝟙 _) (hs.trans (Category.id_comp _).symm)
  obtain ⟨a,_,wa,sa,_,q,hq⟩ := completion X' s' (pullback.lift_snd ..)
  let g := a ≫ p
  have : Flat g := by unfold g; infer_instance
  have w : g ≫ X.hom = sp PowerSeries.C ≫ sp f := by
    rw [show g = a ≫ p from rfl,Category.assoc,
      show p ≫ X.hom = X'.hom ≫ sp f from pullback.condition,
      ← Category.assoc,wa]
  have hq' := genericImage X.hom ir g f hp w q hq
  have hgood : Good Y (g q) := hq'.symm ▸ hg
  let t := sp (PowerSeries.constantCoeff (R := E))
  have eq : sp (PowerSeries.C (R := E)) q = sp (PowerSeries.C (R := E)) (t (closedPoint E)) := by
    have ht : t ≫ sp PowerSeries.C = 𝟙 _ := by
      unfold t sp
      rw [← Spec.map_comp]
      exact (congrArg Spec.map (show CommRingCat.ofHom (PowerSeries.C (R := E)) ≫
        CommRingCat.ofHom PowerSeries.constantCoeff = 𝟙 _ by
          ext b : 2
          exact PowerSeries.constantCoeff_C b)).trans (Spec.map_id _)
    rw [← Scheme.Hom.comp_apply, ht]
    apply PrimeSpectrum.ext
    refine le_antisymm (le_maximalIdeal (PrimeSpectrum.comap (PowerSeries.C (R := E)) q).isPrime.ne_top) ?_
    exact Ideal.map_le_iff_le_comap.mp hq.ge
  have h := propagate X Y hn hd he g (tubeEq X g f hp w) (depthChange f hf dep)
    q _ eq hgood
  have htg : t ≫ g = s := by
    rw [show g = a ≫ p from rfl,← Category.assoc,show t ≫ a = s' from sa]
    exact pullback.lift_fst ..
  rwa [← Scheme.Hom.comp_apply,htg,hx'] at h

theorem higher : Specs.GeoVolumeTwo.EtaHigherCover.higher.{u} := by
  intro D _ _ _ _ _ hd X _ s hs ir Y _ hn he I _ hi x hx
  have dep : 2 ≤ Depth.depth D D := by
    have hb := RegDepth.depth_bound D
    rw [min_eq_left hd] at hb
    exact WithBot.coe_le_coe.mp hb
  have hg := aboveGeneric X ir Y hn hd he dep s hs I hi.some
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨y,hxy,hy,hfin⟩ := specializeFinite X.hom x hx
  exact goodGen Y hxy (atFinite X ir Y hn hd he dep hg y hy hfin)

end GeoVolumeTwo.EtaHigherCover
