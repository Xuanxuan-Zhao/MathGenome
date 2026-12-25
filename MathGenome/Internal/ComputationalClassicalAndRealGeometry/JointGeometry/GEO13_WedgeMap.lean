import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_WedgeMap
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

noncomputable section

open CategoryTheory CategoryTheory.Limits
open JointGeometry.Spectra.Specs JointGeometry.EM.Specs
open JointGeometry.CWReplacement.Specs JointGeometry.StableWedges.Specs
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.StableExact.Specs (Cohomology)
open scoped DirectSum

universe u

namespace JointGeometry.WedgeMap

open JointGeometry.WedgeMap.Specs

open private shiftNat_omega from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM
open private piWindow omegaWindow_ι_isIso from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
open private strictWedgeDesc_fac strictProductLift from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableWedges

private theorem shift_stage (D : Family.{u}) (d k : ℕ) :
    (convenientShift (d : ℤ) (spectrum D)).obj.stage k = (D.K (k + d)).toBasedSpace := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    change (forwardShift^[d + 1] (spectrum D).obj).stage k = _
    rw [Function.iterate_succ_apply']
    change (convenientShift (d : ℤ) (spectrum D)).obj.stage (k + 1) = _
    rw [ih, show k + 1 + d = k + (d + 1) by omega]

private def shiftPiAtStage (D : Family.{u}) (d : ℕ) (j : ℤ) :
    let X := (D.K (tailStart j + d)).toBasedSpace
    stablePi (convenientShift (d : ℤ) (spectrum D)).obj j ≃+
      Additive (HomotopyGroup.Pi (excessDegree j + 2) X X.point) := by
  let E := (convenientShift (d : ℤ) (spectrum D)).obj
  have hι : IsIso (colimit.ι (stablePiDiagram E j) 0) :=
    omegaWindow_ι_isIso E (shiftNat_omega D d) (tailStart j) (excessDegree j) 0
  refine (asIso (colimit.ι (stablePiDiagram E j) 0)).symm.addCommGroupIsoToAddEquiv.trans ?_
  change Additive (HomotopyGroup.Pi (excessDegree j + 2)
    (E.stage (tailStart j)) (E.stage (tailStart j)).point) ≃+ _
  rw [show E.stage (tailStart j) = _ from shift_stage D d (tailStart j)]

private theorem shiftPi_subsingleton (D : Family.{u}) {d : ℕ} {j : ℤ} (h : j ≠ d) :
    Subsingleton (stablePi (convenientShift (d : ℤ) (spectrum D)).obj j) := by
  have hn : excessDegree j + 1 + 1 ≠ tailStart j + d := by
    have := tail_degree j 0
    omega
  have := (D.homotopyGroups (tailStart j + d)).1 (excessDegree j + 1) hn
  exact (shiftPiAtStage D d j).injective.subsingleton

private theorem shiftPi_in_degree (D : Family.{u}) {d : ℕ} {j : ℤ} (h : (d : ℤ) = j) :
    Nonempty (stablePi (convenientShift (d : ℤ) (spectrum D)).obj j ≃+ F₂) := by
  have hn : excessDegree j + 1 + 1 = tailStart j + d := by
    have := tail_degree j 0
    omega
  obtain ⟨a⟩ := (D.homotopyGroups (tailStart j + d)).2.1 (excessDegree j + 1) hn
  exact ⟨(shiftPiAtStage D d j).trans a.toAdditive⟩

theorem assembly : Expected.assembly.{u} := by
  intro D J E e x
  let T := summands D e
  obtain ⟨h⟩ := JointGeometry.StableExact.omegaProduct T (fun i => shiftNat_omega D (e i))
  let s := Fan.mk (stableLocalization.obj E) x
  refine ⟨h.lift s, fun i => ?_, fun f hf => ?_⟩
  · exact h.fac s ⟨i⟩
  · apply h.hom_ext
    rintro ⟨i⟩
    exact (hf i).trans (h.fac s ⟨i⟩).symm

theorem wedgeComparison : Expected.wedgeComparison.{u} := by
  classical
  intro D J e he
  let T := summands D e
  choose C r hC _hlevel hr using fun i => JointGeometry.CWReplacement.cwReplacement (T i)
  let h := JointGeometry.StableWedges.wedgeToProduct r
  refine ⟨C, r, h, hC, hr, ?_, ?_, ?_⟩
  · intro i
    dsimp only [h, JointGeometry.StableWedges.wedgeToProduct]
    rw [← Category.assoc, strictWedgeDesc_fac, JointGeometry.StableWedges.strictProductLift_fac]
    exact dite_eq_left rfl
  · intro i k hik n x
    dsimp only [h, JointGeometry.StableWedges.wedgeToProduct]
    rw [← Category.assoc, strictWedgeDesc_fac, JointGeometry.StableWedges.strictProductLift_fac]
    erw [dite_eq_right hik]
    rfl
  · refine JointGeometry.StableWedges.wedgeToProduct_isStableEquivalence C T hC
      (fun i => shiftNat_omega D (e i)) r hr (fun j => ?_)
    apply (he j.toNat).subset
    intro i hi
    have hj : (e i : ℤ) = j := by
      by_contra hn
      exact hi (shiftPi_subsingleton D (Ne.symm hn))
    change e i = j.toNat
    omega

theorem productHomotopy : Expected.productHomotopy.{u} := by
  classical
  intro D J e j
  let T := summands D e
  let M (i : J) := stablePi (T i).obj j
  let I := {i // (e i : ℤ) = j}
  let a (i : I) : M i ≃+ F₂ := Classical.choice (shiftPi_in_degree D i.property)
  let restrict : (∀ i, M i) →+ (I → F₂) :=
    AddMonoidHom.mk' (fun z i => a i (z i)) (fun z z' => funext fun i => (a i).map_add _ _)
  have hb : Function.Bijective restrict := by
    constructor
    · intro z z' h
      funext i
      by_cases hi : (e i : ℤ) = j
      · exact (a ⟨i, hi⟩).injective (congrFun h ⟨i, hi⟩)
      · exact (shiftPi_subsingleton D (Ne.symm hi)).elim _ _
    · intro v
      refine ⟨fun i => if hi : (e i : ℤ) = j then (a ⟨i, hi⟩).symm (v ⟨i, hi⟩) else 0, ?_⟩
      funext i
      change a i (if hi : (e i : ℤ) = j then (a ⟨i, hi⟩).symm (v ⟨i, hi⟩) else 0) = v i
      rw [dite_eq_left i.property, AddEquiv.apply_symm_apply]
  have hp := JointGeometry.StableExact.omegaProductPi T (fun i => shiftNat_omega D (e i)) j
  exact ⟨a, AddEquiv.ofBijective (restrict.comp (productPiComparison T j)) (hb.comp hp),
    fun _ _ => rfl⟩

/-- Under the coherent shift comparison, precomposition with a generator
followed by a translated operation is exactly shifted composition. -/
theorem shiftedClassEquiv_comp_placeOperation (S : ShiftModel.{u}) (D : Family.{u})
    {E : ConvenientSpectrum.{u}} (d : ℕ) (q : ℤ)
    (x : Cohomology E (spectrum D) (d : ℤ))
    (a : ShiftedClass S D (spectrum D) (q - d)) :
    shiftedClassEquiv S D E q (x ≫ placeOperation S D d q a) =
      letI := S.shift
      (shiftedClassEquiv S D E (d : ℤ) x).comp a (sub_add_cancel q d) := by
  let := S.shift
  change (x ≫ placeOperation S D d q a) ≫ (S.comparison q (spectrum D)).hom =
    ShiftedHom.comp (x ≫ (S.comparison (d : ℤ) (spectrum D)).hom) a (sub_add_cancel q d)
  simp only [placeOperation, ShiftedHom.comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

section Cohomology

variable [Preadditive stableCategory.{u}]

private def precompose {X Y Z : stableCategory.{u}} (f : X ⟶ Y) : (Y ⟶ Z) →+ (X ⟶ Z) :=
  AddMonoidHom.mk' (fun a => f ≫ a) (fun a b => by rw [Preadditive.comp_add])

private def placeOperationEquiv (S : ShiftModel.{u}) (D : Family.{u}) (d : ℕ) (q : ℤ) :
    ShiftedClass S D (spectrum D) (q - d) ≃+
      Cohomology (convenientShift (d : ℤ) (spectrum D)) (spectrum D) q := by
  letI := S.shift
  let F := shiftFunctor stableCategory (d : ℤ)
  let FF : F.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful F
  letI : HasBinaryProducts stableCategory.{u} := JointGeometry.EM.SpectrumProducts.stableHasBinaryProducts
  letI : F.Additive := Functor.additive_of_preserves_binary_products F
  let e := S.comparison (d : ℤ) (spectrum D)
  let t := (shiftFunctorAdd' stableCategory (q - d) (d : ℤ) q (sub_add_cancel q d)).app
    (stableLocalization.obj (spectrum D))
  let v := S.comparison q (spectrum D)
  let b : ShiftedClass S D (spectrum D) (q - d) ≃
      Cohomology (convenientShift (d : ℤ) (spectrum D)) (spectrum D) q :=
    ((FF.homEquiv.trans e.symm.homFromEquiv).trans t.symm.homToEquiv).trans v.symm.homToEquiv
  refine AddEquiv.ofBijective (AddMonoidHom.mk' (placeOperation S D d q) ?_) ?_
  · intro a a'
    simp only [placeOperation, Functor.map_add, Preadditive.add_comp,
      Preadditive.comp_add]
  · convert b.bijective using 1
    funext a
    change e.hom ≫ F.map a ≫ t.inv ≫ v.inv = ((e.hom ≫ F.map a) ≫ t.inv) ≫ v.inv
    simp only [Category.assoc]

end Cohomology

private theorem directSum_toProduct_bijective {J : Type u} (G : J → Type (u + 1))
    [∀ i, AddCommGroup (G i)] (hf : {i | ¬ Subsingleton (G i)}.Finite) :
    Function.Bijective (DirectSum.coeFnAddMonoidHom G) := by
  classical
  refine ⟨DFunLike.coe_injective, ?_⟩
  intro a
  have ha : {i | a i ≠ 0}.Finite := hf.subset (fun i hi h => hi (h.elim _ _))
  refine ⟨DFinsupp.mk ha.toFinset (fun i => a i), ?_⟩
  funext i
  change DFinsupp.mk ha.toFinset (fun i => a i) i = a i
  by_cases hi : a i = 0
  · simp [DFinsupp.mk_apply, hi]
  · exact DFinsupp.mk_of_mem (ha.mem_toFinset.mpr hi)

open JointGeometry.StableExact.Biproducts (constantConvenientMap localizationMap_constant)

theorem cohomologyIso : Specs.Expected.cohomologyIso.{u} := by
  classical
  intro inst S D J E e he hneg x hx f hf q
  let := S.shift
  let T := summands D e
  let P := productSpectrum T
  let L := stableLocalization.{u}
  let H := spectrum D
  change L.obj E ⟶ L.obj P at f
  let G (i : J) := ShiftedClass S D H (q - e i)
  obtain ⟨b, hb⟩ := hx q
  obtain ⟨C, r, h, hC, hr, hd, ho, hs⟩ := wedgeComparison D e he
  let : IsIso (L.map h) := convenientStableEquivalence.Q_inverts h hs
  let (i : J) : IsIso (L.map (r i)) := convenientStableEquivalence.Q_inverts _ (hr i)
  let coordinate (i : J) : L.obj (C i) ⟶ L.obj P :=
    L.map (convenientWedgeSummand C i) ≫ L.map h
  let read : Cohomology P H q →+ (∀ i, Cohomology (C i) H q) :=
    AddMonoidHom.pi fun i => precompose (coordinate i)
  have hread : Function.Bijective read := by
    let eh := (asIso (L.map h)).symm.homFromEquiv (Z := L.obj (convenientShift q H))
    have hw := JointGeometry.StableExact.wedgeCohomology C hC H q
    have hreadEq : (fun (g : Cohomology P H q) i =>
        L.map (convenientWedgeSummand C i) ≫ eh g) = read := by
      funext g i
      exact (Category.assoc (L.map (convenientWedgeSummand C i)) (L.map h) g).symm
    rw [← hreadEq]
    exact hw.comp eh.bijective
  let place (i : J) : G i ≃+ (L.obj (T i) ⟶ L.obj (convenientShift q H)) :=
    placeOperationEquiv S D (e i) q
  let gen (i : J) : L.obj E ⟶ L.obj (T i) := x i
  have hgen (i : J) : f ≫ L.map (productProjection T i) = gen i := hf i
  let write : (⨁ i, G i) →+ Cohomology P H q :=
    DirectSum.toAddMonoid fun i =>
      (precompose (L.map (productProjection T i))).comp (place i).toAddMonoidHom
  have write_of (i : J) (a : G i) :
      write (DirectSum.of G i a) = L.map (productProjection T i) ≫ place i a := by
    dsimp only [write]
    rw [DirectSum.toAddMonoid_of]
    rfl
  let intoC (i : J) : G i ≃+ Cohomology (C i) H q :=
    (place i).trans ⟨(asIso (L.map (r i))).symm.homFromEquiv,
      fun a b => by
        change L.map (r i) ≫ (a + b) = (L.map (r i) ≫ a) + (L.map (r i) ≫ b)
        rw [Preadditive.comp_add]⟩
  let allIntoC := AddEquiv.piCongrRight intoC
  have hmatrix : read.comp write =
      allIntoC.toAddMonoidHom.comp (DirectSum.coeFnAddMonoidHom G) := by
    apply DirectSum.addHom_ext
    intro i a
    funext k
    have compDiag : coordinate i ≫ L.map (productProjection T i) = L.map (r i) := by
      change (L.map (convenientWedgeSummand C i) ≫ L.map h) ≫
        L.map (productProjection T i) = L.map (r i)
      rw [Category.assoc, ← L.map_comp, ← L.map_comp, hd]
    have compOff (hk : k ≠ i) :
        coordinate k ≫ L.map (productProjection T i) = 0 := by
      have hz : convenientWedgeSummand C k ≫ h ≫ productProjection T i =
          constantConvenientMap (C k) (T i) :=
        ObjectProperty.hom_ext _ (SpectrumMap.ext (ho k i hk))
      change (L.map (convenientWedgeSummand C k) ≫ L.map h) ≫
        L.map (productProjection T i) = 0
      rw [Category.assoc, ← L.map_comp, ← L.map_comp, hz, localizationMap_constant]
    change read (write (DirectSum.of G i a)) k = intoC k (DirectSum.of G i a k)
    rw [write_of]
    change coordinate k ≫ (L.map (productProjection T i) ≫ place i a) =
      intoC k (DirectSum.of G i a k)
    rw [← Category.assoc]
    by_cases hk : k = i
    · subst k
      rw [compDiag, DirectSum.of_eq_same]
      rfl
    · rw [compOff hk, zero_comp, DirectSum.of_eq_of_ne _ _ _ hk, map_zero]
  have hfinite : {i | ¬ Subsingleton (G i)}.Finite := by
    apply (Set.finite_iUnion (f := fun d : Fin (q.toNat + 1) => {i | e i = d.val})
      (fun d => he d.val)).subset
    intro i hi
    have hle : (e i : ℤ) ≤ q := by
      by_contra hn
      exact hi (hneg _ (by omega))
    exact Set.mem_iUnion.mpr ⟨⟨e i, by omega⟩, rfl⟩
  have hwrite : Function.Bijective write := (hread.of_comp_iff' write).1 (by
    change Function.Bijective (read.comp write)
    rw [hmatrix]
    exact allIntoC.bijective.comp (directSum_toProduct_bijective G hfinite))
  let pull : Cohomology P H q →+ Cohomology E H q := precompose f
  have hformula : pull.comp write = b.toAddMonoidHom := by
    apply DirectSum.addHom_ext
    intro i a
    change f ≫ write (DirectSum.of G i a) = b (DirectSum.of G i a)
    have hbi : b (DirectSum.of G i a) = gen i ≫ place i a := hb i a
    rw [write_of, hbi, ← Category.assoc, hgen i]
  have hpull : Function.Bijective pull := (Function.Bijective.of_comp_iff pull hwrite).1 (by
    change Function.Bijective (pull.comp write)
    rw [hformula]
    exact b.bijective)
  exact ⟨AddEquiv.ofBijective pull hpull, fun _ => rfl⟩

end JointGeometry.WedgeMap
