import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableWedges
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExcision
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableExact_ConeMapping
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory Set Topology
open scoped unitInterval Topology
open P202Specs.Topology (UnitCube CubeBoundary)
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open JointGeometry.StableExcision.Specs JointGeometry.StableModels.Specs
open JointGeometry.StableExact.Specs

universe u

namespace JointGeometry.StableExact

open private SpectrumFamily SpectrumFamily.mk SpectrumFamily.level SpectrumFamily.pointed
  SpectrumFamily.commute HasCubeLifts AdmitsSpectrumLifts cwAdmitsSpectrumLifts
  mappingComparison_of_lifts cubeAppend_boundary cubeBoundary_closed
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

private def prismEquiv (k : ℕ) : (UnitCube k × I) ≃ₜ UnitCube (k + 1) :=
  (Homeomorph.prodCongr (Homeomorph.refl _) ((Homeomorph.piUnique (fun _ : Fin 1 => I)).symm)).trans
    (Fin.appendHomeomorph k 1)

private theorem prismEquiv_boundary (k : ℕ) (q : UnitCube k × I) :
    prismEquiv k q ∈ CubeBoundary (k + 1) ↔ q.1 ∈ CubeBoundary k ∨ q.2 = 0 ∨ q.2 = 1 := by
  rw [prismEquiv, Homeomorph.trans_apply, cubeAppend_boundary]
  constructor
  · rintro (h | ⟨i, hi⟩)
    · exact Or.inl h
    · exact Or.inr hi
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨0, h⟩

private def prismBase {k : ℕ} (q : UnitCube (k + 1)) : UnitCube k :=
  ((prismEquiv k).symm q).1

private def prismTime {k : ℕ} (q : UnitCube (k + 1)) : I :=
  ((prismEquiv k).symm q).2

@[simp] private theorem prismBase_apply {k : ℕ} (q : UnitCube k) (t : I) :
    prismBase (prismEquiv k (q, t)) = q :=
  congrArg Prod.fst ((prismEquiv k).symm_apply_apply (q, t))

@[simp] private theorem prismTime_apply {k : ℕ} (q : UnitCube k) (t : I) :
    prismTime (prismEquiv k (q, t)) = t :=
  congrArg Prod.snd ((prismEquiv k).symm_apply_apply (q, t))

private theorem prismBoundary {k : ℕ} (r : CubeBoundary (k + 1)) :
    prismBase r.val ∈ CubeBoundary k ∨ prismTime r.val = 0 ∨ prismTime r.val = 1 :=
  (prismEquiv_boundary k ((prismEquiv k).symm r.val)).1
    (((prismEquiv k).apply_symm_apply r.val).symm ▸ r.property)

/-- Extend compatible prescriptions on both ends and the parameter boundary to
the full boundary of the enlarged parameter cube. -/
private theorem prismCap {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
    {k : ℕ} (a₀ a₁ : C(X × UnitCube k, Z)) (c : C(X × (CubeBoundary k × I), Z))
    (h₀ : ∀ x (q : CubeBoundary k), c (x, q, 0) = a₀ (x, q.val))
    (h₁ : ∀ x (q : CubeBoundary k), c (x, q, 1) = a₁ (x, q.val)) :
    ∃ a : C(X × CubeBoundary (k + 1), Z),
      (∀ x r, prismTime r.val = 0 → a (x, r) = a₀ (x, prismBase r.val)) ∧
      (∀ x r, prismTime r.val = 1 → a (x, r) = a₁ (x, prismBase r.val)) ∧
      ∀ x r (hr : prismBase r.val ∈ CubeBoundary k),
        a (x, r) = c (x, ⟨prismBase r.val, hr⟩, prismTime r.val) := by
  classical
  let P := X × CubeBoundary (k + 1)
  let q : P → UnitCube k := fun z => prismBase z.2.val
  let t : P → I := fun z => prismTime z.2.val
  have cq : Continuous q :=
    continuous_fst.comp ((prismEquiv k).symm.continuous.comp (continuous_subtype_val.comp continuous_snd))
  have ct : Continuous t :=
    continuous_snd.comp ((prismEquiv k).symm.continuous.comp (continuous_subtype_val.comp continuous_snd))
  let a : P → Z := fun z =>
    if hz : q z ∈ CubeBoundary k then c (z.1, ⟨q z, hz⟩, t z)
    else if t z = 0 then a₀ (z.1, q z) else a₁ (z.1, q z)
  have ha₀ (z : P) (hz : t z = 0) : a z = a₀ (z.1, q z) := by
    by_cases hq : q z ∈ CubeBoundary k
    · simp only [a, dite_eq_left hq, hz, h₀]
    · simp only [a, dite_eq_right hq, hz, ite_true]
  have ha₁ (z : P) (hz : t z = 1) : a z = a₁ (z.1, q z) := by
    by_cases hq : q z ∈ CubeBoundary k
    · simp only [a, dite_eq_left hq, hz, h₁]
    · simp only [a, dite_eq_right hq, hz, one_ne_zero, ite_false]
  have hac (z : P) (hz : q z ∈ CubeBoundary k) :
      a z = c (z.1, ⟨q z, hz⟩, t z) := dite_eq_left hz
  have hcover : {z | t z = 0} ∪ {z | t z = 1} ∪ {z | q z ∈ CubeBoundary k} = (univ : Set P) := by
    ext z
    rcases prismBoundary z.2 with h | h | h
    · exact iff_true_intro (Or.inr h)
    · exact iff_true_intro (Or.inl (Or.inl h))
    · exact iff_true_intro (Or.inl (Or.inr h))
  have hs₀ : IsClosed {z | t z = 0} := isClosed_eq ct continuous_const
  have hs₁ : IsClosed {z | t z = 1} := isClosed_eq ct continuous_const
  have hsc : IsClosed {z | q z ∈ CubeBoundary k} := (cubeBoundary_closed k).preimage cq
  refine ⟨⟨a, ?_⟩, fun x r => ha₀ (x,r), fun x r => ha₁ (x,r), fun x r => hac (x,r)⟩
  apply continuousOn_univ.mp
  rw [← hcover, continuousOn_union_iff_of_isClosed (hs₀.union hs₁) hsc,
    continuousOn_union_iff_of_isClosed hs₀ hs₁]
  refine ⟨⟨(a₀.continuous.comp (continuous_fst.prodMk cq)).continuousOn.congr ha₀,
    (a₁.continuous.comp (continuous_fst.prodMk cq)).continuousOn.congr ha₁⟩, ?_⟩
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (c.continuous.comp
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (((cq.comp continuous_subtype_val).subtype_mk _).prodMk (ct.comp continuous_subtype_val)))).congr
    (fun z => (hac z.val z.property).symm)


private def pullFamily {A B T : Spectrum.{u}} {K : Type} [TopologicalSpace K]
    (g : A ⟶ B) (b : SpectrumFamily B T K) : SpectrumFamily A T K :=
  SpectrumFamily.mk (fun n => (SpectrumFamily.level b n).comp ((g.level n).hom.prodMap (ContinuousMap.id K))) (fun n q => by
    change SpectrumFamily.level b n (g.level n (A.stage n).point, q) = _
    rw [BasedMap.point_eq, SpectrumFamily.pointed b]) (fun n t x q => by
    change SpectrumFamily.level b (n + 1) (g.level (n + 1) (A.structureMap n (suspMk _ t x)), q) =
      T.structureMap n (suspMk _ t (SpectrumFamily.level b n (g.level n x, q)))
    rw [g.commute, SpectrumFamily.commute b])

private theorem lifts_of_retract {A B : Spectrum.{u}} (i : A ⟶ B) (r : B ⟶ A)
    (hr : i ≫ r = 𝟙 A) (hB : AdmitsSpectrumLifts B) : AdmitsSpectrumLifts A := by
  intro M Y w k hw b cap hc
  obtain ⟨l, hl, hlc⟩ := hB w k hw (pullFamily r b) (pullFamily r cap)
    (fun n x q => hc n (r.level n x) q)
  have he (n : ℕ) (x : A.stage n) : r.level n (i.level n x) = x :=
    congrArg (fun f : A ⟶ A => f.level n x) hr
  refine ⟨pullFamily i l, ?_, ?_⟩
  · intro n x q
    exact (hl n (i.level n x) q).trans (congrArg (fun y => SpectrumFamily.level b n (y, q)) (he n x))
  · intro n x q
    exact (hlc n (i.level n x) q).trans (congrArg (fun y => SpectrumFamily.level cap n (y, q)) (he n x))

private def coneFamily {A B T : Spectrum.{u}} (f : A ⟶ B)
    {K : Type} [TopologicalSpace K] (b : SpectrumFamily (mappingCofiber f) T K) :
    SpectrumFamily A T (K × I) :=
  SpectrumFamily.mk (fun n => (SpectrumFamily.level b n).comp ⟨fun z => (coneCylinder (f.level n) (z.2.2, z.1), z.2.1),
    ((coneCylinder (f.level n)).continuous.comp
      (continuous_snd.snd.prodMk continuous_fst)).prodMk continuous_snd.fst⟩) (fun n q => by
    change SpectrumFamily.level b n (coneCylinder (f.level n) (q.2, (A.stage n).point), q.1) = _
    rw [coneCylinder_point]
    exact SpectrumFamily.pointed b n q.1)
    (fun n t x q => SpectrumFamily.commute b n t (coneCylinder (f.level n) (q.2, x)) q.1)

private def prismFamily {A T : Spectrum.{u}} {k : ℕ} (b : SpectrumFamily A T (UnitCube k × I)) :
    SpectrumFamily A T (UnitCube (k + 1)) :=
  SpectrumFamily.mk (fun n => (SpectrumFamily.level b n).comp
    ((ContinuousMap.id _).prodMap ((prismEquiv k).symm : C(_, _))))
    (fun n q => SpectrumFamily.pointed b n ((prismEquiv k).symm q))
    (fun n t x q => SpectrumFamily.commute b n t x ((prismEquiv k).symm q))

private def coneFamilyDesc {A B T : Spectrum.{u}} (f : A ⟶ B)
    {k : ℕ} (b : SpectrumFamily B T (UnitCube k))
    (c : SpectrumFamily A T (UnitCube (k + 1)))
    (h₀ : ∀ n x q, SpectrumFamily.level c n (x, prismEquiv k (q, 0)) = SpectrumFamily.level b n (f.level n x, q))
    (h₁ : ∀ n x q, SpectrumFamily.level c n (x, prismEquiv k (q, 1)) = (T.stage n).point) :
    SpectrumFamily (mappingCofiber f) T (UnitCube k) := by
  let g (n : ℕ) : C((B.stage n ⊕ (I × A.stage n)) × UnitCube k, T.stage n) :=
    ⟨fun z => z.1.elim (fun y => SpectrumFamily.level b n (y, z.2))
      (fun p => SpectrumFamily.level c n (p.2, prismEquiv k (z.2, p.1))), by
      let h : C((B.stage n × UnitCube k) ⊕ ((I × A.stage n) × UnitCube k), T.stage n) :=
        ⟨Sum.elim (SpectrumFamily.level b n) (fun p => SpectrumFamily.level c n (p.1.2, prismEquiv k (p.2, p.1.1))),
          continuous_sumElim.2 ⟨(SpectrumFamily.level b n).continuous, (SpectrumFamily.level c n).continuous.comp
            (continuous_fst.snd.prodMk ((prismEquiv k).continuous.comp
              (continuous_snd.prodMk continuous_fst.fst)))⟩⟩
      exact (h.continuous.comp Homeomorph.sumProdDistrib.continuous).congr
        (by rintro ⟨y | p, q⟩ <;> rfl)⟩
  have hg (n) (q : UnitCube k) (x y) (h : coneRel (f.level n) x y) :
      g n (x, q) = g n (y, q) := by
    cases h with
    | bottom x => exact h₀ n x q
    | top x => exact (h₁ n x q).trans (SpectrumFamily.pointed b n q).symm
    | base t => exact (SpectrumFamily.pointed c n (prismEquiv k (q, t))).trans (SpectrumFamily.pointed b n q).symm
  let maps (n : ℕ) : C((mappingCofiber f).stage n × UnitCube k, T.stage n) := by
    change C(Quot (coneRel (f.level n)) × UnitCube k, T.stage n)
    exact ⟨fun z => Quot.lift (fun x => g n (x, z.2)) (hg n z.2) z.1,
      isQuotientMap_quot_mk.continuous_lift_prod_left (g n).continuous⟩
  refine SpectrumFamily.mk maps (SpectrumFamily.pointed b) ?_
  intro n t x q
  refine Quot.inductionOn x ?_
  rintro (y | ⟨s, y⟩)
  · exact SpectrumFamily.commute b n t y q
  · exact SpectrumFamily.commute c n t y (prismEquiv k (q, s))

private theorem rawConeAdmitsLifts {A B : Spectrum.{u}} (f : A ⟶ B)
    (hA : AdmitsSpectrumLifts A) (hB : AdmitsSpectrumLifts B) :
    AdmitsSpectrumLifts (mappingCofiber f) := by
  intro M Y w k hw b cap hc
  obtain ⟨l, hl, hlc⟩ := hB w k hw (pullFamily (cofiberInclusion f) b)
    (pullFamily (cofiberInclusion f) cap) (fun n x q => hc n (coneInclusion (f.level n) x) q)
  let c := coneFamily f cap
  let base := prismFamily (coneFamily f b)
  have caps (n : ℕ) := prismCap (SpectrumFamily.level (pullFamily f l) n)
    (ContinuousMap.const (A.stage n × UnitCube k) (M.stage n).point) (SpectrumFamily.level c n)
    (fun x q => by
      change SpectrumFamily.level cap n (coneCylinder (f.level n) (0, x), q) = SpectrumFamily.level l n (f.level n x, q.val)
      rw [coneCylinder_zero]
      exact (hlc n (f.level n x) q).symm)
    (fun x q => by
      change SpectrumFamily.level cap n (coneCylinder (f.level n) (1, x), q) = (M.stage n).point
      rw [coneCylinder_one]
      exact SpectrumFamily.pointed cap n q)
  let levels (n : ℕ) := (caps n).choose
  have e₀ n x r h : levels n (x, r) = SpectrumFamily.level l n (f.level n x, prismBase r.val) :=
    (caps n).choose_spec.1 x r h
  have e₁ n x r h : levels n (x, r) = (M.stage n).point :=
    (caps n).choose_spec.2.1 x r h
  have ec n x r h : levels n (x, r) =
      SpectrumFamily.level cap n (coneCylinder (f.level n) (prismTime r.val, x), ⟨prismBase r.val, h⟩) :=
    (caps n).choose_spec.2.2 x r h
  let pc : SpectrumFamily A M (CubeBoundary (k + 1)) :=
    SpectrumFamily.mk levels (fun n r => by
      rcases prismBoundary r with h | h | h
      · rw [ec n _ _ h, coneCylinder_point]
        exact SpectrumFamily.pointed cap n _
      · rw [e₀ n _ _ h, BasedMap.point_eq, SpectrumFamily.pointed l]
      · exact e₁ n _ _ h) (fun n t x r => by
      rcases prismBoundary r with h | h | h
      · rw [ec (n + 1) _ _ h, ec n _ _ h]
        exact (SpectrumFamily.commute c n t x (⟨prismBase r.val, h⟩, prismTime r.val))
      · rw [e₀ (n + 1) _ _ h, e₀ n _ _ h, f.commute, SpectrumFamily.commute l]
      · rw [e₁ (n + 1) _ _ h, e₁ n _ _ h, suspMk_eq_point (Or.inr (Or.inr rfl)),
          BasedMap.point_eq])
  obtain ⟨p, hp, hpc⟩ := hA w (k + 1) hw base pc (fun n x r => by
    change w.level n (levels n (x, r)) =
      SpectrumFamily.level b n (coneCylinder (f.level n) (prismTime r.val, x), prismBase r.val)
    rcases prismBoundary r with h | h | h
    · rw [ec n _ _ h]
      exact hc n _ _
    · rw [e₀ n _ _ h, h, coneCylinder_zero]
      exact hl n _ _
    · rw [e₁ n _ _ h, h, coneCylinder_one, BasedMap.point_eq]
      exact (SpectrumFamily.pointed b n _).symm)
  have p₀ n x q : SpectrumFamily.level p n (x, prismEquiv k (q, 0)) = SpectrumFamily.level l n (f.level n x, q) := by
    let r : CubeBoundary (k + 1) :=
      ⟨prismEquiv k (q, 0), (prismEquiv_boundary k _).2 (Or.inr (Or.inl rfl))⟩
    exact (hpc n x r).trans (by
      change levels n (x, r) = _
      rw [e₀ n _ _ (prismTime_apply q 0)]
      exact congrArg (fun z => SpectrumFamily.level l n (f.level n x, z)) (prismBase_apply q 0))
  have p₁ n x q : SpectrumFamily.level p n (x, prismEquiv k (q, 1)) = (M.stage n).point := by
    let r : CubeBoundary (k + 1) :=
      ⟨prismEquiv k (q, 1), (prismEquiv_boundary k _).2 (Or.inr (Or.inr rfl))⟩
    exact (hpc n x r).trans (e₁ n x r (prismTime_apply q 1))
  refine ⟨coneFamilyDesc f l p p₀ p₁, ?_, ?_⟩
  · intro n x q
    refine Quot.inductionOn x ?_
    rintro (y | ⟨s, y⟩)
    · exact hl n y q
    · have he := hp n y (prismEquiv k (q, s))
      change w.level n (SpectrumFamily.level p n (y, prismEquiv k (q, s))) =
        SpectrumFamily.level b n (coneCylinder (f.level n) (s, y), q)
      exact he.trans (congrArg (fun v : UnitCube k × I => SpectrumFamily.level b n (coneCylinder (f.level n) (v.2, y), v.1))
        ((prismEquiv k).symm_apply_apply (q, s)))
  · intro n x q
    refine Quot.inductionOn x ?_
    rintro (y | ⟨s, y⟩)
    · exact hlc n y q
    · let r : CubeBoundary (k + 1) :=
        ⟨prismEquiv k (q.val, s), (prismEquiv_boundary k _).2 (Or.inl q.property)⟩
      change SpectrumFamily.level p n (y, r.val) = SpectrumFamily.level cap n (coneCylinder (f.level n) (s, y), q)
      refine (hpc n y r).trans ((ec n y r ?_).trans ?_)
      · rw [show prismBase r.val = q.val from prismBase_apply q.val s]
        exact q.property
      · have hb : prismBase r.val = q.val := prismBase_apply q.val s
        have ht : prismTime r.val = s := prismTime_apply q.val s
        exact congrArg (SpectrumFamily.level cap n) (Prod.ext
          (congrArg (fun t => coneCylinder (f.level n) (t, y)) ht) (Subtype.ext hb))


open private mappingCone_isCG from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open private stageT2 from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExcision

private theorem reflectedConeAdmitsLifts {E F : ConvenientSpectrum.{u}} (f : E ⟶ F)
    (hE : HasCWStructure E.obj) (hF : HasCWStructure F.obj) :
    AdmitsSpectrumLifts (convenientMappingCofiber f).obj := by
  let C := mappingCofiber f.hom
  let hCG (n : ℕ) : UCompactlyGeneratedSpace.{u} (C.stage n) :=
    mappingCone_isCG (f.hom.level n) (E.property n).1 (F.property n).1
  let C' : ConvenientSpectrum.{u} := ⟨C, fun n => by
    let := stageT2 hE n
    let := stageT2 hF n
    exact ⟨hCG n, JointGeometry.StableExcision.mappingCone_weakHausdorff
      (f.hom.level n) (E.property n) (F.property n)⟩⟩
  let ρ := spectrumReflectionMap C hCG
  let r := spectrumReflectionDesc hCG (F := C') (𝟙 C)
  have hr : ρ ≫ r.hom = 𝟙 C := spectrumReflectionDesc_fac hCG (F := C') (𝟙 C)
  have hρ : r.hom ≫ ρ = 𝟙 (convenientMappingCofiber f).obj := by
    apply SpectrumMap.ext
    intro n x
    refine Quotient.inductionOn x ?_
    intro y
    exact congrArg (ρ.level n) (congrArg (fun g : C ⟶ C => g.level n y) hr)
  change AdmitsSpectrumLifts (reflectSpectrum C hCG).obj
  apply lifts_of_retract r.hom ρ hρ
  exact rawConeAdmitsLifts f.hom (cwAdmitsSpectrumLifts hE) (cwAdmitsSpectrumLifts hF)

theorem cofiberOmegaMaps : Specs.Expected.cofiberOmegaMaps.{u} := by
  intro E F f Q hE hF hQ
  exact mappingComparison_of_lifts (convenientMappingCofiber f) Q
    (reflectedConeAdmitsLifts f hE hF) hQ

open private zeroSpectrumMap from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableWedges

/-- The cone cylinder of a constant map has both ends at the cone basepoint,
so it gives a section of the cone boundary. -/
private def suspensionIntoCone (E : Spectrum.{u}) :
    suspendedSpectrum E ⟶ mappingCofiber (zeroSpectrumMap E E) where
  level n := suspDesc (coneCylinder ((zeroSpectrumMap E E).level n)) (by
    rintro ⟨t, x⟩ (ht | ht | hx)
    · change t = 0 at ht
      subst t
      exact coneCylinder_zero _ x
    · change t = 1 at ht
      subst t
      exact coneCylinder_one _ x
    · change x = (E.stage n).point at hx
      subst x
      exact coneCylinder_point _ t)
  commute n t x := Quot.inductionOn x (by rintro ⟨s, y⟩; rfl)

theorem suspensionOmegaMaps : Specs.Expected.suspensionOmegaMaps.{u} := by
  intro E Q hE hQ
  let z := zeroSpectrumMap E.obj E.obj
  have hr : suspensionIntoCone E.obj ≫ cofiberBoundary z = 𝟙 (suspendedSpectrum E.obj) := by
    apply SpectrumMap.ext
    intro n x
    exact Quot.inductionOn x (by rintro ⟨s, y⟩; rfl)
  exact mappingComparison_of_lifts (convenientSuspension E) Q
    (lifts_of_retract (suspensionIntoCone E.obj) (cofiberBoundary z) hr
      (rawConeAdmitsLifts z (cwAdmitsSpectrumLifts hE) (cwAdmitsSpectrumLifts hE))) hQ

end JointGeometry.StableExact
