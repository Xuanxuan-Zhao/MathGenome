import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DeRhamCoverExactSequence
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DeRhamComplex
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.DeRham.MayerVietoris
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products

/-! The open-cover short exact sequence and its pullback squares. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section

namespace Geo06.DeRhamCoverExactSequence

open CategoryTheory CategoryTheory.Limits
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
  SmoothManifolds.DeRhamData SmoothManifolds.MayerVietorisData
open Specs.Geo06.DeRhamComplex (CanonicalCalculus OpenSubset)
open Specs.Geo06.DeRhamCoverExactSequence

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

universe u

abbrev integerComplex : integerComplexType.{u} := @integerComplexValue
abbrev integerMap : integerMapType.{u} := @integerMapValue
abbrev restriction : restrictionType.{u} := @restrictionValue
abbrev difference : differenceType.{u} := @differenceValue

theorem global_complex : global_complexType.{u} := by
  intro n a M _ S C B K
  rfl

theorem cover_exists : cover_existsType.{u} := by
  intro n a M _ S C B K O
  obtain ⟨DU⟩ := OpenForms.openCalculus_exists K.val O.U
  obtain ⟨DV⟩ := OpenForms.openCalculus_exists K.val O.V
  obtain ⟨DW⟩ := OpenForms.openCalculus_exists K.val (O.U ⊓ O.V)
  exact OpenForms.coverComplex_exists K.val O DU DV DW

theorem degreewise_exact : degreewise_exactType.{u} := by
  intro n a M _ S C B K O D i
  cases i with
  | ofNat k =>
    refine ⟨D.sequence.injective k, D.sequence.surjective k, ?_⟩
    intro x
    change (D.onU.complex.prod D.onV.complex).Obj k at x
    change D.sequence.q.map k x = 0 ↔ ∃! y, D.sequence.r.map k y = x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (D.sequence.exact k x).mp hx
      exact ⟨y, hy, fun z hz => D.sequence.injective k (hz.trans hy.symm)⟩
    · rintro ⟨y, hy, _⟩
      exact (D.sequence.exact k x).mpr ⟨y, hy⟩
  | negSucc j =>
    let Z := ULift.{u} (Fin 0) → ℝ
    have : Subsingleton Z := inferInstanceAs (Subsingleton (ULift.{u} (Fin 0) → ℝ))
    let z : Z → Z := fun _ => (0 : ULift.{u} (Fin 0) → ℝ)
    change Function.Injective z ∧ Function.Surjective z ∧
      ∀ x : Z, z x = z x ↔ ∃! y : Z, z y = x
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨z x, Subsingleton.elim _ _⟩, ?_⟩
    intro x
    exact ⟨fun _ => ⟨z x, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩,
      fun _ => Subsingleton.elim _ _⟩

theorem pullback_exists : pullback_existsType.{u} := by
  intro n m a b M N _ _ S T C A B E K J O Q D G f hf hU hV
  exact ⟨OpenForms.coverPullback D G f hf _ (SmoothManifolds.differential_spec S T f hf) hU hV⟩

private theorem integerMap_square {A B C D : Cochain.{u}}
    (r : ChainMap A B) (s : ChainMap C D) (f : ChainMap A C) (g : ChainMap B D)
    (h : ∀ k v, g.map k (r.map k v) = s.map k (f.map k v)) :
    integerMapValue r ≫ integerMapValue g = integerMapValue f ≫ integerMapValue s := by
  apply HomologicalComplex.hom_ext
  intro i
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  cases i with
  | ofNat k =>
    apply ModuleCat.hom_ext
    exact LinearMap.ext (h k)
  | negSucc j =>
    change (0 : integerTerms A (.negSucc j) ⟶ integerTerms B (.negSucc j)) ≫ _ =
      (0 : integerTerms A (.negSucc j) ⟶ integerTerms C (.negSucc j)) ≫ _
    rfl

theorem pullback_natural : pullback_naturalType.{u} := by
  intro n m a b M N _ _ S T C A B E K J O Q D G f hf hU hV P
  exact ⟨integerMap_square _ _ _ _ P.morphism.comm_r,
    integerMap_square _ _ _ _ P.morphism.comm_q⟩

section OpenComparison

open SmoothManifolds.CovectorData SmoothManifolds.FormPullbackData
  SmoothManifolds.ExteriorDerivativeResults SmoothManifolds.FrameData
open Set Filter
open scoped Topology

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
  {U : TopologicalSpace.Opens M} (R : OpenSubset S U U.isOpen)
  {A : CotangentBundle R.manifold} {E : ∀ k, FormBundle A k}

private theorem restrictedAtlas_subset :
    openSubsetAtlas S.smoothStructure.val U U.isOpen ⊆ R.manifold.smoothStructure.val := by
  rw [R.induced]
  exact SmoothManifolds.subset_maximalExtension (SmoothManifolds.openSubsetAtlas_isContDiffAtlas
    (⊤ : ℕ∞) _ S.smoothStructure.property.1 U U.isOpen)

private abbrev inclusionDifferential (p : U) :
    TangentSpace R.manifold p →ₗ[ℝ] TangentSpace S p.val :=
  SmoothManifolds.differential R.manifold S Subtype.val R.smooth_inclusion p

private theorem inclusionDifferential_coordinates (c : ModelChart n a M)
    (hc : c ∈ S.smoothStructure.val) (hne : Nonempty U) (p : U) (hp : p.val ∈ c.source)
    (hcU : c.subtypeRestr (s := U) hne ∈ R.manifold.smoothStructure.val)
    (hpU : p ∈ (c.subtypeRestr (s := U) hne).source) (v : TangentSpace R.manifold p)
    (C : CotangentBundle S) (A : CotangentBundle R.manifold) :
    C.tangent.fiberCoordinates.equiv c hc p.val hp (inclusionDifferential R p v) =
      A.tangent.fiberCoordinates.equiv (c.subtypeRestr (s := U) hne) hcU p hpU v := by
  let d := c.subtypeRestr (s := U) hne
  have h := Geo06.TangentDifferential.differential_jacobian R.manifold S Subtype.val
    R.smooth_inclusion p (inclusionDifferential R p)
    (SmoothManifolds.differential_spec R.manifold S Subtype.val R.smooth_inclusion p)
    d c hcU hc hpU hp
    (A.tangent.fiberCoordinates.equiv d hcU p hpU)
    (C.tangent.fiberCoordinates.equiv c hc p.val hp)
    (A.tangent.fiberCoordinates.isCoordinates d hcU p hpU)
    (C.tangent.fiberCoordinates.isCoordinates c hc p.val hp)
    univ id isOpen_univ (mem_univ _) contDiff_id.contDiffOn
    (Eventually.of_forall (fun _ => rfl)) v
  simpa only [fderiv_id, ContinuousLinearMap.id_apply] using h

private theorem inclusionDifferential_bijective
    (C : CotangentBundle S) (A : CotangentBundle R.manifold) (p : U) :
    Function.Bijective (inclusionDifferential R p) := by
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p.val
  let d := c.subtypeRestr (s := U) ⟨p⟩
  have hd : d ∈ R.manifold.smoothStructure.val :=
    restrictedAtlas_subset R ⟨⟨p⟩, c, hc, rfl⟩
  have hpd : p ∈ d.source := by simpa [d] using hp
  let P := A.tangent.fiberCoordinates.equiv d hd p hpd
  let Q := C.tangent.fiberCoordinates.equiv c hc p.val hp
  have he : inclusionDifferential R p = (P.trans Q.symm).toLinearMap := by
    apply LinearMap.ext
    intro v
    apply Q.injective
    simpa only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using
      inclusionDifferential_coordinates R c hc ⟨p⟩ p hp hd hpd v C A
  rw [he]
  exact (P.trans Q.symm).bijective

/-- Fiberwise identification by the differential of the open inclusion. -/
def openFieldEquiv (C : CotangentBundle S) (A : CotangentBundle R.manifold)
    (k : ℕ) : RestrictedField S U k ≃ₗ[ℝ] Field R.manifold k :=
  LinearEquiv.piCongrRight fun p =>
    SmoothManifolds.BundleOperations.exteriorEquiv k
      (LinearEquiv.ofBijective (inclusionDifferential R p)
        (inclusionDifferential_bijective R C A p)).dualMap

private theorem openFieldEquiv_apply (C : CotangentBundle S) (A : CotangentBundle R.manifold)
    (k : ℕ) (ω : RestrictedField S U k) (p : U) :
    openFieldEquiv R C A k ω p =
      fiberPullback (V := TangentSpace R.manifold p) (W := TangentSpace S p.val)
        k (inclusionDifferential R p) (ω p) := rfl

private theorem zeroExtend_at_open (k : ℕ) (ω : RestrictedField S U k) (p : U) :
    zeroExtend ω p.val = ω p := by
  unfold zeroExtend
  split_ifs with h
  · rfl
  · exact (h p.property).elim

private theorem openFieldEquiv_germ (C : CotangentBundle S) (A : CotangentBundle R.manifold)
    (k : ℕ) (ω : RestrictedField S U k) (α : Field S k) (p : U)
    (hg : ∀ᶠ q in 𝓝 p.val, α q = zeroExtend ω q) :
    ∀ᶠ q in 𝓝 p, openFieldEquiv R C A k ω q =
      pullbackField R.manifold S Subtype.val (inclusionDifferential R) α q := by
  have hev := continuous_subtype_val.continuousAt.eventually hg
  filter_upwards [hev] with q hq
  rw [openFieldEquiv_apply]
  change _ = fiberPullback (V := TangentSpace R.manifold q) (W := TangentSpace S q.val)
    k (inclusionDifferential R q) (α q.val)
  rw [hq, zeroExtend_at_open k ω q]

private theorem openFieldEquiv_smooth (k : ℕ) (ω : RestrictedField S U k)
    (hω : IsRestrictedForm (B k) U ω) :
    IsForm (E k) (openFieldEquiv R C A k ω) := by
  let := (cotangentSpace A).topology
  let := (E k).space.topology
  intro p
  obtain ⟨α, hα, hg⟩ := OpenForms.exists_global_germ (B k) U ω hω p
  have hpull := SmoothManifolds.FormPullbackResults.pullback_smooth R.manifold S A C
    Subtype.val R.smooth_inclusion (inclusionDifferential R)
    (SmoothManifolds.differential_spec R.manifold S Subtype.val R.smooth_inclusion)
    k (E k) (B k) α hα
  apply SmoothManifolds.manifoldContDiffAt_congr (hpull p)
  exact (openFieldEquiv_germ R C A k ω α p hg).mono fun q hq =>
    congrArg (fun v => (⟨q, v⟩ : Bundle.TotalSpace (Euclidean (n.choose k))
      (fun z => Fiber (TangentSpace R.manifold z) k))) hq.symm

/-- In corresponding charts the only change of form coordinates is the
constant change between the two exterior bundle model identifications. -/
private theorem openFieldEquiv_coordinates (k : ℕ)
    (ω : RestrictedField S U k) (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val)
    (hne : Nonempty U) (p : U) (hp : p.val ∈ c.source)
    (hcU : c.subtypeRestr (s := U) hne ∈ R.manifold.smoothStructure.val)
    (hpU : p ∈ (c.subtypeRestr (s := U) hne).source) :
    letI := (cotangentSpace C).topology
    letI := (cotangentSpace A).topology
    letI := (B k).space.topology
    letI := (E k).space.topology
    (((E k).space.bundle.trivialization ⟨c.subtypeRestr (s := U) hne, hcU⟩)
      ⟨p, openFieldEquiv R C A k ω p⟩).2 =
      (E k).modelEquiv ((B k).modelEquiv.symm
        (((B k).space.bundle.trivialization ⟨c, hc⟩) ⟨p.val, ω p⟩).2) := by
  let := (cotangentSpace C).topology
  let := (cotangentSpace A).topology
  let := (B k).space.topology
  let := (E k).space.topology
  let d := c.subtypeRestr (s := U) hne
  let F := C.tangent.fiberCoordinates.equiv c hc p.val hp
  let G := A.tangent.fiberCoordinates.equiv d hcU p hpU
  have hvec (j : Fin n) :
      inclusionDifferential R p (coordinateVector A.tangent.fiberCoordinates d hcU p hpU j) =
        coordinateVector C.tangent.fiberCoordinates c hc p.val hp j := by
    apply F.injective
    rw [inclusionDifferential_coordinates R c hc hne p hp hcU hpU _ C A]
    change G (G.symm (Pi.single j 1)) = F (F.symm (Pi.single j 1))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  let cC := (cotangentSpace C).bundle.fiberCoordinates ⟨c, hc⟩ p.val
    (by rw [SmoothManifolds.Covectors.cotangent_baseSet]; exact hp)
  let cA := (cotangentSpace A).bundle.fiberCoordinates ⟨d, hcU⟩ p
    (by rw [SmoothManifolds.Covectors.cotangent_baseSet]; exact hpU)
  have hdual : cA.toLinearMap.comp (inclusionDifferential R p).dualMap = cC.toLinearMap := by
    ext lam j
    change cA (lam.comp (inclusionDifferential R p)) j = cC lam j
    unfold cA cC
    simp only [SmoothManifolds.BundleData.SmoothVectorBundle.fiberCoordinates_apply]
    rw [SmoothManifolds.Covectors.cotangent_coordinates A d hcU p hpU,
      SmoothManifolds.Covectors.cotangent_coordinates C c hc p.val hp]
    exact congrArg lam (hvec j)
  rw [SmoothManifolds.FormPullbackResults.form_coordinates A k (E k) d hcU p hpU,
    SmoothManifolds.FormPullbackResults.form_coordinates C k (B k) c hc p.val hp,
    LinearEquiv.symm_apply_apply, openFieldEquiv_apply]
  change (E k).modelEquiv (exteriorPower.map k cA.toLinearMap
    (exteriorPower.map k (inclusionDifferential R p).dualMap (ω p))) =
    (E k).modelEquiv (exteriorPower.map k cC.toLinearMap (ω p))
  rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, hdual]

private theorem openFieldEquiv_smooth_reflect (k : ℕ) (ω : RestrictedField S U k)
    (hω : IsForm (E k) (openFieldEquiv R C A k ω)) :
    IsRestrictedForm (B k) U ω := by
  let := (cotangentSpace C).topology
  let := (cotangentSpace A).topology
  let := (B k).space.topology
  let := (E k).space.topology
  intro p
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p.val
  let d := c.subtypeRestr (s := U) ⟨p⟩
  have hd : d ∈ R.manifold.smoothStructure.val :=
    restrictedAtlas_subset R ⟨⟨p⟩, c, hc, rfl⟩
  have hpd : p ∈ d.source := by simpa [d] using hp
  let β := openFieldEquiv R C A k ω
  let sectionR (q : U) : Bundle.TotalSpace (Euclidean (n.choose k))
      (fun z => Fiber (TangentSpace R.manifold z) k) := ⟨q, β q⟩
  let coordsR (q : U) := (((E k).space.bundle.trivialization ⟨d, hd⟩) (sectionR q)).2
  have hsR : VectorSmoothAt R.manifold.smoothStructure.val coordsR p :=
    (SmoothManifolds.Frames.trivializationCoordinates_smoothAt (E k).space.bundle ⟨d, hd⟩
      (sectionR p) (by rw [(E k).baseSet, SmoothManifolds.Covectors.cotangent_baseSet]; exact hpd)).comp
      (g := sectionR) (E k).space.bundle.totalManifold.smoothStructure.property.1.1 (hω p)
  have hsU : VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U U.isOpen) coordsR p :=
    ⟨hsR.1, fun e he => hsR.2 e (restrictedAtlas_subset R he)⟩
  let L : Euclidean (n.choose k) →L[ℝ] Euclidean (n.choose k) :=
    ((B k).modelEquiv.toLinearMap.comp (E k).modelEquiv.symm.toLinearMap).toContinuousLinearMap
  apply SmoothManifolds.Frames.smoothAt_of_sectionCoordinates (B k).space.bundle U U.isOpen
    ⟨c, hc⟩ ω p (by rw [(B k).baseSet, SmoothManifolds.Covectors.cotangent_baseSet]; exact hp)
  apply (hsU.postcomp L.contDiff).congr
  have hn : ∀ᶠ q : U in 𝓝 p, q.val ∈ c.source :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp)
  filter_upwards [hn] with q hq
  have hqd : q ∈ d.source := by simpa [d] using hq
  have he := openFieldEquiv_coordinates (B := B) (E := E) R k ω c hc ⟨p⟩ q hq hd hqd
  change (B k).modelEquiv ((E k).modelEquiv.symm (coordsR q)) =
    (((B k).space.bundle.trivialization ⟨c, hc⟩) ⟨q.val, ω q⟩).2
  change coordsR q = _ at he
  rw [he, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

private def intrinsicOpenMap (J : Calculus A E) (D : OpenCalculus C B U) (k : ℕ) :
    D.complex.Obj k →ₗ[ℝ] J.forms k :=
  (((openFieldEquiv R C A k).toLinearMap).comp (D.field k)).codRestrict (J.forms k)
    (fun w => (J.mem_forms k _).mpr (openFieldEquiv_smooth R k (D.field k w)
      (OpenForms.field_smooth D k w)))

private theorem intrinsicOpenMap_bijective (J : Calculus A E) (D : OpenCalculus C B U) (k : ℕ) :
    Function.Bijective (intrinsicOpenMap R J D k) := by
  constructor
  · intro ω η h
    exact D.injective k ((openFieldEquiv R C A k).injective (congrArg Subtype.val h))
  · intro α
    let e := openFieldEquiv R C A k
    let ω := e.symm α.val
    have hω : IsRestrictedForm (B k) U ω := by
      apply openFieldEquiv_smooth_reflect (E := E) R k ω
      change IsForm (E k) (e (e.symm α.val))
      rw [LinearEquiv.apply_symm_apply]
      exact (J.mem_forms k _).mp α.property
    obtain ⟨η, hη⟩ := (D.range_smooth k ω).mp hω
    refine ⟨η, Subtype.ext ?_⟩
    change e (D.field k η) = α.val
    rw [hη]
    exact e.apply_symm_apply α.val

set_option maxHeartbeats 2000000 in
private theorem intrinsicOpenMap_comm (K : Calculus C B) (J : Calculus A E)
    (D : OpenCalculus C B U) (k : ℕ) (w : D.complex.Obj k) :
    J.d k (intrinsicOpenMap R J D k w) =
      intrinsicOpenMap R J D (k+1) (D.complex.d k w) := by
  apply Subtype.ext
  funext p
  let ω := D.field k w
  let η := D.field (k+1) (D.complex.d k w)
  obtain ⟨α, hα, hg⟩ := OpenForms.exists_global_germ (B k) U ω (OpenForms.field_smooth D k w) p
  let β := pullbackField R.manifold S Subtype.val (inclusionDifferential R) α
  have hL := SmoothManifolds.differential_spec R.manifold S Subtype.val R.smooth_inclusion
  have hβ : IsForm (E k) β :=
    SmoothManifolds.FormPullbackResults.pullback_smooth R.manifold S A C
      Subtype.val R.smooth_inclusion (inclusionDifferential R) hL k (E k) (B k) α hα
  change J.D k (openFieldEquiv R C A k ω) p = openFieldEquiv R C A (k+1) η p
  rw [axioms_locality A E J.D J.axioms k _ _ (openFieldEquiv_smooth R k ω
    (OpenForms.field_smooth D k w)) hβ p (openFieldEquiv_germ R C A k ω α p hg)]
  have hnat := smooth_naturality R.manifold S A C E B J.D K.D J.axioms K.axioms
    Subtype.val R.smooth_inclusion (inclusionDifferential R) hL k α hα
  rw [← congrFun hnat p, openFieldEquiv_apply]
  change fiberPullback (V := TangentSpace R.manifold p) (W := TangentSpace S p.val)
    (k+1) (inclusionDifferential R p) (K.D k α p.val) = _
  rw [OpenForms.restricted_derivative_eq_global K U ω η (D.coordinates k w) α hα p hg]

theorem open_comparison : open_comparisonType.{u} := by
  intro n a M _ S C B K U R A E J D
  refine ⟨⟨intrinsicOpenMap R J.val D, intrinsicOpenMap_comm R K.val J.val D⟩,
    intrinsicOpenMap_bijective R J.val D, ?_⟩
  intro k ω
  funext p
  change openFieldEquiv R C A k (D.field k ω) p = _
  rw [openFieldEquiv_apply]
  change _ = fiberPullback (V := TangentSpace R.manifold p) (W := TangentSpace S p.val)
    k (inclusionDifferential R p) (zeroExtend (D.field k ω) p.val)
  rw [zeroExtend_at_open k (D.field k ω) p]

end OpenComparison

section OpenMap

open SmoothManifolds.FormPullbackData
open Set

variable {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold m b N}
  {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens N}
  (R : OpenSubset S U U.isOpen) (P : OpenSubset T V V.isOpen)
  (f : M → N) (hf : IsSmoothMap S T f) (h : Set.MapsTo f U V)

include hf in
/-- The map between the induced open submanifolds is smooth. -/
theorem open_subset_map_smooth :
    IsSmoothMap R.manifold P.manifold (fun p : U => (⟨f p.val, h p.property⟩ : V)) := by
  let g : U → V := fun p => ⟨f p.val, h p.property⟩
  intro p
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p.val
  obtain ⟨d, hd, hfp⟩ := T.smoothStructure.property.1.1 (f p.val)
  let cU := c.subtypeRestr (s := U) ⟨p⟩
  let dV := d.subtypeRestr (s := V) ⟨g p⟩
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
    R.manifold.smoothStructure.property.1 P.manifold.smoothStructure.property.1 g p).mpr
  refine ⟨?_, cU, restrictedAtlas_subset R ⟨⟨p⟩, c, hc, rfl⟩,
    dV, restrictedAtlas_subset P ⟨⟨g p⟩, d, hd, rfl⟩, ?_, ?_, ?_⟩
  · exact (hf p.val).1.restrict h
  · simpa [cU] using hp
  · simpa [dV, g] using hfp
  · exact SmoothManifolds.LocalCoordinateExtension.precomp ((hf p.val).2 c hc d hd hp hfp)
      continuousAt_subtype_val rfl

/-- The canonical identification of the two form spaces carries the
ambient-fiber pullback to ordinary pullback between the open submanifolds. -/
theorem open_subset_pullback_comparison
    (C : CotangentBundle S) (A : CotangentBundle R.manifold)
    (C' : CotangentBundle T) (A' : CotangentBundle P.manifold)
    (k : ℕ) (ω : RestrictedField T V k) :
    openFieldEquiv R C A k
      (OpenForms.restrictedPullField f (SmoothManifolds.differential S T f hf) U V h k ω) =
    Specs.Geo06.FormPullback.smoothPullbackValue R.manifold P.manifold
      (fun p : U => (⟨f p.val, h p.property⟩ : V)) (open_subset_map_smooth R P f hf h)
      (openFieldEquiv P C' A' k ω) := by
  let g : U → V := fun p => ⟨f p.val, h p.property⟩
  let hg := open_subset_map_smooth R P f hf h
  have hcomp : IsSmoothMap R.manifold T (f ∘ Subtype.val) :=
    SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
      S.smoothStructure.property.1.1 _ _ R.smooth_inclusion hf
  let H := SmoothManifolds.differential R.manifold T (f ∘ Subtype.val) hcomp
  have hH := SmoothManifolds.differential_spec R.manifold T (f ∘ Subtype.val) hcomp
  have h₁ := SmoothManifolds.FormPullbackResults.pullback_comp R.manifold S T Subtype.val f
    R.smooth_inclusion hf (inclusionDifferential R) (SmoothManifolds.differential S T f hf) H
    (SmoothManifolds.differential_spec R.manifold S Subtype.val R.smooth_inclusion)
    (SmoothManifolds.differential_spec S T f hf) hH k (zeroExtend ω)
  have h₂ := SmoothManifolds.FormPullbackResults.pullback_comp R.manifold P.manifold T g Subtype.val
    hg P.smooth_inclusion (SmoothManifolds.differential R.manifold P.manifold g hg)
    (inclusionDifferential P) H
    (SmoothManifolds.differential_spec R.manifold P.manifold g hg)
    (SmoothManifolds.differential_spec P.manifold T Subtype.val P.smooth_inclusion)
    hH k (zeroExtend ω)
  funext p
  have hp := congrFun (h₁.symm.trans h₂) p
  rw [openFieldEquiv_apply]
  change fiberPullback (V := TangentSpace R.manifold p) (W := TangentSpace S p.val)
    k (inclusionDifferential R p) (fiberPullback (V := TangentSpace S p.val)
      (W := TangentSpace T (f p.val)) k (SmoothManifolds.differential S T f hf p.val) (ω (g p))) =
    fiberPullback (V := TangentSpace R.manifold p) (W := TangentSpace P.manifold (g p))
      k (SmoothManifolds.differential R.manifold P.manifold g hg p)
      (openFieldEquiv P C' A' k ω (g p))
  rw [openFieldEquiv_apply]
  change fiberPullback (V := TangentSpace R.manifold p) (W := TangentSpace S p.val)
    k (inclusionDifferential R p) (fiberPullback (V := TangentSpace S p.val)
      (W := TangentSpace T (f p.val)) k (SmoothManifolds.differential S T f hf p.val)
      (zeroExtend ω (g p).val)) = _ at hp
  simpa only [pullbackField, zeroExtend_at_open k ω (g p)] using hp

end OpenMap

end Geo06.DeRhamCoverExactSequence
