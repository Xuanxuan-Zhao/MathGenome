import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DivCover
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.HilbCharts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MODA03

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeoVolumeTwo.Hilb
open GeoVolumeTwo.OrderedDivisors
universe u
noncomputable section
namespace GeoVolumeTwo.DivCover
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {X P H : SchemeOverRing k}

/-- Iterated fibre products with the identity over the ground field as the empty product. -/
lemma powers (X : SchemeOverRing k) [IsProper X.hom] [Smooth X.hom]
    [GeometricallyIntegral X.hom] (d : ℕ) :
    ∃ (P : SchemeOverRing k) (π : Fin d → (P ⟶ X)), Product π ∧
      IsProper P.hom ∧ GeometricallyIrreducible P.hom ∧ UniversallyOpen P.hom := by
  induction d with
  | zero =>
    refine ⟨Over.mk (𝟙 _), Fin.elim0, ?_, inferInstanceAs (IsProper (𝟙 _)), ?_,
      inferInstanceAs (UniversallyOpen (𝟙 _))⟩
    · intro S a
      refine ⟨Over.homMk S.hom (by simp), fun i => Fin.elim0 i, fun f _ => ?_⟩
      apply Over.OverMorphism.ext
      simpa using Over.w f
    · refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ b => ?_⟩
      exact (asIso (pullback.snd (𝟙 _) b)).hom.homeomorph.irreducibleSpace_iff.mpr inferInstance
  | succ d ih =>
    obtain ⟨T, τ, hτ, hp, hg, ho⟩ := ih
    let Q := Over.mk (proj X T ≫ T.hom)
    let l : Q ⟶ X := Over.homMk (pullback.fst _ _) pullback.condition
    let r : Q ⟶ T := Over.homMk (proj X T) rfl
    refine ⟨Q, Fin.cons l (fun i => r ≫ τ i), ?_,
      inferInstanceAs (IsProper (pullback.snd X.hom T.hom ≫ T.hom)),
      GeometricallyIrreducible.comp (pullback.snd X.hom T.hom) T.hom,
      inferInstanceAs (UniversallyOpen (pullback.snd X.hom T.hom ≫ T.hom))⟩
    intro S a
    obtain ⟨g,hg,ug⟩ := hτ S (fun i => a i.succ)
    let f : S ⟶ Q := Over.homMk (pullback.lift (a 0).left g.left
      ((Over.w _).trans (Over.w _).symm)) (by simp [Q, proj])
    have fl : f ≫ l = a 0 := Over.OverMorphism.ext (by simp [f,l])
    have fr : f ≫ r = g := Over.OverMorphism.ext (by simp [f,r,proj])
    refine ⟨f, ?_, fun b hb => ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using fl
      | succ i => simpa [← Category.assoc, fr] using hg i
    · have bl : b ≫ l = a 0 := by simpa using hb 0
      have br : b ≫ r = g := ug _ (fun i => by simpa using hb i.succ)
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · exact congrArg (fun c : S ⟶ X => c.left) (bl.trans fl.symm)
      · exact congrArg (fun c : S ⟶ T => c.left) (br.trans fr.symm)

lemma surj_of_points (q : P ⟶ H)
    (lift : ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ Spec (.of k))
        (z : Over.mk b ⟶ H), ∃ a : Over.mk b ⟶ P, a ≫ q = z) :
    Surjective q.left := by
  refine ⟨fun y => ?_⟩
  let K := AlgebraicClosure (H.left.residueField y)
  let j := Spec.map (CommRingCat.ofHom (algebraMap (H.left.residueField y) K))
  let g := j ≫ H.left.fromSpecResidueField y
  let z : Over.mk (g ≫ H.hom) ⟶ H := Over.homMk g rfl
  obtain ⟨a,ha⟩ := lift K _ z
  let t := IsLocalRing.closedPoint K
  refine ⟨a.left t, ?_⟩
  change (a ≫ q).left t = y
  rw [ha]
  exact H.left.fromSpecResidueField_apply y (j t)

lemma descend (q : P ⟶ H) [Surjective q.left] [IsProper P.hom]
    [GeometricallyIrreducible P.hom] :
    UniversallyClosed H.hom ∧ GeometricallyIrreducible H.hom := by
  have hc : UniversallyClosed (q.left ≫ H.hom) := by rw [Over.w]; infer_instance
  refine ⟨UniversallyClosed.of_comp_surjective q.left H.hom,
    ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ b => ?_⟩⟩
  have hi : GeometricallyIrreducible (q.left ≫ H.hom) := by rw [Over.w]; infer_instance
  have : IrreducibleSpace ↥(pullback q.left (pullback.fst H.hom b)) :=
    (pullbackRightPullbackFstIso H.hom b q.left).hom.homeomorph.irreducibleSpace_iff.mpr
      inferInstance
  let f := pullback.snd q.left (pullback.fst H.hom b)
  exact f.surjective.irreducibleSpace f.continuous

section
variable {B : Scheme.{u}} {C T U : Over B}

lemma graph_proj (a : T ⟶ C) : graph a ≫ proj C T = 𝟙 _ := pullback.lift_snd ..

instance graph_closed [IsSeparated C.hom] (a : T ⟶ C) : IsClosedImmersion (graph a) := by
  have : IsClosedImmersion (graph a ≫ proj C T) := by rw [graph_proj]; infer_instance
  exact IsClosedImmersion.of_comp _ (proj C T)

lemma graph_comap [IsSeparated C.hom] (a : T ⟶ C) (f : U ⟶ T) :
    (graph a).ker.comap (change C f) = (graph (f ≫ a)).ker := by
  have big : IsPullback f.left (graph (f ≫ a) ≫ proj C U) (graph a ≫ proj C T) f.left := by
    rw [graph_proj, graph_proj]
    exact .of_id_snd
  have sq : IsPullback f.left (graph (f ≫ a)) (graph a) (change C f) := by
    apply big.of_bot _ (HilbFunctor.changeSquare C f)
    apply pullback.hom_ext <;> simp [change, proj, graph]
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← sq.flip.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]

lemma graph_iso [IsSeparated C.hom] (a : T ⟶ C) :
    IsIso ((graph a).ker.subschemeι ≫ proj C T) := by
  let i := (graph a).toImage
  have he : i ≫ (graph a).ker.subschemeι ≫ proj C T = 𝟙 _ := by
    rw [← Category.assoc]
    exact (congrArg (· ≫ proj C T) (graph a).toImage_imageι).trans (graph_proj a)
  rw [show (graph a).ker.subschemeι ≫ proj C T = inv i by
    rw [← cancel_epi i, he, IsIso.hom_inv_id]]
  infer_instance

end

variable [IsProper X.hom]

lemma graphs_pull {T U : SchemeOverRing k} (f : U ⟶ T) (d : ℕ) (a : Fin d → (T ⟶ X)) :
    Divisor.inverse X f (graphs d a) = graphs d (fun i => f ≫ a i) := by
  induction d with
  | zero => simp [Divisor.inverse, graphs]
  | succ d ih =>
    rw [Divisor.inverse, graphs, DivFamilies.comap_mul, graph_comap, graphs]
    exact congrArg (_ * ·) (ih (fun i => a i.succ))

lemma graphs_relative (hs : SmoothOfRelativeDimension 1 X.hom)
    {T : SchemeOverRing k} (d : ℕ) (a : Fin d → (T ⟶ X)) :
    Divisor.Relative X (graphs d a) := by
  induction d with
  | zero =>
    apply (MODA03.finiteFreeIff X hs inferInstance T _).mpr
    rw [graphs]
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  | succ d ih =>
    have hg : Divisor.Relative X (graph (a 0)).ker := by
      have := graph_iso (a 0)
      apply (MODA03.finiteFreeIff X hs inferInstance T (graph (a 0)).ker).mpr
      exact ⟨inferInstance, inferInstance, inferInstance⟩
    intro U f
    rw [graphs, Divisor.inverse, DivFamilies.comap_mul]
    exact DivFamilies.effective_mul (hg f) (ih (fun i => a i.succ) f)

def FieldRanks (X : SchemeOverRing k) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ Spec (.of k))
    (n : ℕ) (a : Fin n → (Over.mk b ⟶ X)),
    Degree ((graphs n a).subschemeι ≫ proj X (Over.mk b)) n

def FieldFactorization (X : SchemeOverRing k) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ Spec (.of k))
    (d : ℕ) (I : Family X d (Over.mk b)),
    ∃ (n : ℕ) (a : Fin n → (Over.mk b ⟶ X)), I.val = graphs n a

lemma graphs_degree (hs : SmoothOfRelativeDimension 1 X.hom) (hr : FieldRanks X)
    {T : SchemeOverRing k} (d : ℕ) (a : Fin d → (T ⟶ X)) :
    Degree ((graphs d a).subschemeι ≫ proj X T) d := by
  apply (MODA03.degreeIff X hs inferInstance T _ d).mpr
  refine ⟨graphs_relative hs d a, ?_⟩
  intro K _ _ b f
  dsimp only
  rw [graphs_pull]
  obtain ⟨hf,ht,_,he⟩ := hr K b d (fun i => f ≫ a i)
  exact (MODA03.rankOverField (K := K) _ (IsLocalRing.closedPoint K)).trans (he _)

/-- Classify the universal sum. On geometric points the rank fixes the number of terms in any factorization. -/
lemma assemble [Smooth X.hom] [GeometricallyIntegral X.hom]
    (hs : SmoothOfRelativeDimension 1 X.hom) (hr : FieldRanks X) (hf : FieldFactorization X)
    (d : ℕ) (h : Laws X d) (r : (presheaf X d h).RepresentableBy H) :
    (∃ (P : SchemeOverRing k) (π : Fin d → (P ⟶ X)) (q : P ⟶ H),
      Product π ∧ (show Family X d P from r.homEquiv q).val = graphs d π ∧
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ Spec (.of k))
        (z : Over.mk b ⟶ H), ∃ a : Over.mk b ⟶ P, a ≫ q = z) ∧
      ∀ {Y : Scheme.{u}} (g : Y ⟶ H.left), Surjective (pullback.snd q.left g)) ∧
    UniversallyClosed H.hom ∧ GeometricallyIrreducible H.hom := by
  obtain ⟨T,π,hπ,hp,hi,_⟩ := powers X d
  let D : Family X d T := ⟨_, graphs_degree hs hr d π⟩
  let q := r.homEquiv.symm D
  have eq : (show Family X d T from r.homEquiv q).val = graphs d π :=
    congrArg Subtype.val (r.homEquiv.apply_symm_apply D)
  have lift (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ Spec (.of k))
      (z : Over.mk b ⟶ H) : ∃ a : Over.mk b ⟶ T, a ≫ q = z := by
    let I : Family X d (Over.mk b) := r.homEquiv z
    obtain ⟨n,a,e⟩ := hf K b d I
    have hd := I.property
    rw [e] at hd
    have hn : n = d := ((hr K b n a).2.2.2 (IsLocalRing.closedPoint K)).symm.trans (hd.2.2.2 _)
    subst n
    obtain ⟨f,ef,_⟩ := hπ _ a
    refine ⟨f,r.homEquiv.injective ?_⟩
    rw [r.homEquiv_comp]
    apply Subtype.ext
    change inverseIdeal X f (show Family X d T from r.homEquiv q).val = I.val
    rw [eq, ← DivFamilies.inverse_eq_hilb, graphs_pull, funext ef, e]
  have := surj_of_points q lift
  exact ⟨⟨T,π,q,hπ,eq,lift,fun _ => inferInstance⟩, descend q⟩

section
variable {K : Type u} [Field K] [IsAlgClosed K] {Y : Scheme.{u}}
open IsLocalRing

lemma selfLength {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Module.length A A = Module.length B B := by
  let : Algebra A B := e.toRingHom.toAlgebra
  let E := LinearEquiv.ofBijective (Algebra.linearMap A B) e.bijective
  exact E.length_eq.trans (Module.length_eq_of_surjective e.surjective)

lemma localLength (K A : Type u) [Field K] [IsAlgClosed K] [CommRing A] [IsLocalRing A]
    [Algebra K A] [Module.Finite K A] :
    (Module.length A A).toNat = Module.finrank K A := by
  have : IsLocalHom (algebraMap K A) := inferInstance
  have hh := IsLocalRing.length_restrictScalars K A A
  have he : Function.Bijective (algebraMap (ResidueField K) (ResidueField A)) := by
    have : Module.Finite K (ResidueField A) := Module.Finite.of_surjective
      (Algebra.algHom K A (ResidueField A)).toLinearMap (residue_surjective (R := A))
    constructor
    · exact (algebraMap (ResidueField K) (ResidueField A)).injective
    · intro a
      obtain ⟨x,rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)
        (K := ResidueField A)).surjective a
      exact ⟨residue K x, by rw [ResidueField.algebraMap_residue, IsScalarTower.algebraMap_apply K A (ResidueField A)]; rfl⟩
  rw [Module.length_eq_of_surjective he.2, Module.length_eq_finrank, Module.length_eq_finrank,
    Module.finrank_self, Nat.cast_one, mul_one] at hh
  rw [← hh, ENat.toNat_natCast]

/-- Decompose the finite algebra into its Artinian localizations. The residue degrees are all one. -/
lemma finiteLength (p : Y ⟶ Spec (.of K)) [IsFinite p] [Flat p] (t : Spec (.of K)) :
    p.finrank t = ∑ᶠ x : Y, (Module.length (Y.presheaf.stalk x) (Y.presheaf.stalk x)).toNat := by
  classical
  have : IsAffine Y := isAffine_of_isAffineHom p
  obtain ⟨φ,e⟩ := Spec.map_surjective (Y.isoSpec.inv ≫ p)
  have hφ : φ.hom.Finite := (IsFinite.SpecMap_iff φ).mp (by rw [e]; infer_instance)
  let := φ.hom.toAlgebra
  let A := Γ(Y, ⊤)
  have : Module.Finite K A := hφ
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  let : Fintype (PrimeSpectrum A) := Fintype.ofFinite _
  have eq : p.finrank t = Module.finrank K A := by
    rw [← Scheme.Hom.finrank_comp_left_of_isIso Y.isoSpec.inv, ← e]
    change (Spec.map (CommRingCat.ofHom (algebraMap K A))).finrank _ = _
    rw [Scheme.Hom.finrank_SpecMap_algebraMap, Module.rankAtStalk_eq_finrank_of_free]
    rfl
  let E : PrimeSpectrum A ≃ Y := Y.isoSpec.inv.homeomorph.toEquiv
  rw [eq, IsArtinianRing.finrank_eq_sum_primeSpectrum, ← finsum_comp_equiv E,
    finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro q _
  let D := Localization.AtPrime q.asIdeal
  have : Module.Finite K D := Module.Finite.of_surjective (Algebra.algHom K A D).toLinearMap
    (IsArtinianRing.localization_surjective q.asIdeal.primeCompl D)
  let i : Y.presheaf.stalk (E q) ≅ CommRingCat.of D :=
    asIso (Y.isoSpec.inv.stalkMap q) ≪≫ Spec.stalkIso _ q
  rw [selfLength i.commRingCatIsoToRingEquiv]
  exact (localLength K D).symm

open SchemeFoundations.CartierRestrictionStalks (closedImmersionStalkKer)
open Specs.SchemeFoundations.ClosedSubschemes (idealStalk)

lemma stalk_chart (I : Y.IdealSheafData) (x : Y) (U : Y.affineOpens) (hx : x ∈ U.1) :
    idealStalk I x = (I.ideal U).map (Y.presheaf.germ U.1 x hx).hom := by
  exact SchemeFoundations.CartierRestrictionStalks.idealStalk_eq_chart I U ⟨x,hx⟩

lemma stalk_ext {I J : Y.IdealSheafData} (h : ∀ x, idealStalk I x = idealStalk J x) :
    I = J := by
  apply Scheme.IdealSheafData.ext
  funext U
  ext s
  rw [U.2.mem_ideal_iff, U.2.mem_ideal_iff (I := J.ideal U)]
  exact forall_congr' fun x => forall_congr' fun hx => by
    rw [← stalk_chart, ← stalk_chart, h]

lemma off_support (I : Y.IdealSheafData) (x : Y) (h : x ∉ I.support) : idealStalk I x = ⊤ := by
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : Y.Opens) from trivial)
  exact (stalk_chart I x ⟨U,hU⟩ hx).trans (MODA03.stalkTop I _ x hx h)

lemma stalk_mul (I J : Y.IdealSheafData) (x : Y) :
    idealStalk (I * J) x = idealStalk I x * idealStalk J x := by
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : Y.Opens) from trivial)
  simp only [stalk_chart _ x ⟨U,hU⟩ hx, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Ideal.map_mul]

def mult (I : Y.IdealSheafData) (x : Y) :=
  (Module.length (Y.presheaf.stalk x) ((Y.presheaf.stalk x) ⧸ idealStalk I x)).toNat

lemma mult_zero (I : Y.IdealSheafData) (x : Y) (h : x ∉ I.support) : mult I x = 0 := by
  unfold mult
  rw [off_support I x h]
  simp

lemma mult_at (I : Y.IdealSheafData) (x : I.subscheme) :
    mult I (I.subschemeι x) =
    (Module.length (I.subscheme.presheaf.stalk x) (I.subscheme.presheaf.stalk x)).toNat := by
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show I.subschemeι x ∈ (⊤ : Y.Opens) from trivial)
  unfold mult
  rw [SchemeFoundations.CartierRestrictionStalks.idealStalk_eq_chart I ⟨U,hU⟩ ⟨_,hx⟩, ← closedImmersionStalkKer I x,
    Module.length_eq_of_surjective (S := Y.presheaf.stalk (I.subschemeι x)) (R := _ ⧸ RingHom.ker (I.subschemeι.stalkMap x).hom) Ideal.Quotient.mk_surjective,
    selfLength (RingHom.quotientKerEquivOfSurjective (I.subschemeι.stalkMap_surjective x))]

/-- Extend local lengths by zero along the closed immersion into the ambient curve. -/
lemma rank_sum (p : Y ⟶ Spec (.of K)) (I : Y.IdealSheafData)
    [IsFinite (I.subschemeι ≫ p)] [Flat (I.subschemeι ≫ p)] (t : Spec (.of K)) :
    (I.subschemeι ≫ p).finrank t = ∑ᶠ x, mult I x := by
  rw [finiteLength (K := K)]
  have h : (Set.range I.subschemeι).indicator (mult I) = mult I := by
    funext x
    by_cases hx : x ∈ Set.range I.subschemeι
    · exact Set.indicator_of_mem hx _
    rw [Set.indicator_of_notMem hx, mult_zero I x (by change x ∉ (I.support : Set Y); rwa [← I.range_subschemeι])]
  conv_rhs => rw [← h, ← finsum_mem_def, finsum_mem_range I.subschemeι.isClosedEmbedding.injective]
  exact finsum_congr fun x => (mult_at I x).symm

omit [IsAlgClosed K] in
lemma support_closed (p : Y ⟶ Spec (.of K)) (I : Y.IdealSheafData)
    [IsFinite (I.subschemeι ≫ p)] {x : Y} (h : x ∈ I.support) : IsClosed ({x} : Set Y) := by
  change x ∈ (I.support : Set Y) at h
  rw [← I.range_subschemeι] at h
  obtain ⟨z,rfl⟩ := h
  simpa using I.subschemeι.isClosedEmbedding.isClosed_iff_image_isClosed.mp
    (MODA03.finiteStalk (k := K) (I.subschemeι ≫ p) z).1

lemma dvr_power {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (J : Ideal R) (hj : J ≠ ⊥) :
    J = maximalIdeal R ^ (Module.length R (R ⧸ J)).toNat := by
  obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n,hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hj ha
  rw [← Ideal.span_singleton_pow, ← ha.maximalIdeal_eq] at hn
  rw [hn, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal, ENat.toNat_natCast]

omit [IsAlgClosed K] in
lemma stalk_power (p : Y ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 p]
    (I : Y.IdealSheafData) [IsFinite (I.subschemeι ≫ p)] (x : Y) :
    idealStalk I x = maximalIdeal (Y.presheaf.stalk x) ^ mult I x := by
  by_cases h : x ∈ I.support
  · obtain ⟨_,_⟩ := MODA03.dvrOverField p x (support_closed p I h)
    apply dvr_power
    obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset
      (show x ∈ (⊤ : Y.Opens) from trivial)
    have he := (MODA03.finiteIdealOverField p I ⟨U,hU⟩ x hx).2
    rw [stalk_chart I x ⟨U,hU⟩ hx]
    intro e
    exact (mem_nonZeroDivisors_iff_ne_zero.mp (he 0 (by rw [e, Ideal.span_singleton_eq_bot.mpr rfl]))) rfl
  · rw [off_support I x h, mult_zero I x h, pow_zero, Ideal.one_eq_top]

omit [IsAlgClosed K] in
lemma mult_add (p : Y ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 p]
    (I J : Y.IdealSheafData) [IsFinite (I.subschemeι ≫ p)] [IsFinite (J.subschemeι ≫ p)]
    (x : Y) : mult (I * J) x = mult I x + mult J x := by
  by_cases hc : IsClosed ({x} : Set Y)
  · obtain ⟨_,_⟩ := MODA03.dvrOverField p x hc
    unfold mult at *
    rw [stalk_mul, stalk_power p I x, stalk_power p J x, ← pow_add,
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal, ENat.toNat_natCast]
    simp only [IsDiscreteValuationRing.length_quotient_pow_maximalIdeal, ENat.toNat_natCast]
  · have hi : x ∉ I.support := fun h => hc (support_closed p I h)
    have hj : x ∉ J.support := fun h => hc (support_closed p J h)
    rw [mult_zero I x hi, mult_zero J x hj, mult_zero _ _ (fun h => Or.elim h hi hj), zero_add]

omit [IsAlgClosed K] in
lemma finiteMult (p : Y ⟶ Spec (.of K)) (I : Y.IdealSheafData) {d : ℕ}
    (h : Degree (I.subschemeι ≫ p) d) : Function.HasFiniteSupport (mult I) := by
  obtain ⟨e⟩ := HilbCharts.fieldBound (K := K) _ h
  have : Finite I.subscheme := Finite.of_injective e e.injective
  apply (Set.finite_range I.subschemeι).subset
  rw [I.range_subschemeι]
  exact fun x hx => by_contra fun hn => hx (mult_zero I x hn)

variable {b : Spec (.of K) ⟶ Spec (.of k)}

omit [IsAlgClosed K] in
lemma single_degree (a : Over.mk b ⟶ X) :
    Degree ((graph a).ker.subschemeι ≫ proj X (Over.mk b)) 1 := by
  have := graph_iso a
  exact ⟨inferInstance, inferInstance, inferInstance, fun x => by
    rw [Scheme.Hom.finrank_eq_one_of_isIso]; rfl⟩

lemma single_mult (a : Over.mk b ⟶ X) (x : space X (Over.mk b))
    (hx : graph a (closedPoint K) = x) :
    mult (graph a).ker x = 1 ∧ ∀ y, y ≠ x → mult (graph a).ker y = 0 := by
  classical
  have hz (y) (hy : y ≠ x) : mult (graph a).ker y = 0 := by
    apply mult_zero
    change y ∉ ((graph a).ker.support : Set _)
    rw [Scheme.Hom.support_ker, (graph a).isClosedEmbedding.isClosed_range.closure_eq]
    rintro ⟨t,rfl⟩
    exact hy ((congrArg (graph a) (Subsingleton.elim (α := PrimeSpectrum K) t (closedPoint K))).trans hx)
  refine ⟨?_,hz⟩
  obtain ⟨hf,ht,_,hr⟩ := single_degree a
  have h := hr (closedPoint K)
  rw [rank_sum (K := K), finsum_eq_sum_of_support_subset _ (s := {x}) (by
    intro y hy
    exact Finset.mem_singleton.mpr (by_contra fun hne => hy (hz y hne))), Finset.sum_singleton] at h
  exact h

omit [IsAlgClosed K] in
lemma graphs_finite (hs : SmoothOfRelativeDimension 1 X.hom)
    (n : ℕ) (a : Fin n → (Over.mk b ⟶ X)) :
    let f := (graphs n a).subschemeι ≫ proj X (Over.mk b)
    IsFinite f ∧ Flat f ∧ LocallyOfFinitePresentation f :=
  (MODA03.finiteFreeIff X hs inferInstance _ _).mp (graphs_relative hs n a)

lemma fieldRanks (hs : SmoothOfRelativeDimension 1 X.hom) : FieldRanks X := by
  intro L _ _ c n a
  induction n with
  | zero =>
    rw [graphs]
    exact HilbCharts.emptyDegree _
  | succ n ih =>
    let u := a 0
    let v := fun i : Fin n => a i.succ
    let p := proj X (Over.mk c)
    have : SmoothOfRelativeDimension 1 p := inferInstanceAs
      (SmoothOfRelativeDimension 1 (pullback.snd X.hom c))
    have h₁ := single_degree u
    have h₂ := ih v
    have f₁ := finiteMult (K := L) p _ h₁
    have f₂ := finiteMult (K := L) p _ h₂
    obtain ⟨hf,ht,hl⟩ := graphs_finite hs _ a
    obtain ⟨fi,ti,_,ri⟩ := h₁
    obtain ⟨fj,tj,_,rj⟩ := h₂
    refine ⟨hf,ht,hl,fun t => ?_⟩
    have ei := ri t
    have ej := rj t
    rw [rank_sum (K := L)] at ei ej ⊢
    rw [graphs]
    change (∑ᶠ x, mult ((graph u).ker * graphs n v) x) = n + 1
    simp_rw [mult_add (K := L) p (graph u).ker (graphs n v)]
    rw [finsum_add_distrib f₁ f₂, ei, ej, add_comm]

lemma graph_at (hs : SmoothOfRelativeDimension 1 X.hom) (x : space X (Over.mk b))
    (hx : IsClosed ({x} : Set (space X (Over.mk b)))) :
    ∃ a : Over.mk b ⟶ X, graph a (closedPoint K) = x := by
  let p := pullback.snd X.hom b
  have : SmoothOfRelativeDimension 1 p := inferInstanceAs
    (SmoothOfRelativeDimension 1 (pullback.snd X.hom b))
  have := SmoothOfRelativeDimension.smooth 1 p
  let j := pointOfClosedPoint (K := K) p x hx
  have hj : j ≫ p = 𝟙 _ := pointOfClosedPoint_comp p x hx
  let a : Over.mk b ⟶ X := Over.homMk (j ≫ pullback.fst X.hom b) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hj]; exact Category.id_comp b)
  have e : graph a = j := by
    apply pullback.hom_ext
    · exact pullback.lift_fst ..
    · exact (graph_proj a).trans hj.symm
  exact ⟨a, by rw [e]; exact pointOfClosedPoint_apply p x hx _⟩

/-- Remove one copy of a closed point and recurse on the sum of multiplicities. -/
lemma realize (hs : SmoothOfRelativeDimension 1 X.hom)
    (n : ℕ) (f : space X (Over.mk b) → ℕ) (hf : Function.HasFiniteSupport f)
    (hc : ∀ x, f x ≠ 0 → IsClosed ({x} : Set (space X (Over.mk b))))
    (he : ∑ᶠ x, f x = n) :
    ∃ (m : ℕ) (a : Fin m → (Over.mk b ⟶ X)), mult (graphs m a) = f := by
  classical
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hz : ∀ x, f x = 0
    · refine ⟨0, Fin.elim0, ?_⟩
      funext x
      rw [graphs, hz]
      exact mult_zero _ _ (fun h => h)
    push Not at hz
    obtain ⟨x,hx⟩ := hz
    obtain ⟨a,ha⟩ := graph_at (b := b) hs x (hc x hx)
    obtain ⟨h1,h0⟩ := single_mult a x ha
    let g := fun y => f y - mult (graph a).ker y
    have hg : Function.HasFiniteSupport g := hf.subset fun y hy h => hy (by
      change f y - _ = 0
      rw [h, Nat.zero_sub])
    have gc : ∀ y, g y ≠ 0 → IsClosed ({y} : Set (space X (Over.mk b))) := by
      intro y hy
      apply hc y
      intro e
      exact hy (by simp [g,e])
    have add (y) : mult (graph a).ker y + g y = f y := by
      apply Nat.add_sub_of_le
      by_cases h : y = x
      · subst y; omega
      · rw [h0 y h]; omega
    let p := proj X (Over.mk b)
    have : SmoothOfRelativeDimension 1 p := inferInstanceAs
      (SmoothOfRelativeDimension 1 (pullback.snd X.hom b))
    have hD := single_degree a
    have hfin := finiteMult (K := K) p _ hD
    obtain ⟨fi,ti,_,ri⟩ := hD
    have ri' := ri (closedPoint K)
    rw [rank_sum (K := K)] at ri'
    have lt : (∑ᶠ y, g y) < n := by
      have hsum := finsum_add_distrib hfin hg
      simp_rw [add] at hsum
      omega
    obtain ⟨m,u,hu⟩ := ih _ lt g hg gc rfl
    obtain ⟨fj,_,_⟩ := graphs_finite hs m u
    refine ⟨m+1,Fin.cons a u,?_⟩
    funext y
    simp only [graphs, Fin.cons_zero, Fin.cons_succ]
    rw [mult_add (K := K) p (graph a).ker (graphs m u), hu, add]

/-- Stalkwise equality of multiplicities determines the ideal on a smooth curve. -/
lemma fieldFactorization (hs : SmoothOfRelativeDimension 1 X.hom) : FieldFactorization X := by
  intro L _ _ c d I
  let p := proj X (Over.mk c)
  have : SmoothOfRelativeDimension 1 p := inferInstanceAs
    (SmoothOfRelativeDimension 1 (pullback.snd X.hom c))
  have hf := finiteMult (K := L) p I.val I.property
  obtain ⟨fi,ti,_,ri⟩ := I.property
  have he := ri (closedPoint L)
  rw [rank_sum (K := L)] at he
  obtain ⟨m,a,ha⟩ := realize (b := c) hs d _ hf
    (fun x hx => support_closed (K := L) p I.val (by_contra fun h => hx (mult_zero _ _ h))) he
  obtain ⟨fj,_,_⟩ := graphs_finite hs m a
  refine ⟨m,a,stalk_ext fun x => ?_⟩
  rw [stalk_power (K := L) p I.val x, stalk_power (K := L) p (graphs m a) x, ha]

end

theorem cover : Specs.GeoVolumeTwo.DivCover.cover.{u} := by
  intro F _ _ C hc hs hp hi d h H r
  have : IsProper C.hom := by
    obtain ⟨n,i,_,e⟩ := hp
    have := SchemeFoundations.ProperProjectiveSpace.isProper (Spec (.of F)) n
    rw [← e]
    infer_instance
  have hd := MODA03.fieldCurve C.hom hc hs inferInstance
  exact assemble hd (fieldRanks hd) (fieldFactorization hd) d h r

end GeoVolumeTwo.DivCover
