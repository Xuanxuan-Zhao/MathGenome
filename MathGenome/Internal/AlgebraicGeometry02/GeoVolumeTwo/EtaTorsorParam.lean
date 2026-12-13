import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaParamChartMaps
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaParamFiniteScalars
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaParamProbeOpen
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTorsorParam
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaHomParam
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import Mathlib.RingTheory.Spectrum.Prime.Module
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.GeoVolumeTwo.EtaTorsorParam
universe u
noncomputable section
namespace GeoVolumeTwo.EtaTorsorParam
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Lift a basis of the finite flat fibre. Flatness over the parameter gives
the kernel intersection identity after restriction of scalars. -/
theorem fiberFlatness : Specs.GeoVolumeTwo.EtaTorsorParam.fiberFlatness.{u} := by
  classical
  intro A B N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I hflat
  let Q := I • (⊤ : Submodule B N)
  have hj : I ≤ (⊥ : Ideal B).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact IsLocalRing.map_maximalIdeal_le _
  have : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (by
    exact IsLocalRing.map_maximalIdeal_lt_top (algebraMap A B) |>.ne)
  have : IsLocalRing (B ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : Module.Free (B ⧸ I) (N ⧸ Q) := Module.free_of_flat_of_isLocalRing
  let ι := Module.Free.ChooseBasisIndex (B ⧸ I) (N ⧸ Q)
  let b : Module.Basis ι (B ⧸ I) (N ⧸ Q) := Module.Free.chooseBasis _ _
  have : Finite ι := Module.Finite.finite_basis b
  let := Fintype.ofFinite ι
  choose v hv using fun i => Q.mkQ_surjective (b i)
  let f : (ι → B) →ₗ[B] N :=
    { toFun := fun x => ∑ i, x i • v i
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }
  have red (x : ι → B) : Q.mkQ (f x) =
      b.equivFun.symm (fun i => Ideal.Quotient.mk I (x i)) := by
    rw [Module.Basis.equivFun_symm_apply]
    change Q.mkQ (∑ i, x i • v i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, hv]
    rfl
  have surj : Function.Surjective f := by
    apply LinearMap.surjective_of_surjective_comp_mkQ f I hj
    intro y
    choose x hx using fun i => Ideal.Quotient.mk_surjective (b.equivFun y i)
    exact ⟨x, (red x).trans (by rw [funext hx, LinearEquiv.symm_apply_apply])⟩
  have hk : f.ker ≤ I • (⊤ : Submodule B (ι → B)) := by
    intro x hx
    have he := red x
    rw [LinearMap.mem_ker.mp hx, map_zero] at he
    have hz := b.equivFun.symm.injective (he.symm.trans (map_zero _).symm)
    have hex : x = ∑ i, x i • (Pi.single i (1 : B) : ι → B) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hex]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem_smul (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hz i))
      Submodule.mem_top
  have hker : f.ker = ⊥ := by
    apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I _ (IsNoetherian.noetherian _) _ hj
    intro x hx
    have hi := hk hx
    rw [← Submodule.restrictScalars_mem A, Submodule.restrictScalars_map_smul_eq] at hi ⊢
    change x ∈ IsLocalRing.maximalIdeal A • (f.restrictScalars A).ker
    rw [← LinearMap.ker_inf_smul_top_eq_smul_of_flat (IsLocalRing.maximalIdeal A) (f.restrictScalars A) surj]
    exact ⟨hx, hi⟩
  have : Module.Free B N := Module.Free.of_equiv
    (LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hker, surj⟩)
  infer_instance

open scoped AlgebraicGeometry
variable {R : CommRingCat.{u}} {C : Charts R} {Z : Over (P R).left}
  {M : Type u} [Group M] {e : ℤ} {r s : ℕ} {T Y : Over (Spec R)}

abbrev Index (r s : ℕ) := ULift.{u} (Fin r × Fin s × Fin 2)

def matrices (R : CommRingCat.{u}) (r s : ℕ) : Over (Spec R) :=
  Over.mk (𝔸(Index.{u} r s; Spec R) ↘ Spec R)

def universal (R : CommRingCat.{u}) (r s : ℕ) : Coeff r s (matrices R r s).left :=
  fun j l k => AffineSpace.coord (Spec R) (ULift.up (j,l,k))

theorem matricesFT : FT (matrices R r s).hom := by
  change FT (𝔸(Index.{u} r s; Spec R) ↘ Spec R)
  exact ⟨inferInstance, inferInstance⟩

theorem coordinates (T : Over (Spec R)) :
    Function.Bijective (fun f : T ⟶ matrices R r s => coeffPull f.left (universal R r s)) := by
  constructor
  · intro f g h
    apply Over.OverMorphism.ext
    apply AffineSpace.hom_ext
    · exact (Over.w f).trans (Over.w g).symm
    · rintro ⟨j,l,k⟩
      exact congrFun (congrFun (congrFun h j) l) k
  · intro a
    let v : Index.{u} r s → Γ(T.left, ⊤) := fun i => a i.down.1 i.down.2.1 i.down.2.2
    refine ⟨Over.homMk (AffineSpace.homOfVector T.hom v)
      (AffineSpace.homOfVector_over T.hom v), ?_⟩
    funext j l k
    exact AffineSpace.homOfVector_appTop_coord T.hom v (ULift.up (j,l,k))

theorem coeff_comp {X Y W : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ W) (a : Coeff r s W) :
    coeffPull (f ≫ g) a = coeffPull f (coeffPull g a) := by
  funext j l k
  simp [coeffPull]

theorem rank_pull {a : Coeff r s Y.left} (ha : Rank C Y a) (f : T ⟶ Y) :
    Rank C T (coeffPull f.left a) := by
  intro D t
  rw [← coeff_comp]
  exact ha D (t ≫ f)

omit [Group M] in
theorem raw_pull {a : Coeff r s Y.left} {d : Values C Z M r s Y}
    (hd : Raw e Y a d) (f : T ⟶ Y) :
    Raw e T (coeffPull f.left a) (restrict d f) := by
  constructor
  · intro D t
    rw [← coeff_comp]
    exact hd.1 D (t ≫ f)
  · intro D F t v g h w
    apply hd.2 D F (t ≫ f) (v ≫ f) g h
    change g ≫ t.left ≫ f.left = v.left ≫ f.left
    rw [← Category.assoc, w]

omit [Group M] in
theorem restrict_comp {X : Over (Spec R)} (d : Values C Z M r s Y)
    (f : X ⟶ T) (g : T ⟶ Y) : restrict (restrict d g) f = restrict d (f ≫ g) := by
  funext D t
  simp [restrict]

theorem equations_pull {d : Values C Z M r s Y} (hd : Equations d) (f : T ⟶ Y) :
    Equations (restrict d f) := fun D t => hd D (t ≫ f)

omit [Group M] in
theorem good_pull {d : Values C Z M r s Y} (hd : Good d) (f : T ⟶ Y) :
    Good (restrict d f) := fun D t => hd D (t ≫ f)

/-- Removing the proper image of a closed defect locus represents the
condition of avoiding defects on every fibre, on arbitrary test schemes. -/
theorem removeDefects {X : Scheme.{u}} (q : X ⟶ Y.left) [IsProper q]
    (D : Set X) (hD : IsClosed D) :
    ∃ (U : Over (Spec R)) (i : U ⟶ Y), IsOpenImmersion i.left ∧
      ∀ (T : Over (Spec R)) (f : T ⟶ Y), Factors f i ↔
        ∀ (t : T.left) (x : X), q x = f.left t → x ∉ D := by
  let V : Y.left.Opens := ⟨(q '' D)ᶜ, (q.isClosedMap D hD).isOpen_compl⟩
  let U : Over (Spec R) := Over.mk (V.ι ≫ Y.hom)
  let i : U ⟶ Y := Over.homMk V.ι rfl
  refine ⟨U, i, show IsOpenImmersion V.ι from inferInstance, ?_⟩
  intro T f
  constructor
  · rintro ⟨l, rfl⟩ t x hx h
    have hv : ((l.left t : V.toScheme).1) ∈ V := (l.left t).2
    exact hv ⟨x, h, hx⟩
  · intro h
    have hr : Set.range f.left ⊆ Set.range V.ι := by
      rw [V.range_ι]
      rintro _ ⟨t, rfl⟩ ⟨x, hx, w⟩
      exact h t x w hx
    let g := IsOpenImmersion.lift V.ι f.left hr
    have hg : g ≫ V.ι = f.left := IsOpenImmersion.lift_fac _ _ _
    have w : g ≫ U.hom = T.hom := by
      change g ≫ V.ι ≫ Y.hom = _
      rw [← Category.assoc, hg, Over.w]
    exact ⟨Over.homMk g w, Over.OverMorphism.ext hg⟩

variable (S : Space C Z M e r s)

/-- Classification by the final open, with the original coefficients and
all operations fixed. In particular the parameter is unique even when
the unframed torsor admits automorphisms. -/
theorem classify (a : Coeff r s T.left) (d : Values C Z M r s T) :
    (Rank C T a ∧ Raw e T a d ∧ Equations d ∧ Good d) ↔
      ∃! w : T ⟶ S.W, coeffPull (w ≫ S.k ≫ S.j ≫ S.p ≫ S.i).left S.matrix = a ∧
        restrict S.ops (w ≫ S.k ≫ S.j) = d := by
  have := S.rankOpen
  have := S.closed
  have := S.torsorOpen
  have : Mono S.i := Over.mono_of_mono_left _
  have : Mono S.j := Over.mono_of_mono_left _
  have : Mono S.k := Over.mono_of_mono_left _
  constructor
  · rintro ⟨hr, hd, he, ht⟩
    obtain ⟨m, hm⟩ := (S.coordinates T).surjective a
    change coeffPull m.left S.matrix = a at hm
    obtain ⟨f, rfl⟩ := (S.rankTest T m).mpr (hm.symm ▸ hr)
    obtain ⟨g, ⟨hgf, hgd⟩, uniq⟩ := (S.raw T f d).mp (hm.symm ▸ hd)
    obtain ⟨b, rfl⟩ := (S.laws T g).mpr (hgd.symm ▸ he)
    obtain ⟨w, rfl⟩ := (S.torsors T b).mpr (hgd.symm ▸ ht)
    refine ⟨w, ⟨?_, by simpa only [Category.assoc] using hgd⟩, ?_⟩
    · rw [← hgf] at hm
      simpa only [Category.assoc] using hm
    · rintro y ⟨hy, hdy⟩
      have eq : (y ≫ S.k ≫ S.j) ≫ S.p = f := by
        apply (cancel_mono S.i).mp
        simp only [Category.assoc]
        exact (S.coordinates T).injective (hy.trans hm.symm)
      have h := uniq _ ⟨eq, hdy⟩
      apply (cancel_mono S.k).mp
      apply (cancel_mono S.j).mp
      simpa only [Category.assoc] using h
  · rintro ⟨w, ⟨rfl, rfl⟩, _⟩
    refine ⟨(S.rankTest T _).mp ⟨w ≫ S.k ≫ S.j ≫ S.p, by simp⟩, ?_, ?_, ?_⟩
    · simpa only [Category.assoc] using S.valid T (w ≫ S.k ≫ S.j)
    · exact (S.laws T _).mp ⟨w ≫ S.k, by simp⟩
    · simpa only [Category.assoc] using (S.torsors T (w ≫ S.k)).mp ⟨w, rfl⟩

section MatrixRank
variable {A : Type u} [CommRing A] (X : Matrix (Fin r) (Fin s) A)

/-- The ideal of scalars for which a scaled left inverse exists. -/
def splitIdeal : Ideal A where
  carrier := {a | ∃ L : Matrix (Fin s) (Fin r) A, L * X = a • (1 : Matrix (Fin s) (Fin s) A)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨L,hL⟩ ⟨K,hK⟩
    exact ⟨L + K, by rw [Matrix.add_mul, hL, hK, add_smul]⟩
  smul_mem' := by
    rintro a b ⟨L,hL⟩
    exact ⟨a • L, by rw [Matrix.smul_mul, hL, smul_smul, smul_eq_mul]⟩

theorem det_mem_splitIdeal (L : Matrix (Fin s) (Fin r) A) :
    (L * X).det ∈ splitIdeal X :=
  ⟨(L * X).adjugate * L, by rw [Matrix.mul_assoc, Matrix.adjugate_mul]⟩

theorem split_iff_top :
    (∃ d : (Fin r → A) →ₗ[A] (Fin s → A), ∀ x, d (X.mulVecLin x) = x) ↔
      splitIdeal X = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨d.toMatrix', ?_⟩
    rw [one_smul]
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact LinearMap.ext hd
  · rintro ⟨L,hL⟩
    rw [one_smul] at hL
    refine ⟨L.mulVecLin, fun x => ?_⟩
    change (L.mulVecLin.comp X.mulVecLin) x = _
    rw [← Matrix.mulVecLin_mul, hL, Matrix.mulVecLin_one, LinearMap.id_apply]

/-- The fibre test works also with empty sets of rows or columns. -/
theorem split_iff_fibers :
    splitIdeal X = ⊤ ↔ ∀ (m : Ideal A) [m.IsMaximal],
      ∃ L : Matrix (Fin s) (Fin r) (A ⧸ m), L * X.map (Ideal.Quotient.mk m) = 1 := by
  constructor
  · intro h m _
    obtain ⟨L,hL⟩ := (show (1 : A) ∈ splitIdeal X by rw [h]; trivial)
    rw [one_smul] at hL
    exact ⟨L.map (Ideal.Quotient.mk m), by rw [← Matrix.map_mul, hL]; simp⟩
  · intro h
    by_contra ne
    obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal _ ne
    obtain ⟨L,hL⟩ := h m
    choose K hK using fun i j => Ideal.Quotient.mk_surjective (L i j)
    let N : Matrix (Fin s) (Fin r) A := Matrix.of K
    have hn : N.map (Ideal.Quotient.mk m) = L := Matrix.ext hK
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr (le (det_mem_splitIdeal X N))
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, hn, hL, Matrix.det_one] at hz
    exact one_ne_zero hz

theorem probe_full (D : Probe C) (a : Coeff r s D.V) :
    D.Full a ↔ ∀ (m : Ideal D.ring) [m.IsMaximal],
      ∃ L : Matrix (Fin s) (Fin r) (D.ring ⧸ m),
        L * (Matrix.of fun j l => ∑ k, a j l k * D.coord k).map (Ideal.Quotient.mk m) = 1 :=
  (split_iff_top _).trans (split_iff_fibers _)

/-- Row expansion works without any inequality between the dimensions. -/
theorem expand_det (L : Matrix (Fin s) (Fin r) A) :
    (L * X).det = ∑ t : Fin s → Fin r, (∏ i, L i (t i)) * (X.submatrix t id).det := by
  let d := (Matrix.detRowAlternating (n := Fin s) (R := A)).toMultilinearMap
  have hx : (L * X : Matrix _ _ A) = Matrix.of (fun i => ∑ j, L i j • X j) := by
    ext i k
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [hx]
  change d (fun i => ∑ j, L i j • X j) = _
  rw [d.map_sum (α := fun _ => Fin r) (fun i j => L i j • X j)]
  apply Finset.sum_congr rfl
  intro t _
  exact d.map_smul_univ (fun i => L i (t i)) (fun i => X (t i))

def minors : Ideal A := Ideal.span (Set.range fun t : Fin s → Fin r => (X.submatrix t id).det)

theorem split_iff_minors : splitIdeal X = ⊤ ↔ minors X = ⊤ := by
  constructor
  · intro h
    obtain ⟨L,hL⟩ := (show (1 : A) ∈ splitIdeal X by rw [h]; trivial)
    rw [one_smul] at hL
    rw [Ideal.eq_top_iff_one, ← Matrix.det_one (n := Fin s) (R := A), ← hL, expand_det]
    apply Ideal.sum_mem
    intro t _
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t,rfl⟩)
  · intro h
    apply top_unique
    rw [← h]
    apply Ideal.span_le.mpr
    rintro _ ⟨t,rfl⟩
    let L := (1 : Matrix (Fin r) (Fin r) A).submatrix t id
    have hL : L * X = X.submatrix t id := by
      ext i j
      simp [L, Matrix.mul_apply, Matrix.one_apply]
    change (X.submatrix t id).det ∈ splitIdeal X
    rw [← hL]
    exact det_mem_splitIdeal X L

theorem probe_minors (D : Probe C) (a : Coeff r s D.V) :
    D.Full a ↔ minors (Matrix.of fun j l => ∑ k, a j l k * D.coord k) = ⊤ :=
  (split_iff_top _).trans (split_iff_minors _)

variable {B : Type u} [CommRing B]

theorem minors_map (f : A →+* B) : minors (X.map f) = (minors X).map f := by
  unfold minors
  rw [Ideal.map_span, ← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext t
  exact (f.map_det (X.submatrix t id)).symm

open PrimeSpectrum in
theorem affine_rank_open :
    ∃ D : Set (PrimeSpectrum A), IsClosed D ∧
      ∀ (B : Type u) [CommRing B] (f : A →+* B),
        (∃ d : (Fin r → B) →ₗ[B] (Fin s → B), ∀ x, d ((X.map f).mulVecLin x) = x) ↔
          comap f ⁻¹' D = ∅ := by
  refine ⟨zeroLocus (minors X : Set A), isClosed_zeroLocus _, ?_⟩
  intro B _ f
  rw [split_iff_top, split_iff_minors, minors_map, ← zeroLocus_empty_iff_eq_top,
    preimage_comap_zeroLocus, Ideal.map, zeroLocus_span]

end MatrixRank

section GlobalRank
variable {X V Y₀ : Scheme.{u}} (C : Charts R)
  (p : X ⟶ (P R).left) (q : X ⟶ Y₀) (a : Coeff r s Y₀)

/-- The matrix of the pencil in the chart trivialization over any open. -/
def chartMatrix (i : Fin 2) (U : X.Opens) (h : U ≤ p ⁻¹ᵁ C.opens i) :
    Matrix (Fin r) (Fin s) Γ(X, U) :=
  Matrix.of fun j l => ∑ k, q.appLE ⊤ U le_top (a j l k) *
    p.appLE _ U h (C.coord i k)

def minorSection (i : Fin 2) (U : X.Opens) (h : U ≤ p ⁻¹ᵁ C.opens i)
    (t : Fin s → Fin r) : Γ(X, U) :=
  ((chartMatrix C p q a i U h).submatrix t id).det

theorem chartMatrix_pull (f : V ⟶ X) (i : Fin 2)
    (U : X.Opens) (h : U ≤ p ⁻¹ᵁ C.opens i) (W : V.Opens) (w : W ≤ f ⁻¹ᵁ U) :
    (chartMatrix C p q a i U h).map (f.appLE U W w) =
      chartMatrix C (f ≫ p) (f ≫ q) a i W (w.trans (f.preimage_mono h)) := by
  ext j l
  simp only [chartMatrix, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
    ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

theorem minor_pull (f : V ⟶ X) (i : Fin 2)
    (U : X.Opens) (h : U ≤ p ⁻¹ᵁ C.opens i) (W : V.Opens) (w : W ≤ f ⁻¹ᵁ U)
    (t : Fin s → Fin r) :
    f.appLE U W w (minorSection C p q a i U h t) =
      minorSection C (f ≫ p) (f ≫ q) a i W (w.trans (f.preimage_mono h)) t := by
  unfold minorSection
  rw [← chartMatrix_pull C p q a f i U h W w]
  exact (f.appLE U W w).hom.map_det _

theorem chartMatrix_overlap (i j : Fin 2) (U : X.Opens) (hi : U ≤ p ⁻¹ᵁ C.opens i)
    (hj : U ≤ p ⁻¹ᵁ C.opens j) :
    chartMatrix C p q a i U hi =
      p.appLE _ U hi (C.coord i j) • chartMatrix C p q a j U hj := by
  have h : U ≤ p ⁻¹ᵁ (C.opens i ⊓ C.opens j) := le_inf hi hj
  have hh (k : Fin 2) : p.appLE _ U hj (C.coord j k) * p.appLE _ U hi (C.coord i j) =
      p.appLE _ U hi (C.coord i k) := by
    have eq := congrArg (p.appLE _ U h) (C.overlap i j k)
    simp only [map_mul, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE] at eq
    exact eq
  ext m n
  simp only [chartMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← hh]
  ring

theorem minor_overlap (i j : Fin 2) (U : X.Opens) (hi : U ≤ p ⁻¹ᵁ C.opens i)
    (hj : U ≤ p ⁻¹ᵁ C.opens j) (t : Fin s → Fin r) :
    X.basicOpen (minorSection C p q a i U hi t) ≤
      X.basicOpen (minorSection C p q a j U hj t) := by
  unfold minorSection
  rw [chartMatrix_overlap C p q a i j U hi hj]
  change X.basicOpen (p.appLE _ U hi (C.coord i j) •
    (chartMatrix C p q a j U hj).submatrix t id).det ≤ _
  rw [Matrix.det_smul, Scheme.basicOpen_mul]
  exact inf_le_right

theorem minor_res (i : Fin 2) (U : X.Opens) (h : U ≤ p ⁻¹ᵁ C.opens i)
    (W : X.Opens) (w : W ≤ U) (t : Fin s → Fin r) :
    X.basicOpen (minorSection C p q a i W (w.trans h) t) =
      W ⊓ X.basicOpen (minorSection C p q a i U h t) := by
  rw [← X.basicOpen_res _ (homOfLE w).op]
  let g := X.presheaf.map (homOfLE w).op
  have eq : chartMatrix C p q a i W (w.trans h) = (chartMatrix C p q a i U h).map g := by
    ext j l
    simp only [chartMatrix, g, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
      ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  unfold minorSection
  rw [eq]
  exact congrArg (fun z : Γ(X,W) => X.basicOpen z) (g.hom.map_det _).symm

def fullLocus : X.Opens :=
  ⨆ i : Fin 2, ⨆ t : Fin s → Fin r,
    X.basicOpen (minorSection C p q a i _ le_rfl t)

open TopologicalSpace in
theorem mem_fullLocus (x : X) (j : Fin 2) (hx : p x ∈ C.opens j) :
    x ∈ fullLocus C p q a ↔
      ∃ t, x ∈ X.basicOpen (minorSection C p q a j _ le_rfl t) := by
  simp only [fullLocus, Opens.mem_iSup]
  constructor
  · rintro ⟨i,t,ht⟩
    let W := (p ⁻¹ᵁ C.opens i) ⊓ (p ⁻¹ᵁ C.opens j)
    have hw : x ∈ W := ⟨X.basicOpen_le _ ht,hx⟩
    have he := minor_overlap C p q a i j W inf_le_left inf_le_right t
    rw [minor_res C p q a i _ le_rfl W inf_le_left,
      minor_res C p q a j _ le_rfl W inf_le_right] at he
    exact ⟨t, (he (show x ∈ W ⊓ _ from ⟨hw,ht⟩)).2⟩
  · rintro ⟨t,ht⟩
    exact ⟨j,t,ht⟩

theorem mem_minor_pull (f : V ⟶ X) (i : Fin 2) (w : ⊤ ≤ (f ≫ p) ⁻¹ᵁ C.opens i)
    (t : Fin s → Fin r) (v : V) :
    v ∈ V.basicOpen (minorSection C (f ≫ p) (f ≫ q) a i ⊤ w t) ↔
      f v ∈ X.basicOpen (minorSection C p q a i _ le_rfl t) := by
  rw [← minor_pull C p q a f i _ le_rfl ⊤ w, Scheme.basicOpen_appLE, inf_of_le_right le_top]
  rfl

open TopologicalSpace in
theorem probe_full_iff (D : Probe C) (b : D.V ⟶ Y₀) :
    D.Full (coeffPull b a) ↔ ∀ v : D.V, ∃ t,
      v ∈ D.V.basicOpen (minorSection C D.p b a D.i ⊤ D.inside t) := by
  have := D.affine
  have eq : chartMatrix C D.p b a D.i ⊤ D.inside =
      Matrix.of (fun j l => ∑ k, coeffPull b a j l k * D.coord k) := by
    ext j l
    simp only [chartMatrix, Matrix.of_apply, coeffPull, Probe.coord,
      Scheme.Hom.appTop]
    rw [b.app_eq_appLE]
    rfl
  rw [probe_minors, ← eq, minors, ← (isAffineOpen_top D.V).iSup_basicOpen_eq_self_iff,
    ← top_le_iff]
  constructor
  · intro h v
    obtain ⟨⟨_, t, rfl⟩,ht⟩ := Opens.mem_iSup.mp (h (show v ∈ (⊤ : D.V.Opens) from trivial))
    exact ⟨t,ht⟩
  · intro h v _
    obtain ⟨t,ht⟩ := h v
    exact Opens.mem_iSup.mpr ⟨⟨_,t,rfl⟩,ht⟩

theorem full_on_probe (D : Probe C) (f : D.V ⟶ X) (hf : f ≫ p = D.p) :
    D.Full (coeffPull (f ≫ q) a) ↔ ∀ v : D.V, f v ∈ fullLocus C p q a := by
  have h : ⊤ ≤ (f ≫ p) ⁻¹ᵁ C.opens D.i := hf.symm ▸ D.inside
  rw [probe_full_iff]
  apply forall_congr'
  intro v
  rw [mem_fullLocus C p q a (f v) D.i (h (show v ∈ (⊤ : D.V.Opens) from trivial))]
  apply exists_congr
  intro t
  rw [← mem_minor_pull C p q a f D.i h t v]
  simp only [hf]

end GlobalRank

theorem rank_iff_locus (C : Charts R) (a : Coeff r s Y.left) (f : T ⟶ Y) :
    Rank C T (coeffPull f.left a) ↔
      ∀ (t : T.left) (x : (pullback (P R).hom Y.hom : Scheme.{u})),
        pullback.snd (P R).hom Y.hom x = f.left t →
        x ∈ fullLocus C (pullback.fst (P R).hom Y.hom) (pullback.snd (P R).hom Y.hom) a := by
  let X := pullback (P R).hom Y.hom
  let p : X ⟶ (P R).left := pullback.fst _ _
  let q : X ⟶ Y.left := pullback.snd _ _
  have comm : p ≫ (P R).hom = q ≫ Y.hom := pullback.condition
  constructor
  · intro hr t x he
    obtain ⟨z,hz,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := q) (g := f.left) x t he
    let W := pullback q f.left
    let l := W.fromSpecResidueField z
    let g := l ≫ pullback.fst q f.left
    let b := l ≫ pullback.snd q f.left
    have hg (v : Spec (W.residueField z)) : g v = x := by
      change pullback.fst q f.left (W.fromSpecResidueField z v) = x
      rw [Scheme.fromSpecResidueField_apply,hz]
    have hb : g ≫ q = b ≫ f.left := by
      dsimp only [g,b]
      rw [Category.assoc, Category.assoc, pullback.condition]
    have hx : p x ∈ ⨆ i, C.opens i := by rw [C.cover]; trivial
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    have inside : ⊤ ≤ (g ≫ p) ⁻¹ᵁ C.opens i := by
      intro v _
      change p (g v) ∈ C.opens i
      rwa [hg]
    let D : Probe C := ⟨_,inferInstance,g ≫ p,i,inside⟩
    have w : b ≫ T.hom = D.overBase.hom := by
      change b ≫ T.hom = (g ≫ p) ≫ (P R).hom
      rw [Category.assoc g p, comm, ← Category.assoc g q, hb, Category.assoc b, Over.w]
    have h := hr D (Over.homMk b w)
    change D.Full (coeffPull b (coeffPull f.left a)) at h
    rw [← coeff_comp, ← hb, full_on_probe C p q a D g rfl] at h
    let v := IsLocalRing.closedPoint (W.residueField z)
    exact hg v ▸ h v
  · intro h D b
    have w : D.p ≫ (P R).hom = (b.left ≫ f.left) ≫ Y.hom := by
      rw [Category.assoc, Over.w, Over.w]
      rfl
    let g : D.V ⟶ X := pullback.lift _ _ w
    have hp : g ≫ p = D.p := pullback.lift_fst _ _ _
    have hq : g ≫ q = b.left ≫ f.left := pullback.lift_snd _ _ _
    rw [← coeff_comp, ← hq, full_on_probe C p q a D g hp]
    intro v
    apply h (b.left v)
    exact congrArg (fun m : D.V ⟶ Y.left => m v) hq

theorem rankOpen (C : Charts R) (a : Coeff r s Y.left) :
    ∃ (U : Over (Spec R)) (i : U ⟶ Y), IsOpenImmersion i.left ∧
      ∀ (T : Over (Spec R)) (f : T ⟶ Y), Factors f i ↔ Rank C T (coeffPull f.left a) := by
  have : IsProper (P R).hom := SchemeFoundations.ProperProjectiveSpace.isProper _ _
  let p := pullback.fst (P R).hom Y.hom
  let q := pullback.snd (P R).hom Y.hom
  obtain ⟨U,i,hi,H⟩ := removeDefects (Y := Y) q _ (fullLocus C p q a).isOpen.isClosed_compl
  refine ⟨U,i,hi,fun T f => ?_⟩
  rw [H, rank_iff_locus]
  simp only [Set.mem_compl_iff, not_not]
  rfl


theorem probeBundle {D : Probe C} {a : Coeff r s D.V} (h : D.Full a) :
    Module.Finite D.ring (D.E a) ∧ Module.Projective D.ring (D.E a) := by
  refine ⟨inferInstance, ?_⟩
  obtain ⟨d, hd⟩ := h
  let m := D.rel a
  let l := LinearMap.id - m.comp d
  have hl : m.range ≤ l.ker := by
    rintro _ ⟨x,rfl⟩
    change m x - m (d (m x)) = 0
    rw [show d (m x) = x from hd x, sub_self]
  refine Module.Projective.of_split (m.range.liftQ l hl) m.range.mkQ ?_
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := m.range.mkQ_surjective x
  change m.range.mkQ (v - m (d v)) = m.range.mkQ v
  rw [map_sub, show m.range.mkQ (m (d v)) = 0 from
    Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨_,rfl⟩, sub_zero]

section BaseChange
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

def scaled (n : ℕ) (u : Bˣ) : (Fin n → A) →ₗ[A] (Fin n → B) :=
  (u : B) • (Algebra.linearMap A B).compLeft (Fin n)

theorem scaled_baseChange (n : ℕ) (u : Bˣ) : IsBaseChange B (scaled (A := A) n u) := by
  have h := IsBaseChange.finitePow (Fin n) (IsBaseChange.linearMap A B)
  apply IsBaseChange.of_equiv (h.equiv.trans (LinearEquiv.smulOfUnit u))
  intro v
  rw [LinearEquiv.trans_apply, IsBaseChange.equiv_tmul, one_smul]
  rfl

abbrev Coker (X : Matrix (Fin r) (Fin s) A) :=
  (Fin r → A) ⧸ X.mulVecLin.range

theorem twisted_baseChange (X : Matrix (Fin r) (Fin s) A) (Y : Matrix (Fin r) (Fin s) B)
    (u : Bˣ) (h : Y = (u : B) • X.map (algebraMap A B)) (e : ℤ) :
    ∃ L : Coker X →ₗ[A] Coker Y, IsBaseChange B L ∧
      ∀ v : Fin r → A, L (Submodule.Quotient.mk v) =
        Submodule.Quotient.mk (fun j => (↑(u ^ e) : B) * algebraMap A B (v j)) := by
  let d := scaled (A := A) s (u ^ (e-1))
  let b := scaled (A := A) r (u ^ e)
  have comm : b.comp X.mulVecLin = (Y.mulVecLin.restrictScalars A).comp d := by
    apply LinearMap.ext
    intro v
    change (↑(u ^ e) : B) • ((algebraMap A B) ∘ X.mulVec v) =
      Y.mulVec ((↑(u ^ (e-1)) : B) • ((algebraMap A B) ∘ v))
    have hm : (algebraMap A B) ∘ X.mulVec v = (X.map (algebraMap A B)).mulVec
        ((algebraMap A B) ∘ v) := funext ((algebraMap A B).map_mulVec X v)
    rw [hm, h, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, ← Units.val_mul,
      ← zpow_add_one, sub_add_cancel]
  let π := Y.mulVecLin.range.mkQ
  have hk : X.mulVecLin.range ≤ ((π.restrictScalars A).comp b).ker := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.comp_apply b, comm]
    exact (LinearMap.exact_map_mkQ_range Y.mulVecLin).apply_apply_eq_zero (d x)
  let L := X.mulVecLin.range.liftQ _ hk
  refine ⟨L, ?_, fun v => rfl⟩
  exact IsBaseChange.of_right_exact B d b L comm
    (show L.comp X.mulVecLin.range.mkQ = (π.restrictScalars A).comp b from rfl)
    (scaled_baseChange _ _) (scaled_baseChange _ _)
    (LinearMap.exact_map_mkQ_range _) (Submodule.mkQ_surjective _)
    (LinearMap.exact_map_mkQ_range _) (Submodule.mkQ_surjective _)

end BaseChange

section ProbeTransport
variable {D F : Probe C} (f : F.V ⟶ D.V) (h : f ≫ D.p = F.p)
  {a : Coeff r s D.V} {b : Coeff r s F.V}
  (hab : coeffPull f a = b)

def pencil (D : Probe C) (a : Coeff r s D.V) : Matrix (Fin r) (Fin s) D.ring :=
  Matrix.of fun j l => ∑ k, a j l k * D.coord k

include h in
theorem overlapCoord :
    IsUnit (F.coord D.i) ∧ ∀ k, F.coord k = F.coord D.i * f.appTop (D.coord k) := by
  have hj : ⊤ ≤ F.p ⁻¹ᵁ C.opens D.i := by
    rw [← h, Scheme.Hom.comp_preimage]
    exact (show ⊤ ≤ f ⁻¹ᵁ ⊤ from le_rfl).trans (f.preimage_mono D.inside)
  have hw : ⊤ ≤ F.p ⁻¹ᵁ (C.opens F.i ⊓ C.opens D.i) := le_inf F.inside hj
  have hc (k : Fin 2) : f.appTop (D.coord k) = F.p.appLE _ ⊤ hj (C.coord D.i k) := by
    have eq := Scheme.Hom.appLE_comp_appLE f D.p (C.opens D.i) ⊤ ⊤ D.inside le_top
    simp only [h] at eq
    unfold Probe.coord
    rw [← eq, CommRingCat.comp_apply]
    exact ConcreteCategory.congr_hom (f.app_eq_appLE (U := ⊤)) _
  constructor
  · have hh := (C.overlapUnit F.i D.i).map (F.p.appLE _ ⊤ hw).hom
    change IsUnit (F.p.appLE _ ⊤ hw ((P R).left.presheaf.map (homOfLE inf_le_left).op (C.coord F.i D.i))) at hh
    rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE] at hh
    exact hh
  · intro k
    rw [mul_comm, hc]
    have hh := congrArg (F.p.appLE _ ⊤ hw) (C.overlap F.i D.i k)
    simp only [map_mul, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE] at hh
    exact hh.symm

include h hab in
theorem pencil_pull :
    pencil F b = F.coord D.i • (pencil D a).map f.appTop := by
  subst b
  ext j l
  simp only [pencil, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    map_sum, map_mul, coeffPull, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [(overlapCoord f h).2 k]
  ring

include h hab in
theorem probe_baseChange (e : ℤ) :
    letI := f.appTop.hom.toAlgebra
    ∃ (u : F.ringˣ) (L : D.E a →ₗ[D.ring] F.E b), (u : F.ring) = F.coord D.i ∧
      IsBaseChange F.ring L ∧
      ∀ v : Fin r → D.ring, L (Submodule.Quotient.mk v) =
        Submodule.Quotient.mk (fun j => (↑(u ^ e) : F.ring) * f.appTop (v j)) := by
  let := f.appTop.hom.toAlgebra
  obtain ⟨u,hu⟩ := (overlapCoord f h).1
  have he : pencil F b = (u : F.ring) • (pencil D a).map (algebraMap D.ring F.ring) := by
    rw [hu]
    exact pencil_pull f h hab
  obtain ⟨L,hL,hm⟩ := twisted_baseChange _ _ u he e
  exact ⟨u,L,hu,hL,hm⟩

/-- Uniqueness on the actual quotient, including for negative twists. -/
theorem transport_unique (e : ℤ) {u u' : F.ringˣ}
    {L L' : D.E a →+ F.E b} (hu : (u : F.ring) = F.coord D.i)
    (hu' : (u' : F.ring) = F.coord D.i)
    (hl : ∀ v : Fin r → D.ring, L (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (fun j => (↑(u ^ e) : F.ring) * f.appTop (v j)))
    (hl' : ∀ v : Fin r → D.ring, L' (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (fun j => (↑(u' ^ e) : F.ring) * f.appTop (v j))) : L = L' := by
  obtain rfl : u = u' := Units.ext (hu.trans hu'.symm)
  apply AddMonoidHom.ext
  intro x
  obtain ⟨v,rfl⟩ := (D.rel a).range.mkQ_surjective x
  exact (hl v).trans (hl' v).symm

end ProbeTransport
/-- The shear trivializes the algebra after its own faithfully flat base
change, so there is no separate differential condition to impose. -/
theorem etale_of_shear {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] {I : Type u} [Finite I]
    (E : TensorProduct A B B ≃ₐ[A] (I → B))
    (hE : ∀ x i, E (TensorProduct.tmul A x 1) i = x) : Algebra.Etale A B := by
  let L : TensorProduct A B B ≃ₐ[B] (I → B) :=
    AlgEquiv.ofRingEquiv (f := E.toRingEquiv) (by
      intro x
      exact funext (hE x))
  have : Algebra.Etale B (TensorProduct A B B) := Algebra.Etale.of_equiv L.symm
  exact Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat B


section Algebra
variable {D : Probe C} (d : Data Z M r s D) (hd : d.Laws)

/-- The ring operations live on the quotient itself. -/
@[instance_reducible] def quotientRing (hd : d.Laws) : CommRing (D.E d.a) where
  __ := (inferInstance : AddCommGroup (D.E d.a))
  mul x y := d.mul x y
  one := d.one
  zero_mul x := by change d.mul 0 x = 0; rw [map_zero]; rfl
  mul_zero x := map_zero (d.mul x)
  left_distrib x y z := map_add (d.mul x) y z
  right_distrib x y z := by change d.mul (x+y) z = _; rw [map_add]; rfl
  mul_assoc := hd.2.1
  mul_comm := hd.1
  one_mul := hd.2.2.1
  mul_one x := (hd.1 _ _).trans (hd.2.2.1 _)

def structureHom (hd : d.Laws) :
    letI := quotientRing d hd
    D.alg Z →+* D.E d.a :=
  letI := quotientRing d hd
  { d.str with
    map_one' := hd.2.2.2.1
    map_mul' := hd.2.2.2.2.1 }

def translation (hd : d.Laws) (m : M) :
    letI := quotientRing d hd
    letI := (structureHom d hd).toAlgebra
    D.E d.a →ₐ[D.alg Z] D.E d.a :=
  letI := quotientRing d hd
  letI := (structureHom d hd).toAlgebra
  { (d.act m).toAddMonoidHom with
    map_one' := by
      change d.act m d.one = d.one
      rw [← hd.2.2.2.1, hd.2.2.2.2.2.1]
    map_mul' := hd.2.2.2.2.2.2.1 m
    commutes' := hd.2.2.2.2.2.1 m }

include hd in
theorem finite_algebra :
    letI := quotientRing d hd
    letI := (structureHom d hd).toAlgebra
    Module.Finite (D.alg Z) (D.E d.a) := by
  let := quotientRing d hd
  let := (structureHom d hd).toAlgebra
  let := (pullback.snd Z.hom D.p).appTop.hom.toAlgebra
  have tower : IsScalarTower D.ring (D.alg Z) (D.E d.a) := by
    constructor
    intro x c y
    change d.mul (d.str ((pullback.snd Z.hom D.p).appTop x * c)) y = x • d.mul (d.str c) y
    rw [d.linear, map_smul]
    rfl
  exact Module.Finite.of_restrictScalars_finite D.ring _ _

omit [Group M] in
def shear {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (ρ : M → B →ₐ[A] B) :
    TensorProduct A B B →ₐ[A] (M → B) :=
  AlgHom.pi fun m => Algebra.TensorProduct.lift (AlgHom.id A B) (ρ m)
    (fun _ _ => Commute.all _ _)

omit [Group M] in
theorem shear_tmul {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (ρ : M → B →ₐ[A] B) (x y : B) (m : M) :
    shear ρ (TensorProduct.tmul A x y) m = x * ρ m y := rfl

include hd in
theorem torsor_iff_shear [Finite M] :
    letI := quotientRing d hd
    letI := (structureHom d hd).toAlgebra
    d.Torsor ↔ Module.FaithfullyFlat (D.alg Z) (D.E d.a) ∧
      Function.Bijective (shear (translation d hd)) := by
  let := quotientRing d hd
  let := (structureHom d hd).toAlgebra
  constructor
  · rintro ⟨B,alg,b,ρ,mul,one,str,act,_,hf,_,E,hE⟩
    let e : D.E d.a ≃ₐ[D.alg Z] B :=
      { b with
        map_mul' := mul
        commutes' := str }
    refine ⟨Module.FaithfullyFlat.of_linearEquiv _ _ e.toLinearEquiv, ?_⟩
    let G : TensorProduct (D.alg Z) (D.E d.a) (D.E d.a) ≃ₐ[D.alg Z] (M → D.E d.a) :=
      ((Algebra.TensorProduct.congr e e).trans E).trans
        (AlgEquiv.piCongrRight fun _ => e.symm)
    have eq : (shear (translation d hd) : _ → M → D.E d.a) = G := by
      funext z
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul x y =>
        funext m
        change x * translation d hd m y =
          e.symm (E (TensorProduct.tmul (D.alg Z) (e x) (e y)) m)
        apply e.injective
        rw [hE, e.apply_symm_apply, map_mul]
        exact congrArg (e x * ·) (act m y)
    rw [eq]
    exact G.bijective
  · rintro ⟨hf,hs⟩
    let E := AlgEquiv.ofBijective _ hs
    have he : Algebra.Etale (D.alg Z) (D.E d.a) := by
      apply etale_of_shear E
      intro x i
      change x * translation d hd i 1 = x
      rw [map_one,mul_one]
    exact ⟨CommRingCat.of (D.E d.a), (structureHom d hd).toAlgebra, AddEquiv.refl _,
      translation d hd, fun _ _ => rfl, rfl, fun _ => rfl, fun _ _ => rfl,
      finite_algebra d hd, hf, he, E, fun _ _ _ => rfl⟩

end Algebra

section AffineLocus
variable (A N : Type u) [CommRing A] [AddCommGroup N] [Module A N]

def positiveFree : Set (PrimeSpectrum A) :=
  Subtype.val '' {x : Module.freeLocus A N | 0 < Module.rankAtStalk N x.val}

theorem positiveFree_open [Module.FinitePresentation A N] : IsOpen (positiveFree A N) := by
  have h : IsLocallyConstant (fun x : Module.freeLocus A N => Module.rankAtStalk N x.val) :=
    Module.isLocallyConstant_rankAtStalk_freeLocus
  exact Module.isOpen_freeLocus.isOpenMap_subtype_val _ (h {n | 0 < n})

theorem positiveFree_iff [Module.FinitePresentation A N] :
    positiveFree A N = Set.univ ↔ Module.FaithfullyFlat A N := by
  constructor
  · intro h
    have h' (p : PrimeSpectrum A) : p ∈ Module.freeLocus A N ∧ 0 < Module.rankAtStalk N p := by
      obtain ⟨x,hx,rfl⟩ := Set.eq_univ_iff_forall.mp h p
      exact ⟨x.property,hx⟩
    have : Module.Projective A N := Module.freeLocus_eq_univ_iff.mp
      (Set.eq_univ_iff_forall.mpr fun p => (h' p).1)
    refine ⟨?_⟩
    intro m hm htop
    let p : PrimeSpectrum A := ⟨m,hm.isPrime⟩
    have hs := (Module.rankAtStalk_pos_iff_mem_support p).mp (h' p).2
    have ha : Module.annihilator A N ≤ m := Module.annihilator_le_of_mem_support hs
    obtain ⟨x,hx,hy⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      m (⊤ : Submodule A N) Module.Finite.fg_top htop.ge
    have hx' : x ∈ m := ha (Module.mem_annihilator.mpr fun n => hy n trivial)
    exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using m.sub_mem hx' hx))
  · intro h
    apply Set.eq_univ_iff_forall.mpr
    intro p
    refine ⟨⟨p, Set.eq_univ_iff_forall.mp Module.freeLocus_eq_univ p⟩, ?_, rfl⟩
    apply (Module.rankAtStalk_pos_iff_mem_support p).mpr
    rw [Module.mem_support_iff]
    let e := LocalizedModule.equivTensorProduct p.asIdeal.primeCompl N
    exact e.toEquiv.nontrivial_congr.mpr
      ((Module.FaithfullyFlat.nontrivial_tensorProduct_iff_left A _ (N := N)).mpr inferInstance)

variable {A N} {W : Type u} [AddCommGroup W] [Module A W]

def isoLocus (g : N →ₗ[A] W) : Set (PrimeSpectrum A) :=
  (Module.support A g.ker)ᶜ ∩ (Module.support A (W ⧸ g.range))ᶜ

theorem isoLocus_open [IsNoetherianRing A] [Module.Finite A N] [Module.Finite A W]
    (g : N →ₗ[A] W) : IsOpen (isoLocus g) :=
  (Module.isClosed_support (R := A) (M := g.ker)).isOpen_compl.inter
    (Module.isClosed_support (R := A) (M := W ⧸ g.range)).isOpen_compl

theorem isoLocus_iff (g : N →ₗ[A] W) :
    isoLocus g = Set.univ ↔ Function.Bijective g := by
  simp only [isoLocus, Set.eq_univ_iff_forall, Set.mem_inter_iff, Set.mem_compl_iff,
    forall_and, ← Set.eq_empty_iff_forall_notMem,
    Module.support_eq_empty_iff,
    Submodule.subsingleton_iff_eq_bot, Submodule.Quotient.subsingleton_iff,
    LinearMap.ker_eq_bot, LinearMap.range_eq_top]
  rfl

end AffineLocus

section TorsorLocus
variable [Finite M] {D : Probe C} (d : Data Z M r s D) (hd : d.Laws)

/-- Over a chart of Z take the positive free locus intersected with the
invertibility locus of the canonical algebra map. -/
def torsorLocus (hd : d.Laws) : Set (PrimeSpectrum (D.alg Z)) :=
  letI := quotientRing d hd
  letI := (structureHom d hd).toAlgebra
  positiveFree (D.alg Z) (D.E d.a) ∩ isoLocus (shear (translation d hd)).toLinearMap

include hd in
theorem torsorLocus_open [IsNoetherianRing (D.alg Z)] : IsOpen (torsorLocus d hd) := by
  let := quotientRing d hd
  let := (structureHom d hd).toAlgebra
  have := finite_algebra d hd
  have hfp : Module.FinitePresentation (D.alg Z) (D.E d.a) := Module.finitePresentation_of_finite _ _
  exact (positiveFree_open (D.alg Z) (D.E d.a)).inter (isoLocus_open (shear (translation d hd)).toLinearMap)

include hd in
theorem torsorLocus_iff [IsNoetherianRing (D.alg Z)] :
    torsorLocus d hd = Set.univ ↔ d.Torsor := by
  let := quotientRing d hd
  let := (structureHom d hd).toAlgebra
  have := finite_algebra d hd
  have hfp : Module.FinitePresentation (D.alg Z) (D.E d.a) := Module.finitePresentation_of_finite _ _
  have inter {α : Type u} (U V : Set α) : U ∩ V = Set.univ ↔ U = Set.univ ∧ V = Set.univ := by
    simp only [Set.eq_univ_iff_forall, Set.mem_inter_iff, forall_and]
  unfold torsorLocus
  rw [inter, positiveFree_iff, isoLocus_iff, torsor_iff_shear d hd]
  rfl

end TorsorLocus

section Families

/-- Finiteness for each stage after taking the rank open. -/
theorem finiteType_over [IsNoetherianRing R] (f : T ⟶ Y) (hY : FT Y.hom)
    (hf : FT f.left) : FT T.hom := by
  obtain ⟨h₁,h₂⟩ := hY
  obtain ⟨h₃,h₄⟩ := hf
  rw [← Over.w f]
  exact ⟨inferInstance,inferInstance⟩

theorem open_finiteType [IsNoetherianRing R] (f : T ⟶ Y) (hY : FT Y.hom)
    (hf : IsOpenImmersion f.left) : FT T.hom := by
  have := hY.1
  have := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  exact finiteType_over f hY ⟨inferInstance,inferInstance⟩

theorem stage_finiteType [IsNoetherianRing R] {U H B W : Over (Spec R)}
    (i : U ⟶ matrices R r s) (p : H ⟶ U) (j : B ⟶ H) (k : W ⟶ B)
    (hi : IsOpenImmersion i.left) (hp : FT p.left)
    (hj : IsClosedImmersion j.left) (hk : IsOpenImmersion k.left) : FT W.hom :=
  open_finiteType k (finiteType_over j (finiteType_over p
    (open_finiteType i matricesFT hi) hp) ⟨inferInstance,inferInstance⟩) hk

omit [Group M] in
theorem raw_bundle {d : Values C Z M r s T} {a : Coeff r s T.left}
    (hr : Rank C T a) (hd : Raw e T a d) (D : Probe C) (t : D.overBase ⟶ T) :
    Module.Finite D.ring (D.E (d D t).a) ∧ Module.Projective D.ring (D.E (d D t).a) :=
  probeBundle (by rw [hd.1 D t]; exact hr D t)

omit [Group M] in
theorem raw_transport {d : Values C Z M r s T} {a : Coeff r s T.left}
    (hd : Raw e T a d) {D F : Probe C} (t : D.overBase ⟶ T) (v : F.overBase ⟶ T)
    (f : F.V ⟶ D.V) (h : f ≫ D.p = F.p) (w : f ≫ t.left = v.left) :
    letI := f.appTop.hom.toAlgebra
    let g := pullback.lift (pullback.fst Z.hom F.p) (pullback.snd Z.hom F.p ≫ f)
      (show pullback.fst Z.hom F.p ≫ Z.hom = _ by rw [Category.assoc,h,pullback.condition])
    ∃ L : D.E (d D t).a →ₗ[D.ring] F.E (d F v).a, IsBaseChange F.ring L ∧
      L (d D t).one = (d F v).one ∧
      (∀ x y, L ((d D t).mul x y) = (d F v).mul (L x) (L y)) ∧
      (∀ c, L ((d D t).str c) = (d F v).str (g.appTop c)) ∧
      ∀ m x, L ((d D t).act m x) = (d F v).act m (L x) := by
  let := f.appTop.hom.toAlgebra
  have hab : coeffPull f (d D t).a = (d F v).a := by
    rw [hd.1 D t, hd.1 F v, ← coeff_comp, w]
  obtain ⟨u,L,hu,hL,hl⟩ := probe_baseChange f h hab e
  obtain ⟨u',L',hu',hl',laws⟩ := hd.2 D F t v f h w
  have he : L.toAddMonoidHom = L' := transport_unique f e hu hu' hl hl'
  rw [← he] at laws
  exact ⟨L,hL,laws⟩

end Families

section HomFiniteType
open GeoVolumeTwo.EtaHomParam
open Specs.GeoVolumeTwo.EtaHomParam
variable {S : Scheme.{u}} {m n : ℕ}

/-- Finite type is forced by the functorial kernel equations. The representing
scheme is a retract over the base of the zero scheme in affine space. -/
theorem kernel_finiteType (d : Fin n → Fin m → Γ(S,⊤)) (H : Over S)
    (c : ∀ T : Over S, (T ⟶ H) ≃ Solution d T)
    (hc : ∀ {A B : Over S} (f : A ⟶ B) (g : B ⟶ H) k,
      (c A (f ≫ g)).val k = f.left.appTop ((c B g).val k)) :
    LocallyOfFiniteType H.hom := by
  let Y := space S m
  have haf : IsAffineHom Y.hom :=
    inferInstanceAs (IsAffineHom (𝔸(ULift.{u} (Fin m); S) ↘ S))
  have hft : LocallyOfFiniteType Y.hom :=
    inferInstanceAs (LocallyOfFiniteType (𝔸(ULift.{u} (Fin m); S) ↘ S))
  obtain ⟨Z,j,hj,h⟩ := vanishing Y (rows d Y (points m Y (𝟙 Y)))
  have factor {T : Over S} (f : T ⟶ Y) :
      (∀ k, rows d T (points m T f) k = 0) ↔ ∃ l : T ⟶ Z, l ≫ j = f := by
    simpa only [rows_comp, Category.comp_id] using h f
  let x := c H (𝟙 H)
  obtain ⟨l,hl⟩ := (factor ((points m H).symm x.val)).mp (by
    rw [Equiv.apply_symm_apply]; exact x.property)
  let z : Solution d Z := ⟨points m Z j, (factor j).mpr ⟨𝟙 Z,Category.id_comp _⟩⟩
  let g := (c Z).symm z
  have hlg : l ≫ g = 𝟙 H := by
    apply (c H).injective
    apply Subtype.ext
    funext k
    rw [hc, show c Z g = z from (c Z).apply_symm_apply z]
    change l.left.appTop (points m Z j k) = x.val k
    rw [← points_comp, hl, Equiv.apply_symm_apply]
  have hZ : IsAffineHom Z.hom := by rw [← Over.w j]; infer_instance
  have hs : IsSeparated (g.left ≫ H.hom) := by rw [Over.w]; infer_instance
  have := IsSeparated.of_comp g.left H.hom
  have hcl : IsClosedImmersion (l.left ≫ g.left) := by
    change IsClosedImmersion (l ≫ g).left
    rw [hlg]
    exact inferInstanceAs (IsClosedImmersion (𝟙 H.left))
  have := IsClosedImmersion.of_comp l.left g.left
  rw [← Over.w l, ← Over.w j]
  infer_instance

theorem hom_finiteType {E F : (line S).left.Modules} (P : Representation E F)
    (h : localEquations E F) : FT P.H.hom := by
  have := P.affine
  refine ⟨?_,inferInstance⟩
  choose U hu hd using h
  have cover : (⨆ s, (U s).1) = ⊤ :=
    top_le_iff.mp fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hu x⟩
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @LocallyOfFiniteType)
    (S.openCoverOfIsOpenCover (fun s => (U s).1) cover)).mpr
  intro s
  let i := (U s).1.ι
  let D := (hd s).some
  let H := (Over.pullback i).obj P.H
  let c (T : Over (U s).1.toScheme) : (T ⟶ H) ≃ Solution D.d T :=
    ((Over.mapPullbackAdj i).homEquiv T P.H).symm.trans
      ((P.classify ((Over.map i).obj T)).trans (D.coords T))
  refine kernel_finiteType D.d H c ?_
  intro A B f g k
  simp only [c, Equiv.trans_apply]
  rw [(Over.mapPullbackAdj i).homEquiv_naturality_left_symm (Y := P.H) f g, P.natural]
  exact D.natural f _ k


variable {I : Type u} (E F : I → (line S).left.Modules)

def Sections (T : Over S) := ∀ i, Maps (E i) (F i) T

def Simultaneous (J : Finset I) : Prop :=
  ∃ H : Over S, IsAffineHom H.hom ∧ FT H.hom ∧
    ∃ a : Sections E F H, ∀ (T : Over S) (b : Sections E F T),
      ∃! f : T ⟶ H, ∀ i ∈ J, specialize f (a i) = b i

variable [AlgebraicGeometry.IsNoetherian S]
  (hE : ∀ i, IsFiniteLocallyFree (E i)) (hF : ∀ i, IsFiniteLocallyFree (F i))

include hE hF in
theorem simultaneous (J : Finset I) : Simultaneous E F J := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    let H := Over.mk (𝟙 S)
    refine ⟨H,inferInstanceAs (IsAffineHom (𝟙 S)),
      ⟨inferInstanceAs (LocallyOfFiniteType (𝟙 S)),inferInstanceAs (QuasiCompact (𝟙 S))⟩,
      fun _ => 0,fun T b => ?_⟩
    refine ⟨Over.homMk T.hom (Category.comp_id _),by simp,fun y _ => ?_⟩
    apply Over.OverMorphism.ext
    exact (Category.comp_id y.left).symm.trans (Over.w y)
  | @insert i J hi ih =>
    obtain ⟨H,ha,⟨ht,hq⟩,a,univ⟩ := ih
    obtain ⟨he,⟨P,x,hx⟩,_⟩ := representable (E i) (F i) (hE i) (hF i)
    have := P.affine
    obtain ⟨hp,hp'⟩ := hom_finiteType P he
    let K := Over.mk (pullback.fst H.hom P.H.hom ≫ H.hom)
    let l : K ⟶ H := Over.homMk (pullback.fst _ _) rfl
    let r : K ⟶ P.H := Over.homMk (pullback.snd _ _) pullback.condition.symm
    let c : Sections E F K := Function.update (fun j => specialize l (a j)) i (specialize r x)
    have ci : c i = specialize r x := Function.update_self ..
    have cj (j : I) (hj : j ∈ J) : c j = specialize l (a j) :=
      Function.update_of_ne (show j ≠ i from fun eq => hi (eq ▸ hj)) _ _
    have haf : IsAffineHom (pullback.fst H.hom P.H.hom) :=
      MorphismProperty.pullback_fst _ _ P.affine
    have hK : IsAffineHom K.hom := by dsimp [K]; infer_instance
    have htK : FT K.hom := by dsimp [K, FT]; exact ⟨inferInstance,inferInstance⟩
    refine ⟨K,hK,htK,c,fun T b => ?_⟩
    obtain ⟨u,hu,unique⟩ := univ T b
    let v := (P.classify T).symm (b i)
    have hv : specialize v x = b i := (hx T v).symm.trans ((P.classify T).apply_symm_apply _)
    let m := pullback.lift u.left v.left ((Over.w u).trans (Over.w v).symm)
    let f : T ⟶ K := Over.homMk m (by
      change m ≫ pullback.fst H.hom P.H.hom ≫ H.hom = T.hom
      rw [← Category.assoc, pullback.lift_fst, Over.w])
    have fl : f ≫ l = u := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
    have fr : f ≫ r = v := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
    refine ⟨f, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [ci, ← specialize_comp, fr, hv]
      · rw [cj j hj, ← specialize_comp, fl, hu j hj]
    · intro g hg
      have gl : g ≫ l = u := by
        apply unique
        intro j hj
        rw [specialize_comp, ← cj j hj, hg j (Finset.mem_insert_of_mem hj)]
      have gr : g ≫ r = v := by
        apply (P.classify T).injective
        rw [hx,hx,hv,specialize_comp,← ci,hg i (Finset.mem_insert_self ..)]
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · exact congrArg (fun z : T ⟶ H => z.left) (gl.trans fl.symm)
      · exact congrArg (fun z : T ⟶ P.H => z.left) (gr.trans fr.symm)

include hE hF in
theorem simultaneous_closed [Finite I] (Y : Over S) (b c : Sections E F Y) :
    ∃ (Z : Over S) (j : Z ⟶ Y), IsClosedImmersion j.left ∧
      ∀ (T : Over S) (f : T ⟶ Y), (∃ l : T ⟶ Z, l ≫ j = f) ↔
        ∀ i, specialize f (b i) = specialize f (c i) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨H,ha,_,a,h⟩ := simultaneous E F hE hF Finset.univ
  obtain ⟨u,hu,_⟩ := h Y b
  obtain ⟨v,hv,_⟩ := h Y c
  obtain ⟨X,j,hj,he⟩ := equalizerClosed u v
  let Z := Over.mk (j ≫ Y.hom)
  let k : Z ⟶ Y := Over.homMk j rfl
  refine ⟨Z,k,hj,fun T f => ?_⟩
  constructor
  · rintro ⟨l,rfl⟩ i
    have eq := (he (l ≫ k)).mpr ⟨l.left,rfl⟩
    rw [← hu i (Finset.mem_univ i), ← hv i (Finset.mem_univ i), ← specialize_comp,
      ← specialize_comp, eq]
  · intro eq
    have huv : f ≫ u = f ≫ v := by
      apply (h T (fun i => specialize f (b i))).unique
      · intro i hi
        rw [specialize_comp,hu i hi]
      · intro i hi
        rw [specialize_comp,hv i hi,eq]
    obtain ⟨l,hl⟩ := (he f).mp huv
    have w : l ≫ Z.hom = T.hom := by
      change l ≫ j ≫ Y.hom = _
      rw [← Category.assoc,hl,Over.w]
    exact ⟨Over.homMk l w, Over.OverMorphism.ext hl⟩

end HomFiniteType

section Galois
open scoped TensorProduct
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  (ρ : M → B →ₐ[A] B)

/-- Fixed points give precisely the scalar algebra. -/
def Invariants : Prop :=
  Function.Injective (algebraMap A B) ∧
    ∀ b : B, (∀ m, ρ m b = b) → ∃ a : A, algebraMap A B a = b

omit [Group M] in
theorem invariants_of_torsor [Module.FaithfullyFlat A B]
    (hi : Function.Injective (shear ρ)) : Invariants ρ := by
  refine ⟨FaithfulSMul.algebraMap_injective A B, ?_⟩
  intro b hb
  have eq : (1 : B) ⊗ₜ[A] b = b ⊗ₜ[A] (1 : B) := by
    apply hi
    funext m
    simp only [shear_tmul,hb,map_one,one_mul,mul_one]
  let Q := (Algebra.linearMap A B).range
  have h1 : Q.mkQ 1 = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨1,map_one (algebraMap A B)⟩
  change b ∈ Q
  rw [← Submodule.Quotient.mk_eq_zero]
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B) (B ⧸ Q)
  have he := congrArg (Q.mkQ.lTensor B) eq
  simpa only [LinearMap.lTensor_tmul, h1, TensorProduct.tmul_zero, map_zero,
    TensorProduct.mk_apply, Submodule.mkQ_apply] using he

variable [Fintype M]
  (h1 : ∀ b, ρ 1 b = b) (hm : ∀ m n b, ρ (m*n) b = ρ m (ρ n b))
  (hinv : Invariants ρ)

include hm hinv in
theorem invariantTrace :
    ∃ τ : B →ₗ[A] A, ∀ b, algebraMap A B (τ b) = ∑ m, ρ m b := by
  have h (b : B) : ∃ a : A, algebraMap A B a = ∑ m, ρ m b := by
    apply hinv.2
    intro g
    rw [map_sum]
    simp_rw [← hm]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun m => ρ m b)
  choose t ht using h
  refine ⟨{ toFun := t, map_add' := ?_, map_smul' := ?_ },ht⟩
  · intro x y
    apply hinv.1
    simp only [map_add,ht,Finset.sum_add_distrib]
  · intro a x
    apply hinv.1
    simp only [RingHom.id_apply,smul_eq_mul,map_mul,ht,AlgHom.commutes,Algebra.smul_def,Finset.mul_sum]

variable {n : ℕ} (x y : Fin n → B) (τ : B →ₗ[A] A)
  (ht : ∀ b, algebraMap A B (τ b) = ∑ m, ρ m b)
  [DecidableEq M] (hxy : ∀ m, ∑ j, x j * ρ m (y j) = if m = 1 then 1 else 0)

include h1 ht hxy in
theorem trace_expansion (b : B) : ∑ j, τ (y j * b) • x j = b := by
  simp only [Algebra.smul_def, ht, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ m, (∑ j, x j * ρ m (y j)) * ρ m b := by
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = b := by simp [hxy, ite_mul, h1]

include h1 ht hxy in
theorem projective_of_delta : Module.Projective A B := by
  let v : B →ₗ[A] (Fin n → A) :=
    LinearMap.pi fun j => τ.comp (LinearMap.mul A B (y j))
  let w : (Fin n → A) →ₗ[A] B :=
    { toFun := fun a => ∑ j, a j • x j
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }
  exact Module.Projective.of_split v w
    (LinearMap.ext fun b => trace_expansion ρ h1 x y τ ht hxy b)

include h1 ht hxy in
theorem shear_injective_of_delta : Function.Injective (shear ρ) := by
  let inv : (M → B) → B ⊗[A] B := fun z =>
    ∑ j, (∑ m, z m * ρ m (y j)) ⊗ₜ[A] x j
  suffices Function.LeftInverse inv (shear ρ) from this.injective
  intro z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add, show inv (shear ρ a + shear ρ b) = inv (shear ρ a) + inv (shear ρ b) by
      simp only [inv, Pi.add_apply, add_mul, Finset.sum_add_distrib, TensorProduct.add_tmul],ha,hb]
  | tmul a b =>
    calc
      _ = ∑ j, a ⊗ₜ[A] (τ (y j * b) • x j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← TensorProduct.smul_tmul, Algebra.smul_def,
          ht,Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro m _
        rw [shear_tmul,map_mul]
        ring
      _ = _ := by rw [← TensorProduct.tmul_sum,trace_expansion ρ h1 x y τ ht hxy]

include h1 hm hinv in
theorem torsor_of_invariants [Module.Finite A B] (hs : Function.Surjective (shear ρ)) :
    Module.FaithfullyFlat A B ∧ Function.Bijective (shear ρ) := by
  classical
  obtain ⟨z,hz⟩ := hs (fun m => if m = 1 then 1 else 0)
  obtain ⟨n,x,y,rfl⟩ := TensorProduct.exists_sum_tmul_eq z
  have hxy : ∀ m, ∑ j, x j * ρ m (y j) = if m = 1 then 1 else 0 := by
    intro m
    simpa only [map_sum,Finset.sum_apply,shear_tmul] using congrFun hz m
  obtain ⟨τ,ht⟩ := invariantTrace ρ hm hinv
  have := projective_of_delta ρ h1 x y τ ht hxy
  refine ⟨⟨?_⟩,shear_injective_of_delta ρ h1 x y τ ht hxy,hs⟩
  intro m hmax htop
  obtain ⟨a,ha,hann⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    m (⊤ : Submodule A B) Module.Finite.fg_top htop.ge
  have az : a = 0 := hinv.1 (by simpa [Algebra.smul_def] using hann 1 trivial)
  exact hmax.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa [az] using ha))

include h1 ht hxy in
theorem trace_one [Module.FaithfullyFlat A B] : ∃ t : B, τ t = 1 := by
  have h : (1 : B) ∈ Ideal.map (algebraMap A B) τ.range := by
    have he := trace_expansion ρ h1 x y τ ht hxy 1
    rw [← he]
    apply Ideal.sum_mem
    intro j _
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (LinearMap.mem_range_self τ _))
  change 1 ∈ τ.range
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) τ.range,Ideal.mem_comap,map_one]
  exact h

omit [Group M] [Fintype M] [DecidableEq M] in
def difference : B →ₗ[A] (M → B) :=
  LinearMap.pi fun m => LinearMap.id - (ρ m).toLinearMap

omit [Group M] [Fintype M] [DecidableEq M] in
theorem difference_apply (b : B) (m : M) :
    difference ρ b m = b - ρ m b := rfl

omit [Group M] [Fintype M] [DecidableEq M] in
def SplitFixed : Prop :=
  ∃ (p : B →ₗ[A] A) (k : (M → B) →ₗ[A] B),
    (∀ a, p (algebraMap A B a) = a) ∧
    ∀ b, algebraMap A B (p b) + k (difference ρ b) = b

omit [Group M] [Fintype M] [DecidableEq M] in
theorem invariants_of_split (h : SplitFixed ρ) : Invariants ρ := by
  obtain ⟨p,k,hp,hk⟩ := h
  refine ⟨Function.LeftInverse.injective (g := p) hp, fun b hb => ⟨p b,?_⟩⟩
  have he : difference ρ b = 0 := funext fun m => sub_eq_zero.mpr (hb m).symm
  simpa only [he,map_zero,add_zero] using hk b

include h1 hm in
theorem split_of_torsor [Module.FaithfullyFlat A B] (hs : Function.Bijective (shear ρ)) :
    SplitFixed ρ := by
  classical
  obtain ⟨τ,ht⟩ := invariantTrace ρ hm (invariants_of_torsor ρ hs.1)
  obtain ⟨z,hz⟩ := hs.2 (fun m => if m = 1 then 1 else 0)
  obtain ⟨n,x,y,rfl⟩ := TensorProduct.exists_sum_tmul_eq z
  have hxy : ∀ m, ∑ j, x j * ρ m (y j) = if m = 1 then 1 else 0 := by
    intro m
    simpa only [map_sum,Finset.sum_apply,shear_tmul] using congrFun hz m
  obtain ⟨t,ht1⟩ := trace_one ρ h1 x y τ ht hxy
  let p := τ.comp (LinearMap.mul A B t)
  let k : (M → B) →ₗ[A] B := ∑ m, (LinearMap.mul A B (ρ m t)).comp (LinearMap.proj m)
  refine ⟨p,k,?_,?_⟩
  · intro a
    change τ (t * algebraMap A B a) = a
    rw [mul_comm,← Algebra.smul_def,map_smul,ht1,smul_eq_mul,mul_one]
  · intro b
    have hsum : ∑ m, ρ m t = 1 := by rw [← ht,ht1,map_one]
    change algebraMap A B (τ (t*b)) + _ = b
    rw [ht]
    simp only [k, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mul_apply',
      LinearMap.proj_apply, difference_apply, map_mul, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hsum, one_mul]
    abel

include h1 hm in
theorem torsor_iff_split [Module.Finite A B] :
    (Module.FaithfullyFlat A B ∧ Function.Bijective (shear ρ)) ↔
      SplitFixed ρ ∧ Function.Surjective (shear ρ) := by
  constructor
  · rintro ⟨hf,hs⟩
    exact ⟨split_of_torsor ρ h1 hm hs,hs.2⟩
  · rintro ⟨h,hs⟩
    exact torsor_of_invariants ρ h1 hm (invariants_of_split ρ h) hs

end Galois

section ProjectiveLineTest

variable {K A B : Type u} [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra A B] [Module K B] [IsScalarTower K A B]
  {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module K X] [Module K Y] [Module K Z]

/-- Split exactness at both initial terms of a complex. -/
def SplitPair (f : X →ₗ[K] Y) (g : Y →ₗ[K] Z) : Prop :=
  ∃ (p : Y →ₗ[K] X) (k : Z →ₗ[K] Y),
    (∀ a, p (f a) = a) ∧ ∀ b, f (p b) + k (g b) = b

omit [Group M] in
theorem shear_span (K : Type u) [CommRing K] [Algebra K A] [Module K B]
    [IsScalarTower K A B] (ρ : M → B →ₐ[A] B) :
    Function.Surjective (shear ρ) ↔
      Submodule.span K (Set.range fun w : B × B => fun m => w.1 * ρ m w.2) = ⊤ := by
  let P := Submodule.span K (Set.range fun w : B × B => fun m => w.1 * ρ m w.2)
  constructor
  · intro h
    apply top_unique
    intro z hz; clear hz
    obtain ⟨w,rfl⟩ := h z
    induction w using TensorProduct.inductionOn with
    | tmul x y => exact Submodule.subset_span ⟨(x,y),rfl⟩
    | add x y hx hy => rw [map_add]; exact P.add_mem hx hy
  · intro h z
    have hz : z ∈ P := by rw [show P = ⊤ from h]; trivial
    have le : P ≤ (shear ρ).toLinearMap.range.restrictScalars K := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨x,y⟩,rfl⟩
      exact ⟨TensorProduct.tmul A x y,rfl⟩
    exact le hz

theorem split_criterion (K : Type u) [CommRing K] [Algebra K A] [Module K B]
    [IsScalarTower K A B] [Module.Finite A B] [Finite M] (ρ : M → B →ₐ[A] B)
    (h1 : ∀ b, ρ 1 b = b) (hm : ∀ m n b, ρ (m*n) b = ρ m (ρ n b)) :
    (Module.FaithfullyFlat A B ∧ Function.Bijective (shear ρ)) ↔
    SplitPair ((Algebra.linearMap A B).restrictScalars K) ((difference ρ).restrictScalars K) ∧
      Submodule.span K (Set.range fun w : B × B => fun m => w.1 * ρ m w.2) = ⊤ := by
  classical
  let := Fintype.ofFinite M
  rw [← shear_span K ρ]
  constructor
  · rintro ⟨hf,hs⟩
    obtain ⟨p,k,hp,hk⟩ := split_of_torsor ρ h1 hm hs
    exact ⟨⟨p.restrictScalars K,k.restrictScalars K,hp,hk⟩,hs.2⟩
  · rintro ⟨⟨p,k,hp,hk⟩,hs⟩
    apply torsor_of_invariants ρ h1 hm _ hs
    refine ⟨Function.LeftInverse.injective (g := p) hp,fun b hb => ⟨p b,?_⟩⟩
    have he : difference ρ b = 0 := funext fun m => sub_eq_zero.mpr (hb m).symm
    have h : algebraMap A B (p b) + k (difference ρ b) = b := hk b
    simpa only [he,map_zero,add_zero] using h

end ProjectiveLineTest

section TestData
variable {D : Probe C} (d : Data Z M r s D)

abbrev chartAlgebra (D : Probe C) (Z : Over (P R).left) : Algebra D.ring (D.alg Z) :=
  (pullback.snd Z.hom D.p).appTop.hom.toAlgebra

def scalarInclusion :
    letI := chartAlgebra D Z
    D.alg Z →ₗ[D.ring] D.E d.a :=
  letI := chartAlgebra D Z
  { d.str with map_smul' := d.linear }

def actionDifference : D.E d.a →ₗ[D.ring] (M → D.E d.a) :=
  LinearMap.pi fun m => LinearMap.id - d.act m

def shearValues (w : D.E d.a × D.E d.a) (m : M) := d.mul w.1 (d.act m w.2)

/-- All three modules used here are over the line. In particular the test
does not require a prior flatness assumption on the algebra over Z. -/
theorem chart_criterion [Finite M] (hd : d.Laws) :
    letI := chartAlgebra D Z
    d.Torsor ↔ SplitPair (scalarInclusion d) (actionDifference d) ∧
      Submodule.span D.ring (Set.range (shearValues d)) = ⊤ := by
  let := chartAlgebra D Z
  let := quotientRing d hd
  let := (structureHom d hd).toAlgebra
  have hf := finite_algebra d hd
  have tower : IsScalarTower D.ring (D.alg Z) (D.E d.a) := by
    constructor
    intro x c y
    change d.mul (d.str ((pullback.snd Z.hom D.p).appTop x * c)) y = x • d.mul (d.str c) y
    rw [d.linear, map_smul]
    rfl
  exact (torsor_iff_shear d hd).trans (split_criterion D.ring (translation d hd)
    hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2)

end TestData

section UniversalSpan
open TensorProduct
variable {A B N W : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup N] [Module A N] [AddCommGroup W] [Module A W] [Module B W]
  [IsScalarTower A B W]

private theorem extend_nontrivial (K L : Type u) [Field K] [Field L] [Algebra A K]
    [Algebra A L] [Algebra K L] [inst : IsScalarTower A K L] [Nontrivial (K ⊗[A] N)] :
    Nontrivial (L ⊗[A] N) := by
  exact (AlgebraTensorModule.cancelBaseChange A K L L N).nontrivial_congr.mp
    ((Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right K L).mpr inferInstance)

theorem support_fiber [Module.Finite A N] (q : PrimeSpectrum B)
    (hp : PrimeSpectrum.comap (algebraMap A B) q ∈ Module.support A N) :
    Nontrivial (q.asIdeal.ResidueField ⊗[A] N) := by
  let p := PrimeSpectrum.comap (algebraMap A B) q
  let K := p.asIdeal.ResidueField
  let L := q.asIdeal.ResidueField
  let := (Ideal.ResidueField.map p.asIdeal q.asIdeal (algebraMap A B) rfl).toAlgebra
  have tower : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply A B L x).trans <|
    (Ideal.ResidueField.map_algebraMap p.asIdeal q.asIdeal (algebraMap A B) rfl x).symm
  have : Nontrivial (K ⊗[A] N) :=
    (Module.mem_support_iff_nontrivial_residueField_tensorProduct p).mp hp
  exact extend_nontrivial K L (inst := by assumption) (A := A) (N := N)
theorem universal_span [Module.Finite A N] {f : N →ₗ[A] W} (hf : IsBaseChange B f)
    (s : Set N) :
    Submodule.span B (f '' s) = ⊤ ↔ ∀ q : PrimeSpectrum B,
      PrimeSpectrum.comap (algebraMap A B) q ∉ Module.support A (N ⧸ Submodule.span A s) := by
  let U := Submodule.span A s
  let Q := N ⧸ U
  let V := Submodule.span B (f '' s)
  constructor
  · intro h q hp
    let L := q.asIdeal.ResidueField
    have : Nontrivial (L ⊗[A] Q) := support_fiber q hp
    let g : N →ₗ[A] L ⊗[A] Q := (TensorProduct.mk A L Q 1).comp U.mkQ
    have le : V ≤ LinearMap.ker (hf.lift g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hf.lift_eq]
      change (1 : L) ⊗ₜ[A] U.mkQ x = 0
      rw [show U.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero U).mpr
        (Submodule.subset_span hx), tmul_zero]
    have hz (x : Q) : (1 : L) ⊗ₜ[A] x = 0 := by
      obtain ⟨y,rfl⟩ := U.mkQ_surjective x
      have hy : hf.lift g (f y) = 0 := le (show f y ∈ V by rw [show V = ⊤ from h]; trivial)
      rw [hf.lift_eq] at hy
      exact hy
    obtain ⟨x,hx⟩ := exists_ne (0 : L ⊗[A] Q)
    apply hx
    clear hx
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      simpa only [smul_tmul',smul_eq_mul,mul_one,smul_zero] using congrArg (fun z : L ⊗[A] Q => a • z) (hz b)
    | add _ _ hx hy => rw [hx,hy,add_zero]
  · intro h
    let I := Module.annihilator A Q
    have ht : I.map (algebraMap A B) = ⊤ := by
      by_contra hn
      obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal _ hn
      apply h ⟨m,hm.isPrime⟩
      rw [Module.support_eq_zeroLocus]
      exact Ideal.map_le_iff_le_comap.mp le
    apply top_unique
    intro w hw
    clear hw
    refine hf.inductionOn w ?_ (fun b _ hh => V.smul_mem b hh) (fun _ _ => V.add_mem)
    intro x
    have le : U ≤  (V.restrictScalars A).comap f := by
      apply Submodule.span_le.mpr
      intro y hy
      change f y ∈ V
      exact Submodule.subset_span ⟨y,hy,rfl⟩
    have le' : I.map (algebraMap A B) ≤ Ideal.comap (RingHom.id B)
        (LinearMap.ker (LinearMap.toSpanSingleton B _ (V.mkQ (f x)))) := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro a ha
      have hu : a • x ∈ U := (Submodule.Quotient.mk_eq_zero U).mp
        (by rw [Submodule.Quotient.mk_smul]; exact Module.mem_annihilator.mp ha _)
      change algebraMap A B a • V.mkQ (f x) = 0
      rw [← map_smul, IsScalarTower.algebraMap_smul, ← map_smul]
      exact (Submodule.Quotient.mk_eq_zero V).mpr (le hu)
    have hh : (1 : B) • V.mkQ (f x) = 0 := le' (by rw [ht]; trivial : (1 : B) ∈ I.map _)
    rw [one_smul] at hh
    exact (Submodule.Quotient.mk_eq_zero V).mp hh

end UniversalSpan

section ShearLocus
variable {D F : Probe C} (d : Data Z M r s D) (b : Data Z M r s F)

omit [Group M] in
theorem shear_transport [Algebra D.ring F.ring]
    (L : D.E d.a →ₗ[D.ring] F.E b.a) (hL : IsBaseChange F.ring L)
    (hmu : ∀ x y, L (d.mul x y) = b.mul (L x) (L y))
    (ha : ∀ m x, L (d.act m x) = b.act m (L x)) :
    Submodule.span F.ring (Set.range (shearValues b)) =
      Submodule.span F.ring (L.compLeft M '' Set.range (shearValues d)) := by
  let P := Submodule.span F.ring (L.compLeft M '' Set.range (shearValues d))
  have he (x y) : L.compLeft M (shearValues d (x,y)) = shearValues b (L x,L y) :=
    funext fun m => (hmu x _).trans (congrArg (b.mul (L x)) (ha m y))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change shearValues b (x,y) ∈ P
    refine hL.inductionOn x ?_ ?_ ?_
    · intro a
      refine hL.inductionOn y ?_ ?_ ?_
      · intro c
        exact Submodule.subset_span ⟨_,⟨(a,c),rfl⟩,he a c⟩
      · intro t z hz
        convert P.smul_mem t hz using 1
        ext m
        simp [shearValues]
      · intro z w hz hw
        convert P.add_mem hz hw using 1
        ext m
        simp [shearValues]
    · intro t z hz
      convert P.smul_mem t hz using 1
      ext m
      simp [shearValues]
    · intro z w hz hw
      convert P.add_mem hz hw using 1
      ext m
      simp [shearValues]
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨⟨x,y⟩,rfl⟩,rfl⟩
    exact Submodule.subset_span ⟨_,(he x y).symm⟩

omit [Group M] in
def shearOpen [Finite M] : TopologicalSpace.Opens (PrimeSpectrum D.ring) :=
  ⟨(Module.support D.ring ((M → D.E d.a) ⧸
    Submodule.span D.ring (Set.range (shearValues d))))ᶜ, Module.isClosed_support.isOpen_compl⟩

omit [Group M] in
theorem shearOpen_pull [Finite M] {a : Coeff r s T.left} {x : Values C Z M r s T}
    (hx : Raw e T a x) (t : D.overBase ⟶ T) (v : F.overBase ⟶ T)
    (f : F.V ⟶ D.V) (h : f ≫ D.p = F.p) (w : f ≫ t.left = v.left) :
    Submodule.span F.ring (Set.range (shearValues (x F v))) = ⊤ ↔
      ∀ q : PrimeSpectrum F.ring, PrimeSpectrum.comap f.appTop.hom q ∈ shearOpen (x D t) := by
  let := f.appTop.hom.toAlgebra
  obtain ⟨L,hL,_,hmu,_,ha⟩ := raw_transport hx t v f h w
  rw [shear_transport _ _ L hL hmu ha]
  exact universal_span (hL.finitePow M) _

end ShearLocus

section UniversalSplit
variable {A B X Y X' Y' : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
  [AddCommGroup X'] [Module A X'] [Module B X'] [IsScalarTower A B X']
  [AddCommGroup Y'] [Module A Y'] [Module B Y'] [IsScalarTower A B Y']
  {j : X →ₗ[A] X'} {l : Y →ₗ[A] Y'}

theorem retract_baseChange (hl : IsBaseChange B l)
    (i : X →ₗ[A] Y) (p : Y →ₗ[A] X) (ip : ∀ x, p (i x) = x)
    (i' : X' →ₗ[B] Y') (p' : Y' →ₗ[B] X') (ip' : ∀ x, p' (i' x) = x)
    (hi : ∀ x, i' (j x) = l (i x)) (hp : ∀ y, p' (l y) = j (p y)) :
    IsBaseChange B j := by
  apply IsBaseChange.of_lift_unique
  intro Q _ _ _ _ g
  let v := hl.lift (g.comp p)
  have hv (y) : v (l y) = g (p y) := hl.lift_eq _ _
  refine ⟨v.comp i',LinearMap.ext fun x => ?_,?_⟩
  · change v (i' (j x)) = g x
    rw [hi,hv,ip]
  · intro w hw
    have he : w.comp p' = v := by
      apply hl.algHom_ext
      intro y
      rw [LinearMap.comp_apply,hp,hv]
      exact DFunLike.congr_fun hw _
    apply LinearMap.ext
    intro x
    rw [← he,LinearMap.comp_apply,LinearMap.comp_apply,ip']

theorem projective_hom_baseChange [Module.Finite A X] [Module.Projective A X]
    (hj : IsBaseChange B j) (hl : IsBaseChange B l) :
    IsBaseChange B (hj.linearMapLeftRightHom l) := by
  obtain ⟨n,p,hp⟩ := Module.Finite.exists_fin' A X
  obtain ⟨i,hi⟩ := (Module.Projective.iff_split_of_projective p hp).mp inferInstance
  let u := (Algebra.linearMap A B).compLeft (Fin n)
  have hu : IsBaseChange B u := (IsBaseChange.linearMap A B).finitePow _
  let i' := hj.linearMapLeftRightHom u i
  let p' := hu.linearMapLeftRightHom j p
  have hpi (x) : p (i x) = x := DFunLike.congr_fun hi x
  have hpi' : p'.comp i' = LinearMap.id := by
    apply hj.algHom_ext
    intro x
    simp [p',i',hpi]
  refine retract_baseChange (hu.linearMapLeftRight hl)
    ((LinearMap.llcomp A _ _ Y).flip p) ((LinearMap.llcomp A _ _ Y).flip i) ?_
    ((LinearMap.llcomp B _ _ Y').flip p') ((LinearMap.llcomp B _ _ Y').flip i') ?_ ?_ ?_
  · intro g
    exact LinearMap.ext fun x => congrArg g (hpi x)
  · intro g
    exact LinearMap.ext fun x => congrArg g (show p' (i' x) = x from DFunLike.congr_fun hpi' x)
  · intro g
    apply hu.algHom_ext
    intro y
    change hj.linearMapLeftRightHom l g (p' (u y)) =
      hu.linearMapLeftRightHom l (g.comp p) (u y)
    simp [p']
  · intro g
    apply hj.algHom_ext
    intro x
    change hu.linearMapLeftRightHom l g (i' (j x)) =
      hj.linearMapLeftRightHom l (g.comp i) (j x)
    simp [i']


def HasRetraction (f : X →ₗ[A] Y) : Prop := ∃ p : Y →ₗ[A] X, ∀ x, p (f x) = x

abbrev precompose (f : X →ₗ[A] Y) : (Y →ₗ[A] X) →ₗ[A] (X →ₗ[A] X) :=
  (LinearMap.llcomp A X Y X).flip f

theorem retraction_iff (f : X →ₗ[A] Y) :
    HasRetraction f ↔ Submodule.span A (Set.range (precompose f)) = ⊤ := by
  change HasRetraction f ↔ Submodule.span A (↑(LinearMap.range (precompose f)) : Set (X →ₗ[A] X)) = ⊤
  rw [Submodule.span_eq, LinearMap.range_eq_top]
  constructor
  · rintro ⟨p,hp⟩ g
    exact ⟨g.comp p,LinearMap.ext fun x => congrArg g (hp x)⟩
  · intro h
    obtain ⟨p,hp⟩ := h LinearMap.id
    exact ⟨p,fun x => DFunLike.congr_fun hp x⟩

variable [Module.Finite A X] [Module.Projective A X]

theorem end_finite : Module.Finite A (X →ₗ[A] X) := by
  obtain ⟨n,p,hp⟩ := Module.Finite.exists_fin' A X
  obtain ⟨i,hi⟩ := (Module.Projective.iff_split_of_projective p hp).mp inferInstance
  apply Module.Finite.of_surjective ((LinearMap.llcomp A _ _ X).flip i)
  intro g
  exact ⟨g.comp p,LinearMap.ext fun x => congrArg g (show p (i x) = x from DFunLike.congr_fun hi x)⟩

def splitOpen (f : X →ₗ[A] Y) : TopologicalSpace.Opens (PrimeSpectrum A) := by
  have := end_finite (A := A) (X := X)
  exact ⟨(Module.support A ((X →ₗ[A] X) ⧸
    Submodule.span A (Set.range (precompose f))))ᶜ,Module.isClosed_support.isOpen_compl⟩

theorem splitOpen_pull [Module.Finite A Y] [Module.Projective A Y]
    (hj : IsBaseChange B j) (hl : IsBaseChange B l)
    (f : X →ₗ[A] Y) (g : X' →ₗ[B] Y') (hg : ∀ x, g (j x) = l (f x)) :
    HasRetraction g ↔ ∀ q : PrimeSpectrum B, PrimeSpectrum.comap (algebraMap A B) q ∈ splitOpen f := by
  have := end_finite (A := A) (X := X)
  let V := Submodule.span B (hj.linearMapLeftRightHom j '' Set.range (precompose f))
  have he (p : Y →ₗ[A] X) : hj.linearMapLeftRightHom j (precompose f p) =
      precompose g (hl.linearMapLeftRightHom j p) := by
    apply hj.algHom_ext
    intro x
    change hj.linearMapLeftRightHom j (p.comp f) (j x) = hl.linearMapLeftRightHom j p (g (j x))
    rw [hg]
    simp
  have eq : Submodule.span B (Set.range (precompose g)) = V := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨p,rfl⟩
      change precompose g p ∈ V
      refine (projective_hom_baseChange hl hj).inductionOn p ?_ ?_ ?_
      · intro a
        exact Submodule.subset_span ⟨_,⟨a,rfl⟩,he a⟩
      · intro b z hz
        rw [map_smul]
        exact V.smul_mem _ hz
      · intro z w hz hw
        rw [map_add]
        exact V.add_mem hz hw
    · apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
      exact Submodule.subset_span ⟨_,(he a).symm⟩
  rw [retraction_iff,eq]
  exact universal_span (projective_hom_baseChange hj hj) _


variable {W : Type u} [AddCommGroup W] [Module A W]

omit [Module.Finite A X] [Module.Projective A X] in
theorem splitPair_iff (f : X →ₗ[A] Y) (g : Y →ₗ[A] W) (hg : ∀ x, g (f x) = 0)
    (p : Y →ₗ[A] X) (hp : ∀ x, p (f x) = x) :
    SplitPair f g ↔ HasRetraction (p.prod g) := by
  constructor
  · rintro ⟨q,k,_,hk⟩
    let c := LinearMap.id - f.comp p
    refine ⟨f.coprod (c.comp k),fun y => ?_⟩
    have he := congrArg c (hk y)
    rw [map_add,show c (f (q y)) = 0 by
      change f (q y) - f (p (f (q y))) = 0
      rw [hp,sub_self],zero_add] at he
    change f (p y) + c (k (g y)) = y
    rw [he]
    exact add_sub_cancel _ _
  · rintro ⟨a,ha⟩
    refine ⟨p,a.comp (LinearMap.inr A X W),hp,fun y => ?_⟩
    have hf (x) : a (x,0) = f x := by
      have h : a (p (f x),g (f x)) = f x := ha _
      rwa [hg,hp] at h
    change f (p y) + a (0,g y) = y
    rw [← hf,← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact ha y


variable {W' : Type u} [AddCommGroup W'] [Module A W'] [Module B W'] [IsScalarTower A B W']
  {m : W →ₗ[A] W'}

theorem secondOpen_pull [Module.Finite A Y] [Module.Projective A Y]
    [Module.Finite A W] [Module.Projective A W]
    (hj : IsBaseChange B j) (hl : IsBaseChange B l) (hm : IsBaseChange B m)
    (f : X →ₗ[A] Y) (g : Y →ₗ[A] W) (p : Y →ₗ[A] X)
    (hg : ∀ x, g (f x) = 0) (hp : ∀ x, p (f x) = x)
    (f' : X' →ₗ[B] Y') (g' : Y' →ₗ[B] W')
    (hf' : ∀ x, f' (j x) = l (f x)) (hg' : ∀ y, g' (l y) = m (g y)) :
    SplitPair f' g' ↔ ∀ q : PrimeSpectrum B,
      PrimeSpectrum.comap (algebraMap A B) q ∈ splitOpen (p.prod g) := by
  let p' := hl.linearMapLeftRightHom j p
  have hg0 : g'.comp f' = 0 := by
    apply hj.algHom_ext
    intro x
    simp [hf',hg',hg]
  have hp0 : p'.comp f' = LinearMap.id := by
    apply hj.algHom_ext
    intro x
    simp [p',hf',hp]
  rw [splitPair_iff f' g' (fun x => DFunLike.congr_fun hg0 x) p'
    (fun x => DFunLike.congr_fun hp0 x)]
  apply splitOpen_pull hl (IsBaseChange.prodMap j m hj hm)
  intro y
  simp [p',hg']

end UniversalSplit
section MultiSpaces
open GeoVolumeTwo.EtaParamChartMaps (System Test Lift post Multi Curried MultiComparison)
open Specs.GeoVolumeTwo.EtaHomParam (Maps specialize)
variable [IsNoetherianRing R] [IsLocalRing R]
  {I : Type u} [Finite I] (E : System C Y) (L : I → List (System C Y))

omit [IsLocalRing R] in
theorem noetherian_of_ft (h : FT Y.hom) : AlgebraicGeometry.IsNoetherian Y.left := by
  obtain ⟨_,_⟩ := h
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  exact { __ := LocallyOfFiniteType.isLocallyNoetherian Y.hom }

omit [Finite I] in
theorem multiBundles (h : FT Y.hom) :
    ∃ F G : I → EtaParamChartMaps.Bundle Y,
      ∀ i, MultiComparison E (L i) (F i) (G i) := by
  obtain ⟨b,_,hb⟩ := EtaParamChartMaps.comparison C Y h.1 h.2
  choose X hx using fun i => hb (L i)
  exact ⟨X,fun _ => b E,fun i => hx i E⟩

theorem multiSpace (h : FT Y.hom) :
    ∃ H : Over Y.left, IsAffineHom H.hom ∧ FT H.hom ∧
      ∃ w : ∀ i, Multi E (L i) H, ∀ (B : Over Y.left) (v : ∀ i, Multi E (L i) B),
        ∃! g : B ⟶ H, ∀ i (D : Test C Y) (l : Lift D B), (w i).val D (post g l) = (v i).val D l := by
  classical
  have := noetherian_of_ft h
  let := Fintype.ofFinite I
  obtain ⟨F,G,hFG⟩ := multiBundles E L h
  unfold MultiComparison at hFG
  choose φ hφ using hFG
  obtain ⟨H,ha,hf,a,hu⟩ := simultaneous (fun i => (F i).val) (fun i => (G i).val)
    (fun i => (F i).property) (fun i => (G i).property) Finset.univ
  refine ⟨H,ha,hf,fun i => φ i H (a i),fun B v => ?_⟩
  obtain ⟨g,hg,hg'⟩ := hu B (fun i => (φ i B).symm (v i))
  refine ⟨g,fun i D l => ?_,fun k hk => hg' k ?_⟩
  · rw [← hφ,hg i (Finset.mem_univ _),Equiv.apply_symm_apply]
  · intro i _
    apply (φ i B).injective
    rw [Equiv.apply_symm_apply]
    have he : (φ i B (specialize k (a i))).val = (v i).val := by
      funext D l
      rw [hφ]
      exact hk i D l
    exact multi_ext he
where
  multi_ext {B : Over Y.left} {i} {x y : Multi E (L i) B} (h : x.val = y.val) : x = y := by
    cases x; cases y; congr

theorem multiClosed (h : FT Y.hom) (H : Over Y.left) (b c : ∀ i, Multi E (L i) H) :
    ∃ (B : Over Y.left) (j : B ⟶ H), IsClosedImmersion j.left ∧
      ∀ (T : Over Y.left) (g : T ⟶ H), (∃ k : T ⟶ B, k ≫ j = g) ↔
        ∀ (D : Test C Y) (l : Lift D T) i, (b i).val D (post g l) = (c i).val D (post g l) := by
  classical
  have := noetherian_of_ft h
  obtain ⟨F,G,hFG⟩ := multiBundles E L h
  unfold MultiComparison at hFG
  choose φ hφ using hFG
  obtain ⟨B,j,hj,hj'⟩ := simultaneous_closed (fun i => (F i).val) (fun i => (G i).val)
    (fun i => (F i).property) (fun i => (G i).property) H
    (fun i => (φ i H).symm (b i)) (fun i => (φ i H).symm (c i))
  refine ⟨B,j,hj,fun T g => ?_⟩
  rw [hj']
  constructor
  · intro h D l i
    have he := congrArg (fun x => (φ i T x).val D l) (h i)
    simpa only [hφ,Equiv.apply_symm_apply] using he
  · intro h i
    apply (φ i T).injective
    apply multi_ext
    funext D l
    rw [hφ,hφ,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact h D l i
where
  multi_ext {B : Over Y.left} {i} {x y : Multi E (L i) B} (h : x.val = y.val) : x = y := by
    cases x; cases y; congr

end MultiSpaces
section Systems
open EtaParamChartMaps (Test System)
abbrev probe (D : Test C Y) : Probe C := ⟨D.V,D.affine,D.p,D.i,D.inside⟩

variable {E D G : Test C Y}
private abbrev bundleObj (a : Coeff r s Y.left) (D : Test C Y) :=
  (probe D).E (coeffPull D.t a)

private theorem bundleChange (a : Coeff r s Y.left) (e : ℤ) (f : EtaParamChartMaps.Arrow E D) :
    letI := f.f.appTop.hom.toAlgebra
    letI : Module D.ring (bundleObj a E) := Module.compHom _ f.f.appTop.hom
    letI : IsScalarTower D.ring E.ring (bundleObj a E) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    ∃ L : bundleObj a D →ₗ[D.ring] bundleObj a E, IsBaseChange E.ring L ∧
      ∃ u : E.ringˣ, (u : E.ring) = (probe E).coord D.i ∧
        ∀ v : Fin r → D.ring, L (Submodule.Quotient.mk v) =
          Submodule.Quotient.mk (fun j => (↑(u ^ e) : E.ring) * f.f.appTop (v j)) := by
  have he : coeffPull f.f (coeffPull D.t a) = coeffPull E.t a := by
    rw [← coeff_comp,f.t]
  obtain ⟨u,L,hu,hL,hl⟩ :=
    probe_baseChange (D := probe D) (F := probe E) f.f f.p he e
  exact ⟨L,hL,u,hu,hl⟩

private theorem bundleId (a : Coeff r s Y.left) (e : ℤ) (D : Test C Y)
    (x : bundleObj a D) :
    (bundleChange a e (EtaParamChartMaps.Arrow.id D)).choose x = x := by
  obtain ⟨v,rfl⟩ := ((probe D).rel (coeffPull D.t a)).range.mkQ_surjective x
  obtain ⟨u,hu,hv⟩ := (bundleChange a e (EtaParamChartMaps.Arrow.id D)).choose_spec.2
  have hu1 : u = 1 := by
    apply Units.ext
    rw [hu]
    change D.p.appLE _ ⊤ D.inside (C.coord D.i D.i) = 1
    rw [C.self,map_one]
  refine (hv v).trans ?_
  rw [hu1, one_zpow]
  apply congrArg (Submodule.Quotient.mk (p := ((probe D).rel (coeffPull D.t a)).range))
  funext j
  change (1 : D.ring) * (𝟙 D.V : D.V ⟶ D.V).appTop (v j) = v j
  rw [one_mul,Scheme.Hom.id_appTop]
  rfl

private theorem bundleComp (a : Coeff r s Y.left) (e : ℤ)
    (g : EtaParamChartMaps.Arrow G E) (f : EtaParamChartMaps.Arrow E D)
    (x : bundleObj a D) :
    (bundleChange a e (g.comp f)).choose x =
      (bundleChange a e g).choose ((bundleChange a e f).choose x) := by
  obtain ⟨v,rfl⟩ := ((probe D).rel (coeffPull D.t a)).range.mkQ_surjective x
  obtain ⟨u,hu,hl⟩ := (bundleChange a e f).choose_spec.2
  obtain ⟨w,hw,hk⟩ := (bundleChange a e g).choose_spec.2
  obtain ⟨z,hz,hn⟩ := (bundleChange a e (g.comp f)).choose_spec.2
  have hz' : z = w * Units.map g.f.appTop.hom.toMonoidHom u := by
    apply Units.ext
    change (z : G.ring) = (w : G.ring) * g.f.appTop (u : E.ring)
    rw [hu,hw,hz]
    exact (overlapCoord (D := probe E) (F := probe G) g.f g.p).2 D.i
  refine (hn v).trans ?_
  rw [Submodule.mkQ_apply,hl v,hk]
  apply congrArg (Submodule.Quotient.mk (p := ((probe G).rel (coeffPull G.t a)).range))
  funext j
  rw [hz',mul_zpow,← map_zpow,Units.val_mul,map_mul,mul_assoc]
  change _ * (_ * (g.f ≫ f.f).appTop (v j)) = _
  rw [Scheme.Hom.comp_appTop]
  rfl

def bundleSystem {a : Coeff r s Y.left} (hr : Rank C Y a) (e : ℤ) : System C Y where
  obj D := ModuleCat.of D.ring (bundleObj a D)
  finite D := inferInstanceAs (Module.Finite D.ring (bundleObj a D))
  proj D := (probeBundle (hr (probe D) (Over.homMk D.t D.w.symm))).2
  tr f := (bundleChange a e f).choose
  bc f := (bundleChange a e f).choose_spec.1
  identity D x := bundleId a e D x
  compose g f x := bundleComp a e g f x

theorem bundle_tr {a : Coeff r s Y.left} (hr : Rank C Y a) (e : ℤ)
    {E D : Test C Y} (f : EtaParamChartMaps.Arrow E D) :
    ∃ u : E.ringˣ, (u : E.ring) = (probe E).coord D.i ∧
      ∀ v : Fin r → D.ring, (bundleSystem hr e).tr f (Submodule.Quotient.mk v) =
        Submodule.Quotient.mk (fun j => (↑(u ^ e) : E.ring) * f.f.appTop (v j)) :=
  (bundleChange a e f).choose_spec.2

open Specs.GeoVolumeTwo.EtaParamFiniteScalars (induced)
private abbrev scalarObj (Z : Over (P R).left) (D : Test C Y) : ModuleCat.{u} D.ring :=
  letI := chartAlgebra (probe D) Z
  ModuleCat.of D.ring ((probe D).alg Z)

private theorem scalarChange (Z : Over (P R).left) [IsFinite Z.hom]
    (f : EtaParamChartMaps.Arrow E D) :
    letI := f.f.appTop.hom.toAlgebra
    letI := chartAlgebra (probe D) Z
    letI := chartAlgebra (probe E) Z
    letI : Module D.ring ((probe E).alg Z) := Module.compHom _ f.f.appTop.hom
    letI : IsScalarTower D.ring E.ring ((probe E).alg Z) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    ∃ L : (probe D).alg Z →ₗ[D.ring] (probe E).alg Z, IsBaseChange E.ring L ∧
      ∀ x, L x = (induced Z.hom D.p E.p f.f f.p).appTop x := by
  have := D.affine
  have := E.affine
  obtain ⟨L,h,hL⟩ := EtaParamFiniteScalars.baseChange Z.hom D.p E.p f.f f.p
  exact ⟨L,hL,h⟩

def scalarSystem (C : Charts R) (Y : Over (Spec R)) (Z : Over (P R).left)
    [IsFinite Z.hom] [Flat Z.hom] [LocallyOfFinitePresentation Z.hom] : System C Y where
  obj D := scalarObj Z D
  finite D := by
    have := D.affine
    exact (EtaParamFiniteScalars.finiteProjective Z.hom D.p).1
  proj D := by
    have := D.affine
    exact (EtaParamFiniteScalars.finiteProjective Z.hom D.p).2
  tr f := (scalarChange Z f).choose
  bc f := (scalarChange Z f).choose_spec.1
  identity D x := by
    refine ((scalarChange Z (EtaParamChartMaps.Arrow.id D)).choose_spec.2 x).trans ?_
    exact ConcreteCategory.congr_hom (EtaParamFiniteScalars.identity Z.hom D.p _) x
  compose {G E D} g f x := by
    rw [(scalarChange Z (g.comp f)).choose_spec.2, (scalarChange Z g).choose_spec.2,
      (scalarChange Z f).choose_spec.2]
    exact ConcreteCategory.congr_hom
      (EtaParamFiniteScalars.composition Z.hom D.p E.p G.p f.f g.f f.p g.p (g.comp f).p) x

theorem scalar_tr (Z : Over (P R).left) [IsFinite Z.hom] [Flat Z.hom]
    [LocallyOfFinitePresentation Z.hom] {E D : Test C Y} (f : EtaParamChartMaps.Arrow E D)
    (x : (probe D).alg Z) : (scalarSystem C Y Z).tr f x =
      (induced Z.hom D.p E.p f.f f.p).appTop x :=
  (scalarChange Z f).choose_spec.2 x

end Systems

section Packages
open GeoVolumeTwo.EtaParamChartMaps (System Test Lift post Multi Curried Compatible)
variable [IsFinite Z.hom] [Flat Z.hom] [LocallyOfFinitePresentation Z.hom]
  {a : Coeff r s Y.left} (hr : Rank C Y a) (e : ℤ)

abbrev OpIndex (M : Type u) := Option (Option (Option M))

def sources (E A : System C Y) : OpIndex M → List (System C Y)
  | none => [E,E]
  | some none => []
  | some (some none) => [A]
  | some (some (some _)) => [E]

abbrev Inputs (Z : Over (P R).left) [IsFinite Z.hom] [Flat Z.hom]
    [LocallyOfFinitePresentation Z.hom] (M : Type u) (D : Test C Y) :=
  ∀ i : OpIndex M, Curried (bundleSystem hr e) D
    (sources (bundleSystem hr e) (scalarSystem C Y Z) i)

abbrev Operations (Z : Over (P R).left) [IsFinite Z.hom] [Flat Z.hom]
    [LocallyOfFinitePresentation Z.hom] (M : Type u) (H : Over Y.left) :=
  ∀ i : OpIndex M, Multi (bundleSystem hr e)
    (sources (bundleSystem hr e) (scalarSystem C Y Z) i) H

variable {hr e} {D F : Test C Y}

def pack (x : Inputs hr e Z M D) : Data Z M r s (probe D) where
  a := coeffPull D.t a
  mul := x none
  one := x (some none)
  str := (show (scalarSystem C Y Z).obj D →ₗ[D.ring] (bundleSystem hr e).obj D from
    x (some (some none))).toAddMonoidHom
  linear := map_smul (show (scalarSystem C Y Z).obj D →ₗ[D.ring] (bundleSystem hr e).obj D
    from x (some (some none)))
  act m := x (some (some (some m)))

omit [Group M] in
theorem pack_injective : Function.Injective (pack (Z := Z) (M := M) (D := D) (hr := hr) (e := e)) := by
  intro x y h
  obtain ⟨_,hmu,ho,hs,ha⟩ := Data.mk.inj h
  funext i
  rcases i with _|(_|(_|m))
  · exact eq_of_heq hmu
  · exact eq_of_heq ho
  · apply LinearMap.ext
    intro c
    exact DFunLike.congr_fun (eq_of_heq hs) c
  · exact congrFun (eq_of_heq ha) m

omit [Group M] in
theorem pack_exists (hr : Rank C Y a) (e : ℤ) (d : Data Z M r s (probe D))
    (hd : d.a = coeffPull D.t a) : ∃ x : Inputs hr e Z M D, pack x = d := by
  cases d with
  | mk b mu one str h act =>
    change b = _ at hd
    subst b
    let S : (scalarSystem C Y Z).obj D →ₗ[D.ring] (bundleSystem hr e).obj D :=
      { str with map_smul' := h }
    let x : Inputs hr e Z M D
      | none => mu
      | some none => one
      | some (some none) => S
      | some (some (some m)) => act m
    exact ⟨x,rfl⟩

omit [Group M] in
theorem compatible_pack (x : Inputs hr e Z M D) (y : Inputs hr e Z M F)
    (f : EtaParamChartMaps.Arrow F D) :
    (pack x).Compatible e (pack y) f.f f.p ↔
      ∀ i, Compatible (bundleSystem hr e) f (sources (bundleSystem hr e) (scalarSystem C Y Z) i)
        (x i) (y i) := by
  let L := ((bundleSystem hr e).tr f).toAddMonoidHom
  obtain ⟨u,hu,hl⟩ := bundle_tr hr e f
  constructor
  · rintro ⟨u',L',hu',hl',h⟩
    have he : L = L' := transport_unique (D := probe D) (F := probe F)
      (a := coeffPull D.t a) (b := coeffPull F.t a) f.f e hu hu' hl hl'
    rw [← he] at h
    intro i
    rcases i with _|(_|(_|m))
    · exact h.2.1
    · exact h.1
    · intro c
      rw [scalar_tr]
      exact h.2.2.1 c
    · exact h.2.2.2 m
  · intro h
    refine ⟨u,L,hu,hl,h (some none),h none,?_,fun m => h (some (some (some m)))⟩
    intro c
    have hc := h (some (some none)) c
    rw [scalar_tr] at hc
    exact hc

end Packages

section Operations
open GeoVolumeTwo.EtaParamChartMaps (System Test Lift post Multi Curried Compatible)
variable [IsFinite Z.hom] [Flat Z.hom] [LocallyOfFinitePresentation Z.hom]
  {a : Coeff r s Y.left} {hr : Rank C Y a} {H : Over Y.left}

abbrev via (H : Over Y.left) : Over (Spec R) := (Over.map Y.hom).obj H

abbrev viaHom (H : Over Y.left) : via H ⟶ Y := Over.homMk H.hom rfl

abbrev above (f : T ⟶ Y) : Over Y.left := Over.mk f.left

def lower {f : T ⟶ Y} (g : above f ⟶ H) : T ⟶ via H :=
  Over.homMk g.left (by
    change g.left ≫ H.hom ≫ Y.hom = _
    rw [← Category.assoc,Over.w]
    exact Over.w f)

def liftOver {f : T ⟶ Y} (k : T ⟶ via H) (hk : k ≫ viaHom H = f) : above f ⟶ H :=
  Over.homMk k.left (congrArg (fun q : T ⟶ Y => q.left) hk)

abbrev testAt (D : Probe C) (t : D.overBase ⟶ T) (f : T ⟶ Y) : Test C Y :=
  ⟨D.V,D.affine,D.p,D.i,D.inside,t.left ≫ f.left,(Over.w (t ≫ f)).symm⟩

abbrev atLift (D : Probe C) (t : D.overBase ⟶ T) (f : T ⟶ Y) : Lift (testAt D t f) (above f) :=
  ⟨t.left,rfl⟩

def fromLift (f : T ⟶ Y) (D : Test C Y) (l : Lift D (above f)) : (probe D).overBase ⟶ T :=
  Over.homMk l.val (by
    have hl : l.val ≫ f.left = D.t := l.property
    change l.val ≫ T.hom = D.p ≫ _
    rw [← Over.w f,← Category.assoc,hl,D.w])

abbrev evalOps (w : Operations hr e Z M H) (D : Test C Y) (l : Lift D H) :
    Inputs hr e Z M D := fun i => (w i).val D l

def values (w : Operations hr e Z M H) : Values C Z M r s (via H) :=
  fun D t => pack (evalOps w (testAt D t (viaHom H)) ⟨t.left,rfl⟩)

omit [Group M] in
theorem values_raw (w : Operations hr e Z M H) :
    Raw e (via H) (coeffPull H.hom a) (values w) := by
  constructor
  · intro D t
    exact coeff_comp t.left H.hom a
  · intro D F t v f h h'
    let j : EtaParamChartMaps.Arrow (testAt F v (viaHom H)) (testAt D t (viaHom H)) :=
      ⟨f,h,by change f ≫ t.left ≫ H.hom = v.left ≫ H.hom; rw [← Category.assoc,h']⟩
    exact (compatible_pack _ _ j).mpr fun i => (w i).compat j ⟨t.left,rfl⟩ ⟨v.left,rfl⟩ h'

omit [Group M] in
theorem eval_eq (w : Operations hr e Z M H) (D : Test C Y) (l : Lift D H)
    (t : (probe D).overBase ⟶ via H) (ht : t.left = l.val) :
    values w (probe D) t = pack (evalOps w D l) := by
  rcases D with ⟨V,hV,p,i,hi,u,hu⟩
  obtain ⟨k,hk⟩ := l
  change V ⟶ H.left at k
  change (⟨V,hV,p,i,hi⟩ : Probe C).overBase ⟶ via H at t
  change k ≫ H.hom = u at hk
  subst u
  change t.left = k at ht
  subst k
  rfl

omit [Group M] in
theorem values_eval (w : Operations hr e Z M H) {f : T ⟶ Y} (g : above f ⟶ H)
    (D : Test C Y) (l : Lift D (above f)) :
    restrict (values w) (lower g) (probe D) (fromLift f D l) =
      pack (evalOps w D (post g l)) :=
  eval_eq w D (post g l) _ rfl

omit [Group M] in
theorem operations_of_raw (f : T ⟶ Y) (hr : Rank C Y a)
    {d : Values C Z M r s T} (hd : Raw e T (coeffPull f.left a) d) :
    ∃ v : Operations hr e Z M (above f), ∀ (D : Test C Y) (l : Lift D (above f)),
      pack (evalOps v D l) = d (probe D) (fromLift f D l) := by
  have ex (D : Test C Y) (l : Lift D (above f)) :
      ∃ x : Inputs hr e Z M D, pack x = d (probe D) (fromLift f D l) := by
    apply pack_exists hr e
    rw [hd.1, ← coeff_comp]
    exact congrArg (fun t => coeffPull t a) l.property
  choose x hx using ex
  refine ⟨fun i => ⟨fun D l => x D l i,?_⟩,hx⟩
  intro F D j l k h
  apply (compatible_pack (x D l) (x F k) j).mp _ i
  rw [hx,hx]
  exact hd.2 _ _ _ _ _ _ h

end Operations
section LawFamilies
open GeoVolumeTwo.EtaParamChartMaps
variable {R : CommRingCat.{u}} {C : EtaParamChartMaps.Charts R} {Y : Over (Spec R)}
  {E A B : System C Y} {T : Over Y.left} {M : Type u} [Group M]

abbrev multi0 (one : Multi E [] T) (D : Test C Y) (l : Lift D T) : E.obj D :=
  one.val D l

abbrev multi1 (f : Multi E [A] T) (D : Test C Y) (l : Lift D T) :
    A.obj D →ₗ[D.ring] E.obj D :=
  f.val D l

abbrev multi2 (m : Multi E [A,B] T) (D : Test C Y) (l : Lift D T) :
    A.obj D →ₗ[D.ring] B.obj D →ₗ[D.ring] E.obj D :=
  m.val D l

private abbrev multi3 (m : Multi E [E,E,E] T) (D : Test C Y) (l : Lift D T) :
    E.obj D →ₗ[D.ring] E.obj D →ₗ[D.ring] E.obj D →ₗ[D.ring] E.obj D :=
  m.val D l

section
variable {D F : Test C Y} (a : EtaParamChartMaps.Arrow F D) (l : Lift D T) (k : Lift F T)
  (h : a.f ≫ l.val = k.val)

include h in
theorem multi0_tr (one : Multi E [] T) :
    E.tr a (multi0 one D l) = multi0 one F k :=
  one.compat a l k h

include h in
theorem multi1_tr (f : Multi E [A] T) (x : A.obj D) :
    E.tr a (multi1 f D l x) = multi1 f F k (A.tr a x) :=
  f.compat a l k h x

include h in
theorem multi2_tr (m : Multi E [A,B] T) (x : A.obj D) (y : B.obj D) :
    E.tr a (multi2 m D l x y) = multi2 m F k (A.tr a x) (B.tr a y) :=
  m.compat a l k h x y
end

private def lawId (E : System C Y) (T : Over Y.left) : Multi E [E] T where
  val D _ := (LinearMap.id : E.obj D →ₗ[D.ring] E.obj D)
  compat _ _ _ _ := fun _ => rfl

private def lawFlip (m : Multi E [E,E] T) : Multi E [E,E] T where
  val D l := (multi2 m D l).flip
  compat a l k h := fun x y => multi2_tr a l k h m y x

private def lawSubstitute (m : Multi E [E,E] T) (f : Multi E [A] T) :
    Multi E [A,A] T where
  val D l := (multi2 m D l).compl₁₂ (multi1 f D l) (multi1 f D l)
  compat {F D} a l k h := by
    intro x y
    change E.tr a (multi2 m D l (multi1 f D l x) (multi1 f D l y)) =
      multi2 m F k (multi1 f F k (A.tr a x)) (multi1 f F k (A.tr a y))
    rw [multi2_tr a l k h, multi1_tr a l k h, multi1_tr a l k h]

private def lawPost (m : Multi A [A,A] T) (f : Multi E [A] T) :
    Multi E [A,A] T where
  val D l := (multi2 m D l).compr₂ (multi1 f D l)
  compat {F D} a l k h := by
    intro x y
    change E.tr a (multi1 f D l (multi2 m D l x y)) =
      multi1 f F k (multi2 m F k (A.tr a x) (A.tr a y))
    rw [multi1_tr a l k h, multi2_tr a l k h]

private def lawComp (g : Multi E [B] T) (f : Multi B [A] T) : Multi E [A] T where
  val D l := (multi1 g D l).comp (multi1 f D l)
  compat {F D} a l k h := by
    intro x
    change E.tr a (multi1 g D l (multi1 f D l x)) = multi1 g F k (multi1 f F k (A.tr a x))
    rw [multi1_tr a l k h, multi1_tr a l k h]

private def lawEval (f : Multi E [A] T) (o : Multi A [] T) : Multi E [] T where
  val D l := multi1 f D l (multi0 o D l)
  compat {F D} a l k h := by
    change E.tr a (multi1 f D l (multi0 o D l)) = multi1 f F k (multi0 o F k)
    rw [multi1_tr a l k h, multi0_tr a l k h]

private def lawLeft (m : Multi E [E,E] T) (o : Multi E [] T) : Multi E [E] T where
  val D l := multi2 m D l (multi0 o D l)
  compat {F D} a l k h := by
    intro x
    change E.tr a (multi2 m D l (multi0 o D l) x) = multi2 m F k (multi0 o F k) (E.tr a x)
    rw [multi2_tr a l k h, multi0_tr a l k h]

private def lawAssocL (m : Multi E [E,E] T) : Multi E [E,E,E] T where
  val D l := (multi2 m D l).compr₂ (multi2 m D l)
  compat {F D} a l k h := by
    intro x y z
    change E.tr a (multi2 m D l (multi2 m D l x y) z) =
      multi2 m F k (multi2 m F k (E.tr a x) (E.tr a y)) (E.tr a z)
    rw [multi2_tr a l k h, multi2_tr a l k h]

private def rightAssociated {K X : Type u} [CommRing K] [AddCommGroup X] [Module K X]
    (m : X →ₗ[K] X →ₗ[K] X) : X →ₗ[K] X →ₗ[K] X →ₗ[K] X :=
  ((LinearMap.llcomp K X (X →ₗ[K] X) (X →ₗ[K] X)).flip m).comp
    ((LinearMap.llcomp K X X X).comp m)

private def lawAssocR (m : Multi E [E,E] T) : Multi E [E,E,E] T where
  val D l := rightAssociated (multi2 m D l)
  compat {F D} a l k h := by
    intro x y z
    change E.tr a (multi2 m D l x (multi2 m D l y z)) =
      multi2 m F k (E.tr a x) (multi2 m F k (E.tr a y) (E.tr a z))
    rw [multi2_tr a l k h, multi2_tr a l k h]

private def LawFamily (E : System C Y) (T : Over Y.left)
    (P : ∀ D : Test C Y, Lift D T → Prop) : Prop :=
  ∃ (I : Type u) (_ : Finite I) (L : I → List (System C Y)) (b c : ∀ i, Multi E (L i) T),
    ∀ D (l : Lift D T), (∀ i, (b i).val D l = (c i).val D l) ↔ P D l

private theorem lawFamily_one {L : List (System C Y)} (b c : Multi E L T) :
    LawFamily E T (fun D l => b.val D l = c.val D l) :=
  ⟨PUnit, inferInstance, fun _ => L, fun _ => b, fun _ => c,
    fun _ _ => ⟨fun h => h PUnit.unit,fun h _ => h⟩⟩

private theorem lawFamily_unary (b c : Multi E [A] T) :
    LawFamily E T (fun D l => ∀ x, multi1 b D l x = multi1 c D l x) := by
  simp_rw [← LinearMap.ext_iff]
  exact lawFamily_one b c

private theorem lawFamily_binary (b c : Multi E [A,B] T) :
    LawFamily E T (fun D l => ∀ x y, multi2 b D l x y = multi2 c D l x y) := by
  simp_rw [← LinearMap.ext_iff]
  exact lawFamily_one b c

private theorem lawFamily_ternary (b c : Multi E [E,E,E] T) :
    LawFamily E T (fun D l => ∀ x y z, multi3 b D l x y z = multi3 c D l x y z) := by
  simp_rw [← LinearMap.ext_iff]
  exact lawFamily_one b c

private theorem lawFamily_and {P Q : ∀ D : Test C Y, Lift D T → Prop}
    (hp : LawFamily E T P) (hq : LawFamily E T Q) :
    LawFamily E T (fun D l => P D l ∧ Q D l) := by
  obtain ⟨I,hi,L,b,c,h⟩ := hp
  obtain ⟨J,hj,K,x,y,g⟩ := hq
  refine ⟨I ⊕ J, inferInstance, Sum.elim L K,
    Sum.rec (fun i => b i) (fun j => x j), Sum.rec (fun i => c i) (fun j => y j), ?_⟩
  intro D l
  change _ ↔ P D l ∧ Q D l
  rw [← h D l, ← g D l]
  constructor
  · exact fun u => ⟨fun i => u (.inl i),fun j => u (.inr j)⟩
  · rintro ⟨u,v⟩ (i|j)
    · exact u i
    · exact v j

private theorem lawFamily_forall {J : Type u} [Finite J]
    {P : J → ∀ D : Test C Y, Lift D T → Prop}
    (hp : ∀ j, LawFamily E T (P j)) :
    LawFamily E T (fun D l => ∀ j, P j D l) := by
  classical
  unfold LawFamily at hp
  choose I hi L b c h using hp
  refine ⟨Σ j, I j, inferInstance, fun i => L i.1 i.2,
    fun i => b i.1 i.2, fun i => c i.1 i.2, ?_⟩
  intro D l
  exact ⟨fun u j => (h j D l).mp fun i => u ⟨j,i⟩,
    fun u i => (h i.1 D l).mpr (u i.1) i.2⟩

/-- The nine algebra and action axioms are a finite system of equalities of
multilinear morphisms. No axioms are imposed on the inputs. -/
theorem lawFamilies [Finite M] (mul : Multi E [E,E] T) (one : Multi E [] T)
    (str : Multi E [A] T) (act : M → Multi E [E] T)
    (o : Multi A [] T) (m : Multi A [A,A] T) :
    ∃ (I : Type u) (_ : Finite I) (L : I → List (System C Y)) (b c : ∀ i, Multi E (L i) T),
      ∀ D (l : Lift D T), (∀ i, (b i).val D l = (c i).val D l) ↔
        (∀ x y, multi2 mul D l x y = multi2 mul D l y x) ∧
        (∀ x y z, multi2 mul D l (multi2 mul D l x y) z =
          multi2 mul D l x (multi2 mul D l y z)) ∧
        (∀ x, multi2 mul D l (multi0 one D l) x = x) ∧
        multi1 str D l (multi0 o D l) = multi0 one D l ∧
        (∀ x y, multi1 str D l (multi2 m D l x y) =
          multi2 mul D l (multi1 str D l x) (multi1 str D l y)) ∧
        (∀ n c, multi1 (act n) D l (multi1 str D l c) = multi1 str D l c) ∧
        (∀ n x y, multi1 (act n) D l (multi2 mul D l x y) =
          multi2 mul D l (multi1 (act n) D l x) (multi1 (act n) D l y)) ∧
        (∀ x, multi1 (act 1) D l x = x) ∧
        ∀ n p x, multi1 (act (n*p)) D l x = multi1 (act n) D l (multi1 (act p) D l x) := by
  refine lawFamily_and (lawFamily_binary mul (lawFlip mul)) ?_
  refine lawFamily_and (lawFamily_ternary (lawAssocL mul) (lawAssocR mul)) ?_
  refine lawFamily_and (lawFamily_unary (lawLeft mul one) (lawId E T)) ?_
  refine lawFamily_and (lawFamily_one (lawEval str o) one) ?_
  refine lawFamily_and (lawFamily_binary (lawPost m str) (lawSubstitute mul str)) ?_
  refine lawFamily_and (lawFamily_forall (J := M) fun n =>
    lawFamily_unary (lawComp (act n) str) str) ?_
  refine lawFamily_and (lawFamily_forall (J := M) fun n =>
    lawFamily_binary (lawPost mul (act n)) (lawSubstitute mul (act n))) ?_
  refine lawFamily_and (lawFamily_unary (act 1) (lawId E T)) ?_
  exact lawFamily_forall (J := M) fun n => lawFamily_forall (J := M) fun p =>
    lawFamily_unary (act (n*p)) (lawComp (act n) (act p))

end LawFamilies

section RawSpace
open GeoVolumeTwo.EtaParamChartMaps (System Test Lift post Multi Curried Compatible)
variable [IsFinite Z.hom] [Flat Z.hom] [LocallyOfFinitePresentation Z.hom]
  {a : Coeff r s Y.left} {hr : Rank C Y a} {H : Over Y.left}

def Represents (w : Operations hr e Z M H) : Prop :=
  ∀ (T : Over Y.left) (v : Operations hr e Z M T),
    ∃! g : T ⟶ H, ∀ i (D : Test C Y) (l : Lift D T), (w i).val D (post g l) = (v i).val D l

omit [Group M] in
theorem raw_space (w : Operations hr e Z M H) (hw : Represents w)
    (f : T ⟶ Y) (d : Values C Z M r s T) :
    Raw e T (coeffPull f.left a) d ↔
      ∃! g : T ⟶ via H, g ≫ viaHom H = f ∧ restrict (values w) g = d := by
  constructor
  · intro hd
    obtain ⟨v,hv⟩ := operations_of_raw f hr hd
    obtain ⟨g,hg,huniq⟩ := hw (above f) v
    refine ⟨lower g,⟨Over.OverMorphism.ext (Over.w g),?_⟩,?_⟩
    · funext D t
      let U := testAt D t f
      let l := atLift D t f
      have h : evalOps w U (post g l) = evalOps v U l := funext fun i => hg i U l
      have he := values_eval w g U l
      rw [h,hv] at he
      exact he
    · rintro k ⟨hk,rfl⟩
      let b := liftOver k hk
      have he : b = g := by
        apply huniq
        intro i D l
        have h := values_eval w b D l
        have hb : lower b = k := Over.OverMorphism.ext rfl
        rw [hb] at h
        exact congrFun (pack_injective (h.symm.trans (hv D l).symm)) i
      exact Over.OverMorphism.ext (congrArg (fun x : above f ⟶ H => x.left) he)
  · rintro ⟨g,⟨rfl,rfl⟩,_⟩
    change Raw e T (coeffPull (g.left ≫ H.hom) a) _
    rw [coeff_comp]
    exact raw_pull (values_raw w) g

theorem factors_iff_above {B : Over Y.left} (j : B ⟶ H) (g : T ⟶ via H) :
    Factors g ((Over.map Y.hom).map j) ↔
      ∃ k : above (g ≫ viaHom H) ⟶ B, k ≫ j = liftOver g rfl := by
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨Over.homMk v.left ?_,Over.OverMorphism.ext rfl⟩
    change v.left ≫ B.hom = (v.left ≫ j.left) ≫ H.hom
    rw [Category.assoc,Over.w]
  · rintro ⟨v,hv⟩
    exact ⟨lower v,Over.OverMorphism.ext (congrArg (fun x => x.left) hv)⟩

def scalarOne (C : Charts R) (H : Over Y.left) (Z : Over (P R).left)
    [IsFinite Z.hom] [Flat Z.hom] [LocallyOfFinitePresentation Z.hom] :
    Multi (scalarSystem C Y Z) [] H where
  val D _ := (1 : (probe D).alg Z)
  compat {F D} j l k h := by
    rw [EtaParamChartMaps.Compatible,scalar_tr]
    exact map_one (Specs.GeoVolumeTwo.EtaParamFiniteScalars.induced Z.hom D.p F.p j.f j.p).appTop.hom

def scalarMul (C : Charts R) (H : Over Y.left) (Z : Over (P R).left)
    [IsFinite Z.hom] [Flat Z.hom] [LocallyOfFinitePresentation Z.hom] :
    Multi (scalarSystem C Y Z) [scalarSystem C Y Z,scalarSystem C Y Z] H where
  val D _ :=
    letI := chartAlgebra (probe D) Z
    LinearMap.mul D.ring ((probe D).alg Z)
  compat {F D} j l k h := by
    intro x y
    change (probe D).alg Z at x y
    let mu (U : Test C Y) (x y : (probe U).alg Z) := x*y
    change (scalarSystem C Y Z).tr j (mu D x y) =
      mu F ((scalarSystem C Y Z).tr j x) ((scalarSystem C Y Z).tr j y)
    rw [scalar_tr,scalar_tr,scalar_tr]
    exact map_mul (Specs.GeoVolumeTwo.EtaParamFiniteScalars.induced Z.hom D.p F.p j.f j.p).appTop.hom x y

theorem law_space [IsNoetherianRing R] [IsLocalRing R] [Finite M]
    (h : FT Y.hom) (w : Operations hr e Z M H) :
    ∃ (B : Over (Spec R)) (j : B ⟶ via H), IsClosedImmersion j.left ∧
      ∀ (T : Over (Spec R)) (g : T ⟶ via H), Factors g j ↔ Equations (restrict (values w) g) := by
  let E := bundleSystem hr e
  let A := scalarSystem C Y Z
  obtain ⟨I,hI,L,b,c,hbc⟩ := lawFamilies (E := E) (A := A)
    (w none) (w (some none)) (w (some (some none)))
    (fun m : M => w (some (some (some m)))) (scalarOne C H Z) (scalarMul C H Z)
  have he (D : Test C Y) (l : Lift D H) :
      (∀ i, (b i).val D l = (c i).val D l) ↔ (pack (evalOps w D l)).Laws := hbc D l
  obtain ⟨B,j,hj,hj'⟩ := multiClosed E L h H b c
  refine ⟨via B,(Over.map Y.hom).map j,hj,fun T g => ?_⟩
  rw [factors_iff_above,hj']
  let f := g ≫ viaHom H
  let k : above f ⟶ H := liftOver g rfl
  constructor
  · intro h D t
    let U := testAt D t f
    let l := atLift D t f
    have hl := (he U (post k l)).mp (h U l)
    rw [← values_eval] at hl
    exact hl
  · intro h D l
    apply (he D (post k l)).mpr
    rw [← values_eval]
    exact h _ _

end RawSpace
section TorsorStage

private theorem probeOpenOver [IsNoetherianRing R] [IsLocalRing R]
    (F : ∀ D : Probe C, (D.overBase ⟶ Y) → Prop)
    (hF : ∀ (D : Probe C) (t : D.overBase ⟶ Y),
      ∃ O : TopologicalSpace.Opens (PrimeSpectrum D.ring),
        ∀ (E : Probe C) (v : E.overBase ⟶ Y) (f : E.V ⟶ D.V),
          f ≫ D.p = E.p → f ≫ t.left = v.left →
          (F E v ↔ ∀ q : PrimeSpectrum E.ring, PrimeSpectrum.comap f.appTop.hom q ∈ O)) :
    ∃ (W : Over (Spec R)) (k : W ⟶ Y), IsOpenImmersion k.left ∧
      ∀ (T : Over (Spec R)) (g : T ⟶ Y), Factors g k ↔
        ∀ (D : Probe C) (t : D.overBase ⟶ T), F D (t ≫ g) := by
  let G := fun (V : Scheme.{u}) (hV : IsAffine V) (p : V ⟶ (P R).left) (t : V ⟶ Y.left)
    (w : p ≫ (P R).hom = t ≫ Y.hom) (i : Fin 2) (hi : ⊤ ≤ p ⁻¹ᵁ C.opens i) =>
    F ⟨V,hV,p,i,hi⟩ (Over.homMk t w.symm)
  have localTest (V : Scheme.{u}) (hV : IsAffine V) (p : V ⟶ (P R).left) (t : V ⟶ Y.left)
      (w : p ≫ (P R).hom = t ≫ Y.hom) (i : Fin 2) (hi : ⊤ ≤ p ⁻¹ᵁ C.opens i) :
      ∃ O : TopologicalSpace.Opens (PrimeSpectrum Γ(V, ⊤)),
        ∀ W hW q v u j hj (f : W ⟶ V), f ≫ p = q → f ≫ t = v →
          (G W hW q v u j hj ↔ ∀ a : PrimeSpectrum Γ(W, ⊤),
            PrimeSpectrum.comap f.appTop.hom a ∈ O) := by
    obtain ⟨O,hO⟩ := hF ⟨V,hV,p,i,hi⟩ (Over.homMk t w.symm)
    exact ⟨O,fun W hW q v u j hj => hO ⟨W,hW,q,j,hj⟩ (Over.homMk v u.symm)⟩
  obtain ⟨W,k,hk,hw⟩ := EtaParamProbeOpen.probeOpen R C Y G localTest
  refine ⟨W,k,hk,fun T g => (hw T g).trans ⟨?_,?_⟩⟩
  · intro h D t
    exact h _ D.affine D.p t.left (Over.w t).symm D.i D.inside
  · intro h V hV p b w i hi
    exact h ⟨V,hV,p,i,hi⟩ (Over.homMk b w.symm)

omit [Group M] in
def ScalarSplit {D : Probe C} (d : Data Z M r s D) : Prop :=
  letI := chartAlgebra D Z
  HasRetraction (scalarInclusion d)

variable [IsNoetherianRing R] [IsLocalRing R] [IsFinite Z.hom] [Flat Z.hom]
    [LocallyOfFinitePresentation Z.hom]
    {a : Coeff r s Y.left} {d : Values C Z M r s Y}

omit [Group M] in
private theorem scalarStage (hr : Rank C Y a) (hd : Raw e Y a d) :
    ∃ (U : Over (Spec R)) (i : U ⟶ Y), IsOpenImmersion i.left ∧
      ∀ (T : Over (Spec R)) (g : T ⟶ Y), Factors g i ↔
        ∀ (D : Probe C) (t : D.overBase ⟶ T), ScalarSplit (d D (t ≫ g)) := by
  apply probeOpenOver (fun D t => ScalarSplit (d D t))
  intro D t
  have := D.affine
  let := chartAlgebra D Z
  obtain ⟨hC,pC⟩ := EtaParamFiniteScalars.finiteProjective Z.hom D.p
  obtain ⟨hE,pE⟩ := raw_bundle hr hd D t
  refine ⟨splitOpen (scalarInclusion (d D t)),?_⟩
  intro E v f h w
  have := E.affine
  let := f.appTop.hom.toAlgebra
  let := chartAlgebra E Z
  let := ((pullback.snd Z.hom E.p).appTop.hom.comp f.appTop.hom).toAlgebra
  let : IsScalarTower D.ring E.ring (E.alg Z) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨j,hj,bj⟩ := EtaParamFiniteScalars.baseChange Z.hom D.p E.p f h
  obtain ⟨l,bl,_,_,hs,_⟩ := raw_transport hd t v f h w
  apply splitOpen_pull bj bl (scalarInclusion (d D t)) (scalarInclusion (d E v))
  intro x
  change (d E v).str (j x) = l ((d D t).str x)
  rw [hs,hj]

variable [Finite M]

private theorem torsorStageOfSplit (hr : Rank C Y a) (hd : Raw e Y a d) (he : Equations d)
    (hs : ∀ (D : Probe C) (t : D.overBase ⟶ Y), ScalarSplit (d D t)) :
    ∃ (W : Over (Spec R)) (k : W ⟶ Y), IsOpenImmersion k.left ∧
      ∀ (T : Over (Spec R)) (g : T ⟶ Y), Factors g k ↔ Good (restrict d g) := by
  apply probeOpenOver (fun D t => (d D t).Torsor)
  intro D t
  have := D.affine
  let := chartAlgebra D Z
  obtain ⟨hC,pC⟩ := EtaParamFiniteScalars.finiteProjective Z.hom D.p
  obtain ⟨hE,pE⟩ := raw_bundle hr hd D t
  have : Module.Projective D.ring (M → D.E (d D t).a) := by
    let := Fintype.ofFinite M
    exact Module.Projective.of_equiv'
      (DFinsupp.linearEquivFunOnFintype (R := D.ring) (M := fun _ : M => D.E (d D t).a))
  obtain ⟨p,hp⟩ := hs D t
  have hzero : ∀ x, actionDifference (d D t) (scalarInclusion (d D t) x) = 0 := by
    intro x
    exact funext fun m => sub_eq_zero.mpr ((he D t).2.2.2.2.2.1 m x).symm
  refine ⟨splitOpen (p.prod (actionDifference (d D t))) ⊓ shearOpen (d D t),?_⟩
  intro E v f h w
  have := E.affine
  let := f.appTop.hom.toAlgebra
  let := chartAlgebra E Z
  let := ((pullback.snd Z.hom E.p).appTop.hom.comp f.appTop.hom).toAlgebra
  let : IsScalarTower D.ring E.ring (E.alg Z) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨j,hj,bj⟩ := EtaParamFiniteScalars.baseChange Z.hom D.p E.p f h
  obtain ⟨l,bl,_,_,hstr,ha⟩ := raw_transport hd t v f h w
  have hf' (x) : scalarInclusion (d E v) (j x) = l (scalarInclusion (d D t) x) := by
    change (d E v).str (j x) = l ((d D t).str x)
    rw [hstr,hj]
  have hg' (y) : actionDifference (d E v) (l y) = l.compLeft M (actionDifference (d D t) y) := by
    funext m
    change l y - (d E v).act m (l y) = l (y - (d D t).act m y)
    rw [map_sub,ha]
  rw [chart_criterion _ (he E v),shearOpen_pull hd t v f h w,
    secondOpen_pull bj bl (bl.finitePow M) _ _ p hzero hp _ _ hf' hg']
  exact ⟨fun h q => ⟨h.1 q,h.2 q⟩,fun h => ⟨fun q => (h q).1,fun q => (h q).2⟩⟩

theorem torsorStage (hr : Rank C Y a) (hd : Raw e Y a d) (he : Equations d) :
    ∃ (W : Over (Spec R)) (k : W ⟶ Y), IsOpenImmersion k.left ∧
      ∀ (T : Over (Spec R)) (f : T ⟶ Y), Factors f k ↔ Good (restrict d f) := by
  obtain ⟨U,i,hi,hu⟩ := scalarStage hr hd
  obtain ⟨W,j,hj,hw⟩ := torsorStageOfSplit (rank_pull hr i) (raw_pull hd i)
    (equations_pull he i) ((hu U i).mp ⟨𝟙 _, Category.id_comp _⟩)
  refine ⟨W,j ≫ i,show IsOpenImmersion (j.left ≫ i.left) from inferInstance,fun T f => ?_⟩
  constructor
  · rintro ⟨g,rfl⟩
    rw [← Category.assoc,← restrict_comp]
    exact (hw T _).mp ⟨g,rfl⟩
  · intro hg
    have hf : Factors f i := by
      apply (hu T f).mpr
      intro D t
      let := chartAlgebra D Z
      obtain ⟨⟨p,_,hp,_⟩,_⟩ := (chart_criterion _ (he D (t ≫ f))).mp (hg D t)
      exact ⟨p,hp⟩
    obtain ⟨l,rfl⟩ := hf
    rw [← restrict_comp] at hg
    obtain ⟨g,hg'⟩ := (hw T l).mpr hg
    exact ⟨g,by rw [← Category.assoc,hg']⟩

end TorsorStage

theorem parameter : Specs.GeoVolumeTwo.EtaTorsorParam.parameter.{u} := by
  intro R _ _ C Z _ _ _ M _ _ e r s
  let A := matrices R r s
  let a := universal R r s
  obtain ⟨U,i,hi,hu⟩ := rankOpen C a
  let b := coeffPull i.left a
  have hr : Rank C U b := (hu U i).mp ⟨𝟙 _,Category.id_comp _⟩
  have hf := open_finiteType i matricesFT hi
  let E := bundleSystem hr e
  let K := scalarSystem C U Z
  obtain ⟨H,ha,hft,w,hw⟩ := multiSpace E (sources (M := M) E K) hf
  have hw' : Represents (hr := hr) (e := e) (M := M) (Z := Z) (H := H) w := hw
  obtain ⟨B,j,hj,hb⟩ := law_space hf (hr := hr) (e := e) (M := M) (Z := Z) (H := H) w
  let d := values (hr := hr) (e := e) (M := M) (Z := Z) (H := H) w
  have hd : Raw e (via H) (coeffPull H.hom b) d := values_raw w
  have he : Equations (restrict d j) := (hb B j).mp ⟨𝟙 _,Category.id_comp _⟩
  obtain ⟨W,k,hk,ht⟩ := torsorStage (rank_pull (rank_pull hr (viaHom H)) j) (raw_pull hd j) he
  refine ⟨⟨A,a,coordinates,U,i,hi,hu,via H,viaHom H,ha,hft,d,?_,?_,B,j,hj,hb,W,k,hk,?_,
    stage_finiteType i (viaHom H) j k hi hft hj hk⟩⟩
  · intro T g
    change Raw e T (coeffPull (g.left ≫ H.hom ≫ i.left) a) _
    rw [coeff_comp,coeff_comp]
    exact raw_pull hd g
  · intro T f d'
    change Raw e T (coeffPull (f.left ≫ i.left) a) _ ↔ _
    rw [coeff_comp]
    exact raw_space w hw' f d'
  · intro T f
    rw [ht,restrict_comp]

end GeoVolumeTwo.EtaTorsorParam
