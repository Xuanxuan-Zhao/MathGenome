import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothCenterBlowupCanonicalImage
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCanonical
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupStrata
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open SchemeFoundations.LineBundleSpecs (sectionMap restrictSection)
open Specs.SchemeFoundations.BlowupOfIdeal (imageIdeal)
open Specs.SchemeFoundations.ConormalDifferentialSequence (pullSection)
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.SmoothCenterBlowupCanonical (IsDeterminantPullback)
open Specs.SchemeFoundations.SmoothCenterBlowupCanonicalImage
open Specs.SchemeFoundations.SmoothCenterBlowupCharts
open Specs.SchemeFoundations.SmoothCenterBlowupStrata
open Specs.SchemeFoundations.SmoothDimensionStrata

namespace SchemeFoundations.SmoothCenterBlowupCanonicalImage

universe u

noncomputable section

variable {X Y S : Scheme.{u}}

open private adjoint_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ConormalDifferentialSequence
open private isIso_restrict_frame from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCanonical
open private pullback_frame from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors

set_option backward.isDefEq.respectTransparency false in
private lemma exists_wedgeComparison (s : X ⟶ S) (d : ℕ) :
    ∃ b : relativeDifferentialForms s d ⟶ StratumForms s d,
      ∀ U x, b.app U (differentialWedge s d U x) = stratumWedge s d U x := by
  let j := (dimensionStratum s d).ι
  obtain ⟨β, hβ⟩ := SmoothCenterBlowupCanonical.exists_determinantPullback s j d
  refine ⟨(Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _ β, ?_⟩
  intro U x
  exact (adjoint_app j β U (differentialWedge s d U x)).trans (hβ U x)

private lemma map_restrict_section {M N : X.Modules} (g : M ⟶ N)
    {U V : X.Opens} (h : V ≤ U) (m : Γ(M, U)) :
    g.app V (restrictSection (homOfLE h) m) =
      restrictSection (homOfLE h) (g.app U m) :=
  congrArg (fun t : Γ(M, U) ⟶ Γ(N, V) ↦ t m)
    (g.mapPresheaf.naturality (homOfLE h).op)

set_option backward.isDefEq.respectTransparency false in
private lemma compare_on_subopen {M N A D P : X.Modules}
    (q : M ⟶ N) (δ : A ⟶ D) (p : N ⟶ P) (b : D ⟶ P)
    {U V : X.Opens} (h : V ≤ U) (m : Γ(M, U)) (w : Γ(A, U))
    (n : Γ(N, V)) (z : Γ(D, V)) (a : Γ(X, V))
    (hinj : Function.Injective (p.app V)) (hU : p.app U (q.app U m) = b.app U (δ.app U w))
    (hV : p.app V n = b.app V z)
    (hδ : δ.app V (restrictSection (homOfLE h) w) = a • z) :
    q.app V (restrictSection (homOfLE h) m) = a • n := by
  apply hinj
  calc
    p.app V (q.app V (restrictSection (homOfLE h) m)) =
        restrictSection (homOfLE h) (p.app U (q.app U m)) := by
      rw [map_restrict_section, map_restrict_section]
    _ = restrictSection (homOfLE h) (b.app U (δ.app U w)) :=
      congrArg (restrictSection (homOfLE h)) hU
    _ = b.app V (δ.app V (restrictSection (homOfLE h) w)) := by
      rw [map_restrict_section, map_restrict_section]
    _ = p.app V (a • n) := by rw [hδ, b.app_smul, p.app_smul, hV]

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
private lemma transferWedgeFrames (s : X ⟶ S) (f : Y ⟶ X) (d : ℕ)
    (M : X.Modules) (N : Y.Modules) (p : ∀ d, M ⟶ StratumForms s d)
    (r : ∀ d, N ⟶ StratumForms (f ≫ s) d)
    (q : (Scheme.Modules.pullback f).obj M ⟶ N)
    (hp : IsFrameComparison s M p) (hr : IsFrameComparison (f ≫ s) N r)
    {U : X.Opens} {V : Y.Opens} (hU : U ≤ dimensionStratum s d)
    (hV : V ≤ dimensionStratum (f ≫ s) d) (v : V ≤ f ⁻¹ᵁ U)
    (x : Fin d → Γ(X, U)) (z : Fin d → Γ(Y, V)) (a : Γ(Y, V))
    (m : Γ(M, U)) (hm : (p d).app U m = stratumWedge s d U x)
    (hq : (r d).app (f ⁻¹ᵁ U) (q.app (f ⁻¹ᵁ U) (pullSection f M U m)) =
      stratumWedge (f ≫ s) d (f ⁻¹ᵁ U) (fun j ↦ f.app U (x j)))
    (hx : IsIso (sectionMap (differentialWedge s d U x)))
    (hz : IsIso (sectionMap (differentialWedge (f ≫ s) d V z)))
    (δ : (Scheme.Modules.pullback f).obj (relativeDifferentialForms s d) ⟶
      relativeDifferentialForms (f ≫ s) d)
    (hδ : IsDeterminantPullback s f d δ)
    (heq : δ.app V (restrictSection (homOfLE v)
      (pullSection f (relativeDifferentialForms s d) U (differentialWedge s d U x))) =
        a • differentialWedge (f ≫ s) d V z) :
    ∃ (m' : Γ((Scheme.Modules.pullback f).obj M, V)) (n : Γ(N, V)),
      IsIso (sectionMap m') ∧ IsIso (sectionMap n) ∧ q.app V m' = a • n := by
  obtain ⟨b, hb⟩ := exists_wedgeComparison (f ≫ s) d
  obtain ⟨n, hn⟩ := (hr d V hV).1.surjective (stratumWedge (f ≫ s) d V z)
  let m₀ := pullSection f M U m
  let w := pullSection f (relativeDifferentialForms s d) U (differentialWedge s d U x)
  have hU' : (r d).app (f ⁻¹ᵁ U) (q.app (f ⁻¹ᵁ U) m₀) =
      b.app (f ⁻¹ᵁ U) (δ.app (f ⁻¹ᵁ U) w) := by
    exact hq.trans (((congrArg (b.app (f ⁻¹ᵁ U)) (hδ U x)).trans (hb _ _)).symm)
  have hV' : (r d).app V n = b.app V (differentialWedge (f ≫ s) d V z) :=
    hn.trans (hb V z).symm
  have hm₀ := pullback_frame f m ((hp d U hU).2 x m hm hx)
  exact ⟨restrictSection (homOfLE v) m₀, n, isIso_restrict_frame v _ hm₀,
    (hr d V hV).2 z n hn hz,
    compare_on_subopen q δ (r d) b v m₀ w n _ a (hr d V hV).1.injective hU' hV' heq⟩

open private fieldSectionsMap standardNeighborhood standardOfBasicOpen differentialFrame
  ideal_eq_top_off_support from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCharts
open private offCenter_restrictIso isIso_app_of_restrict exists_adaptedAffineChart
  chartEquation adaptedWedge_onAffine fieldWedgeFrame etaleCoordinateBasis
  etaleCoordinateBasis_apply from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCanonical

set_option backward.isDefEq.respectTransparency false in
private lemma fieldSectionsMap_appLE {k : Type u} [Field k]
    (s : X ⟶ Spec (.of k)) (f : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (v : V ≤ f ⁻¹ᵁ U) :
    fieldSectionsMap (f ≫ s) V = (f.appLE U V v).hom.comp (fieldSectionsMap s U) := by
  rw [← CommRingCat.hom_comp, Category.assoc, Scheme.Hom.appLE_comp_appLE]

set_option backward.isDefEq.respectTransparency false in
private lemma fieldSectionsMap_appIso {k : Type u} [Field k]
    (s : X ⟶ Spec (.of k)) (j : Y ⟶ X) [IsOpenImmersion j] (W : Y.Opens) :
    fieldSectionsMap (j ≫ s) W = (j.appIso W).hom.hom.comp (fieldSectionsMap s (j ''ᵁ W)) := by
  rw [j.appIso_hom']
  exact fieldSectionsMap_appLE s j _ _ _

set_option backward.isDefEq.respectTransparency false in
private lemma adaptedCoordinates_image {k : Type u} [Field k]
    (s : X ⟶ Spec (.of k)) (I : X.IdealSheafData) (j : Y ⟶ X) [IsOpenImmersion j]
    (W : Y.affineOpens) {d : ℕ} (T : Finset (Fin d)) (x₀ : Fin d → Γ(Y, W.1))
    (hI : (imageIdeal I j).ideal W = Ideal.span (x₀ '' (T : Set (Fin d)))) :
    letI : Algebra k Γ(Y, W.1) := (fieldSectionsMap (j ≫ s) W.1).toAlgebra
    (MvPolynomial.aeval (R := k) x₀).toRingHom.Etale →
    let U : X.affineOpens := ⟨j ''ᵁ W.1, W.2.image_of_isOpenImmersion j⟩
    letI : Algebra k Γ(X, U.1) := (fieldSectionsMap s U.1).toAlgebra
    ∃ x : Fin d → Γ(X, U.1),
      (MvPolynomial.aeval (R := k) x).toRingHom.Etale ∧
        I.ideal U = Ideal.span (x '' (T : Set (Fin d))) := by
  intro he U
  let : Algebra k Γ(Y, W.1) := (fieldSectionsMap (j ≫ s) W.1).toAlgebra
  let : Algebra k Γ(X, U.1) := (fieldSectionsMap s U.1).toAlgebra
  let e := j.appIso W.1
  let ψ : Γ(X, U.1) →ₐ[k] Γ(Y, W.1) :=
    { e.hom.hom with
      commutes' := fun t ↦ (DFunLike.congr_fun (fieldSectionsMap_appIso s j W.1) t).symm }
  let x : Fin d → Γ(X, U.1) := fun i ↦ e.inv (x₀ i)
  have hx (i : Fin d) : e.hom (x i) = x₀ i :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e.inv_hom_id) (x₀ i)
  have hφ : ψ.comp (MvPolynomial.aeval x) = MvPolynomial.aeval x₀ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact hx i
  refine ⟨x, ?_, ?_⟩
  · apply (RingHom.Etale.respectsIso.cancel_right_isIso
      (CommRingCat.ofHom (MvPolynomial.aeval (R := k) x).toRingHom) e.hom).mp
    change (e.hom.hom.comp (MvPolynomial.aeval (R := k) x).toRingHom).Etale
    rw [show e.hom.hom.comp (MvPolynomial.aeval (R := k) x).toRingHom = _ from
      congrArg AlgHom.toRingHom hφ]
    exact he
  · have hmap := BlowupOfIdeal.imageIdealSections I j U W (j.preimage_image_eq W.1).ge
    rw [← j.appIso_hom'] at hmap
    have hspan : (Ideal.span (x '' (T : Set (Fin d)))).map e.hom.hom =
        Ideal.span (x₀ '' (T : Set (Fin d))) := by
      rw [Ideal.map_span, Set.image_image]
      exact congrArg (fun t : Fin d → Γ(Y, W.1) ↦ Ideal.span (t '' (T : Set (Fin d))))
        (funext hx)
    apply (Ideal.relIsoOfBijective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom)).symm.injective
    change (I.ideal U).map e.hom.hom = _
    exact hmap.symm.trans (hI.trans hspan.symm)

set_option backward.isDefEq.respectTransparency false in
private lemma standardSmooth_image {k : Type u} [Field k]
    (s : X ⟶ Spec (.of k)) (j : Y ⟶ X) [IsOpenImmersion j] (W : Y.Opens) (d : ℕ)
    (h : (fieldSectionsMap (j ≫ s) W).IsStandardSmoothOfRelativeDimension d) :
    (fieldSectionsMap s (j ''ᵁ W)).IsStandardSmoothOfRelativeDimension d := by
  apply (RingHom.isStandardSmoothOfRelativeDimension_respectsIso.cancel_right_isIso
    (CommRingCat.ofHom (fieldSectionsMap s (j ''ᵁ W))) (j.appIso W).hom).mp
  change RingHom.IsStandardSmoothOfRelativeDimension d
    ((j.appIso W).hom.hom.comp (fieldSectionsMap s (j ''ᵁ W)))
  rwa [← fieldSectionsMap_appIso s j W]

/-- A chart of the Rees blowup equipped with coordinate wedges on both schemes. -/
private structure WedgeChart {k : Type u} [Field k] (s : X ⟶ Spec (.of k))
    (I : X.IdealSheafData) (d n : ℕ) (y : B I) where
  U : X.affineOpens
  V : (B I).affineOpens
  mem_open : y ∈ V.1
  in_stratum : U.1 ≤ dimensionStratum s d
  le_preimage : V.1 ≤ π I ⁻¹ᵁ U.1
  x : Fin d → Γ(X, U.1)
  z : Fin d → Γ(B I, V.1)
  a : Γ(B I, V.1)
  regular : a ∈ nonZeroDivisors Γ(B I, V.1)
  ideal_eq : (exceptionalIdeal I).ideal V = Ideal.span {a}
  source_frame : IsIso (sectionMap (differentialWedge s d U.1 x))
  target_frame : IsIso (sectionMap (differentialWedge (π I ≫ s) d V.1 z))
  equation : ∀ (δ : (Scheme.Modules.pullback (π I)).obj (relativeDifferentialForms s d) ⟶
      relativeDifferentialForms (π I ≫ s) d), IsDeterminantPullback s (π I) d δ →
    δ.app V.1 (restrictSection (homOfLE le_preimage)
      (pullSection (π I) (relativeDifferentialForms s d) U.1 (differentialWedge s d U.1 x))) =
      a ^ n • differentialWedge (π I ≫ s) d V.1 z

set_option backward.isDefEq.respectTransparency false in
private lemma etaleWedgeFrame {k : Type u} [Field k] (s : X ⟶ Spec (.of k))
    (U : X.affineOpens) {d : ℕ} (r : MvPolynomial (Fin d) k →+* Γ(X, U.1))
    (he : r.Etale) (hr : r.comp (algebraMap k (MvPolynomial (Fin d) k)) = fieldSectionsMap s U.1) :
    IsIso (sectionMap (differentialWedge s d U.1 (fun i ↦ r (MvPolynomial.X i)))) := by
  let A := Γ(X, U.1)
  let : Algebra k A := (fieldSectionsMap s U.1).toAlgebra
  let : Algebra (MvPolynomial (Fin d) k) A := r.toAlgebra
  let : Algebra.Etale (MvPolynomial (Fin d) k) A := he
  let : IsScalarTower k (MvPolynomial (Fin d) k) A := IsScalarTower.of_algebraMap_eq' hr.symm
  exact fieldWedgeFrame s U _ (etaleCoordinateBasis (k := k) (d := d) A)
    (etaleCoordinateBasis_apply (k := k) A)

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private lemma adaptedChart {k : Type u} [Field k] (s : X ⟶ Spec (.of k))
    (I : X.IdealSheafData) {d : ℕ} (U : X.affineOpens) (hU : U.1 ≤ dimensionStratum s d)
    (x : Fin d → Γ(X, U.1)) (T : Finset (Fin d))
    (hI : I.ideal U = Ideal.span (x '' (T : Set (Fin d)))) (y : B I) (hy : π I y ∈ U.1) :
    letI : Algebra k Γ(X, U.1) := (fieldSectionsMap s U.1).toAlgebra
    (MvPolynomial.aeval (R := k) x).toRingHom.Etale →
    Nonempty (WedgeChart s I d (T.card - 1) y) := by
  intro he
  let : Algebra k Γ(X, U.1) := (fieldSectionsMap s U.1).toAlgebra
  classical
  obtain ⟨V, hyV, _, v, j, r, hre, hr⟩ := exists_adaptedAffineChart s I U x T hI ⊤ y trivial hy he
  let P := MvPolynomial (Fin d) k
  let aeval : P →ₐ[k] Γ(X, U.1) := MvPolynomial.aeval x
  have hsource : IsIso (sectionMap (differentialWedge s d U.1 x)) := by
    have h := etaleWedgeFrame s U aeval.toRingHom he
      (RingHom.ext aeval.commutes)
    have hx : (fun i ↦ aeval.toRingHom (MvPolynomial.X i)) = x :=
      funext (MvPolynomial.aeval_X x)
    rwa [hx] at h
  have htarget : r.comp (algebraMap k P) = fieldSectionsMap (π I ≫ s) V.1 := by
    ext t
    rw [fieldSectionsMap_appLE s (π I) U.1 V.1 v]
    have h := hr (algebraMap k P t)
    rw [aeval.commutes, (chartSubstitution k T j.1).commutes] at h
    exact h.symm
  obtain ⟨hreg, hspan⟩ := chartEquation s I U V v x T j r hre hI hr
  exact ⟨⟨U, V, hyV, hU, v, x, (fun i ↦ r (MvPolynomial.X i)), r (MvPolynomial.X j.1),
    hreg, hspan, hsource, etaleWedgeFrame (π I ≫ s) V r hre htarget,
    fun δ hδ ↦ adaptedWedge_onAffine s I U V v x T j r hδ hr⟩⟩

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private lemma centerChart {k : Type u} [Field k] [IsAlgClosed k]
    (s : X ⟶ Spec (.of k)) (I : X.IdealSheafData)
    [Smooth s] [IsSeparated s] [QuasiCompact s] [Smooth (i I ≫ s)]
    (c d : ℕ) (hc : 0 < c) (hcodim : ConstantCodimension (i I) c)
    (y : B I) (hy : π I y ∈ dimensionStratum s d) (hin : π I y ∈ I.support) :
    Nonempty (WedgeChart s I d (c - 1) y) := by
  classical
  let O := dimensionStratum s d
  let J := openIdeal I O
  obtain ⟨z, hz⟩ : π I y ∈ Set.range (i I) := by
    rwa [Scheme.IdealSheafData.range_subschemeι]
  let z₀ : (centerOpen I O).toScheme := ⟨z, by
    change i I z ∈ O
    rwa [hz]⟩
  have hC : SmoothCenter (O.ι ≫ s) J d c :=
    (SmoothCenterBlowupStrata.stratumCenter s I c d hc hcodim).1 ⟨z₀⟩
  obtain ⟨R⟩ := SmoothCenterBlowupStrata.openRestriction I O
  let z' := R.centerIso.inv z₀
  have hcomm : i J ≫ O.ι = R.centerIso.hom ≫ (centerOpen I O).ι ≫ i I := by
    rw [← morphismRestrict_ι, ← Category.assoc, R.center_over]
  have hz' : O.ι (i J z') = π I y := by
    have h := congrArg (fun g : Z J ⟶ X ↦ g z') hcomm
    simp only [Scheme.Hom.comp_apply] at h
    have hh : R.centerIso.hom z' = z₀ := by
      change R.centerIso.hom (R.centerIso.inv z₀) = z₀
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
      rfl
    rw [hh] at h
    exact h.trans hz
  obtain ⟨W, hW, x₀, he₀, hI₀⟩ :=
    SmoothCenterBlowupCharts.adaptedCoordinates (O.ι ≫ s) J d c hC z'
  let T : Finset (Fin d) := Finset.univ.map (Fin.castLEEmb hC.le_dim)
  have hI : J.ideal W = Ideal.span (x₀ '' (T : Set (Fin d))) := by
    rw [hI₀]
    congr 1
    simp [T, Set.range_comp']
  let U : X.affineOpens := ⟨O.ι ''ᵁ W.1, W.2.image_of_isOpenImmersion O.ι⟩
  obtain ⟨x, he, hspan⟩ := adaptedCoordinates_image s I O.ι W T x₀ hI he₀
  have hyU : π I y ∈ U.1 := ⟨i J z', hW, hz'⟩
  have h := adaptedChart s I U (O.ι_image_le W.1) x T hspan y hyU he
  have hT : T.card = c := by simp [T]
  rwa [hT] at h

private lemma restrictSection_refl {M : X.Modules} {U : X.Opens}
    (v : U ≤ U) (m : Γ(M, U)) : restrictSection (homOfLE v) m = m := by
  unfold restrictSection
  have hi : (homOfLE v).op = 𝟙 (op U) := Subsingleton.elim _ _
  rw [hi, M.presheaf.map_id]
  rfl

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private lemma offCenterChart {k : Type u} [Field k] (s : X ⟶ Spec (.of k)) [Smooth s]
    (I : X.IdealSheafData) (d n : ℕ) (y : B I)
    (hy : π I y ∈ dimensionStratum s d) (hout : π I y ∈ I.support.compl) :
    Nonempty (WedgeChart s I d n y) := by
  let f := π I
  let O := dimensionStratum s d
  obtain ⟨W, hW, hstd⟩ := standardNeighborhood (O.ι ≫ s)
    (SmoothDimensionStrata.strata s d).2.2 (⟨f y, hy⟩ : O)
  let U₀ : X.affineOpens := ⟨O.ι ''ᵁ W.1, W.2.image_of_isOpenImmersion O.ι⟩
  have hy₀ : f y ∈ U₀.1 := ⟨⟨f y, hy⟩, hW, rfl⟩
  obtain ⟨t, ht, hyt⟩ := U₀.2.exists_basicOpen_le
    (⟨f y, ⟨hout, hy₀⟩⟩ : ((I.support.compl : X.Opens) ⊓ U₀.1 : X.Opens)) hy₀
  let U := X.affineBasicOpen (U := U₀) t
  have hU : U.1 ≤ I.support.compl := ht.trans inf_le_left
  have hUO : U.1 ≤ O := (ht.trans inf_le_right).trans (O.ι_image_le W.1)
  have hstdU := standardOfBasicOpen s U₀ t d (standardSmooth_image s O.ι W.1 d hstd)
  let : IsIso (f ∣_ U.1) := offCenter_restrictIso I U.1 hU
  let : IsIso (f.app U.1) := isIso_app_of_restrict f U.1
  let : IsAffine U.1.toScheme := U.2
  let V : (B I).affineOpens := ⟨f ⁻¹ᵁ U.1, IsAffine.of_isIso (f ∣_ U.1)⟩
  let A := Γ(X, U.1)
  let D := Γ(B I, V.1)
  let q := f.app U.1
  let : Algebra k A := (fieldSectionsMap s U.1).toAlgebra
  let : Algebra k D := (fieldSectionsMap (f ≫ s) V.1).toAlgebra
  let : Algebra A D := q.hom.toAlgebra
  let : IsScalarTower k A D := IsScalarTower.of_algebraMap_eq' (by
    have h := fieldSectionsMap_appLE s f U.1 (f ⁻¹ᵁ U.1) le_rfl
    rw [Scheme.Hom.appLE_eq_app] at h
    exact h)
  let : Algebra.IsStandardSmoothOfRelativeDimension d k A := hstdU
  let : Algebra.Etale A D := RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso q)
  obtain ⟨b, x, hb⟩ := differentialFrame (k := k) (A := A) d
  let b' := (b.baseChange D).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A D)
  have hb' (j : Fin d) : b' j = KaehlerDifferential.D k D (q (x j)) := by
    dsimp only [b']
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, hb,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    rfl
  have hi : (exceptionalIdeal I).ideal V = Ideal.span {(1 : D)} := by
    rw [BlowupOfIdeal.imageIdealSections I f U V (show V.1 ≤ f ⁻¹ᵁ U.1 from le_rfl),
      ideal_eq_top_off_support I U hU, Ideal.map_top, Ideal.span_singleton_one]
  refine ⟨⟨U, V, hyt, hUO, le_rfl, x, q ∘ x, 1, Submonoid.one_mem _, hi,
    fieldWedgeFrame s U x b hb, fieldWedgeFrame (f ≫ s) V (q ∘ x) b' hb', ?_⟩⟩
  intro δ hδ
  rw [one_pow, one_smul]
  rw [restrictSection_refl]
  exact hδ U.1 x

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- On every point of the smooth-center blowup, the determinant has the
exceptional equation to the power `c - 1` in suitable frames. -/
theorem localDeterminantFrames : localDeterminantFramesType.{u} := by
  intro k _ _ X s I _ _ _ _ c hc hcodim M N p r q hp hr hq y
  obtain ⟨hs, _, _, _, _, hrank⟩ := SmoothCenterBlowupStrata.smoothStrata s I c hc hcodim
  let : Smooth (π I ≫ s) := hs
  let d := dimensionRank s (π I y)
  have hy : π I y ∈ dimensionStratum s d := by
    change π I y ∈ (↑(dimensionStratum s d) : Set X)
    rw [(SmoothDimensionStrata.strata s d).1]
    exact rfl
  have hchart : Nonempty (WedgeChart s I d (c - 1) y) := by
    by_cases hin : π I y ∈ I.support
    · exact centerChart s I c d hc hcodim y hy hin
    · exact offCenterChart s I d (c - 1) y hy hin
  obtain ⟨C⟩ := hchart
  have hV : C.V.1 ≤ dimensionStratum (π I ≫ s) d := by
    intro z hz
    have hx := C.in_stratum (C.le_preimage hz)
    change π I z ∈ (↑(dimensionStratum s d) : Set X) at hx
    change z ∈ (↑(dimensionStratum (π I ≫ s) d) : Set (B I))
    rw [(SmoothDimensionStrata.strata (π I ≫ s) d).1]
    rw [(SmoothDimensionStrata.strata s d).1] at hx
    exact (hrank z).trans hx
  obtain ⟨δ, hδ⟩ := SmoothCenterBlowupCanonical.exists_determinantPullback s (π I) d
  obtain ⟨m, hm, hqm⟩ := hq d C.U.1 C.in_stratum C.x
  obtain ⟨m', n, hm', hn, heq⟩ :=
    transferWedgeFrames s (π I) d M N p r q hp hr C.in_stratum hV C.le_preimage
      C.x C.z (C.a ^ (c - 1)) m hm hqm C.source_frame C.target_frame δ hδ (C.equation δ hδ)
  exact ⟨C.V, C.mem_open, C.a, m', n, C.regular, C.ideal_eq, hm', hn, heq⟩

end

end SchemeFoundations.SmoothCenterBlowupCanonicalImage
