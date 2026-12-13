import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeFlatLocus
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Mathlib.LinearAlgebra.TensorProduct.Prod
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CubeLocal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ModPerfect
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.StructureKunneth
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory GeoVolumeTwo.StructureKunneth
open CategoryTheory.Limits (pullback)
open SchemeFoundations.LineBundleSpecs (unit)
open scoped TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.CubeLocal
set_option backward.isDefEq.respectTransparency false

open private GeoVolumeTwo.CohBase.pivot GeoVolumeTwo.CohBase.Pair.scale
  GeoVolumeTwo.CohBase.normalize GeoVolumeTwo.CohBase.norm_zero
  GeoVolumeTwo.CohBase.end_split from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CohBase

section
variable {A M N P : Type u} [CommRing A]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup P] [Module A P]

open GeoVolumeTwo.CohBase in
theorem clearExact [Module.Finite A M] [Module.Finite A N]
    [Module.Projective A N] [Module.Projective A P]
    (p : PrimeSpectrum A) (f : M →ₗ[A] N) (g : N →ₗ[A] P)
    (hfg : ∀ x, g (f x) = 0)
    (hex : ∀ x, g.baseChange p.asIdeal.ResidueField x = 0 →
      ∃ y, f.baseChange p.asIdeal.ResidueField y = x) :
    ∃ c : A, c ∉ p.asIdeal ∧ ∀ x, g x = 0 → ∃ y, f y = c • x := by
  obtain ⟨c,hc,a,ha⟩ := GeoVolumeTwo.CohBase.pivot p f
  obtain ⟨d,hd,b,hb⟩ := GeoVolumeTwo.CohBase.pivot p g
  have h := p.isPrime.mul_notMem hd hc
  have H := GeoVolumeTwo.CohBase.Pair.scale ha d
  have G := GeoVolumeTwo.CohBase.Pair.scale hb c
  rw [mul_comm c d] at G
  obtain ⟨t,ht,he⟩ := GeoVolumeTwo.CohBase.end_split (p.isPrime.mul_notMem h h)
    (GeoVolumeTwo.CohBase.Pair.scale H (d*c)) (GeoVolumeTwo.CohBase.normalize (a := d • a) G hfg) hfg
    (fun x => by rw [LinearMap.smul_apply, GeoVolumeTwo.CohBase.norm_zero H, smul_zero]) hex
  refine ⟨_,p.isPrime.mul_notMem ht (p.isPrime.mul_notMem h h),fun x hx =>
    ⟨t • (((d*c) • (d • a)) x), ?_⟩⟩
  simpa only [hx,map_zero,add_zero,map_smul,mul_smul] using he x
end


section
variable {A M N P V W Z : Type u} [CommRing A]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup P] [Module A P] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] [AddCommGroup Z] [Module A Z]

def blockMap (d : M →ₗ[A] N) (r : M →ₗ[A] W) (i : V →ₗ[A] W) :
    (M × V) →ₗ[A] (N × W) :=
  (d.comp (LinearMap.fst _ _ _)).prod (r.coprod i)

@[simp] lemma block_apply (d : M →ₗ[A] N) (r : M →ₗ[A] W) (i : V →ₗ[A] W)
    (x : M × V) : blockMap d r i x = (d x.1, r x.1 + i x.2) := rfl

lemma block_tensor (k : Type u) [Field k] [Algebra A k]
    (d : M →ₗ[A] N) (r : M →ₗ[A] W) (i : V →ₗ[A] W)
    (x : k ⊗[A] (M × V)) :
    TensorProduct.prodRight A k k N W ((blockMap d r i).baseChange k x) =
      blockMap (d.baseChange k) (r.baseChange k) (i.baseChange k)
        (TensorProduct.prodRight A k k M V x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul a b => simp [TensorProduct.tmul_add]

lemma block_exact (d : M →ₗ[A] N) (e : N →ₗ[A] P)
    (i : V →ₗ[A] W) (j : W →ₗ[A] Z) (r : M →ₗ[A] W) (s : N →ₗ[A] Z)
    (comm : ∀ x, s (d x) = j (r x))
    (inj : ∀ x y, e x = 0 → s x = j y → ∃ a, d a = x)
    (surj : ∀ y, j y = 0 → ∃ a b, d a = 0 ∧ r a + i b = y)
    (x : N × W) (hx : blockMap e s (-j) x = 0) :
    ∃ a, blockMap d r i a = x := by
  obtain ⟨x,y⟩ := x
  simp only [block_apply,LinearMap.neg_apply,Prod.mk_eq_zero,← sub_eq_add_neg,
    sub_eq_zero] at hx
  obtain ⟨a,ha⟩ := inj x y hx.1 hx.2
  obtain ⟨b,c,hb,hc⟩ := surj (y - r a) (by rw [map_sub,← comm,ha,hx.2,sub_self])
  refine ⟨(a+b,c),?_⟩
  simp only [block_apply,map_add,ha,hb,add_zero,add_assoc,hc,add_sub_cancel]

/-- In the cube argument W combines both face terms. V includes the preceding
terms and an extra scalar mapping to a frame on the second face. -/
theorem liftFace [Module.Finite A M] [Module.Finite A N] [Module.Finite A W]
    [Module.Finite A V] [Module.Projective A N] [Module.Projective A W]
    [Module.Projective A P] [Module.Projective A Z]
    (p : PrimeSpectrum A) (d : M →ₗ[A] N) (e : N →ₗ[A] P)
    (i : V →ₗ[A] W) (j : W →ₗ[A] Z) (r : M →ₗ[A] W) (s : N →ₗ[A] Z)
    (dd : ∀ x, e (d x) = 0) (ji : ∀ y, j (i y) = 0)
    (comm : ∀ x, s (d x) = j (r x))
    (inj : let k := p.asIdeal.ResidueField
           ∀ x y, e.baseChange k x = 0 → s.baseChange k x = j.baseChange k y →
             ∃ a, d.baseChange k a = x)
    (surj : let k := p.asIdeal.ResidueField
            ∀ y, j.baseChange k y = 0 → ∃ a b, d.baseChange k a = 0 ∧
              r.baseChange k a + i.baseChange k b = y) :
    ∃ c : A, c ∉ p.asIdeal ∧ ∀ y, j y = 0 → ∃ a b, d a = 0 ∧ r a + i b = c • y := by
  let k := p.asIdeal.ResidueField
  have h : ∀ x, blockMap e s (-j) (blockMap d r i x) = 0 := by
    intro x
    simp [dd,comm,ji]
  have t : ∀ x, (blockMap e s (-j)).baseChange k x = 0 →
      ∃ y, (blockMap d r i).baseChange k y = x := by
    intro x hx
    have hh := block_tensor k e s (-j) x
    rw [hx,map_zero,LinearMap.baseChange_neg] at hh
    have H : s ∘ₗ d = j ∘ₗ r := LinearMap.ext comm
    have H' := congrArg (LinearMap.baseChange k) H
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at H'
    obtain ⟨a,ha⟩ := block_exact (d.baseChange k) (e.baseChange k) (i.baseChange k)
      (j.baseChange k) (r.baseChange k) (s.baseChange k)
      (fun z => DFunLike.congr_fun H' z) inj surj _ hh.symm
    obtain ⟨b,rfl⟩ := (TensorProduct.prodRight A k k M V).surjective a
    exact ⟨b,(TensorProduct.prodRight A k k N W).injective ((block_tensor k d r i b).trans ha)⟩
  obtain ⟨c,hc,H⟩ := clearExact p _ _ h t
  refine ⟨c,hc,fun y hy => ?_⟩
  obtain ⟨⟨a,b⟩,hab⟩ := H (0,y) (by simp [hy])
  exact ⟨a,b,by simpa using congrArg Prod.fst hab,congrArg Prod.snd hab⟩

/-- A face frame whose reduction spans the face cycles modulo the augmented
boundaries lifts to a source cycle nonzero modulo those same boundaries. -/
theorem liftGenerator [Module.Finite A M] [Module.Finite A N] [Module.Finite A W]
    [Module.Finite A V] [Module.Projective A N] [Module.Projective A W]
    [Module.Projective A P] [Module.Projective A Z]
    (p : PrimeSpectrum A) (d : M →ₗ[A] N) (e : N →ₗ[A] P)
    (i : V →ₗ[A] W) (j : W →ₗ[A] Z) (r : M →ₗ[A] W) (s : N →ₗ[A] Z)
    (dd : ∀ x, e (d x) = 0) (ji : ∀ y, j (i y) = 0)
    (comm : ∀ x, s (d x) = j (r x))
    (inj : let k := p.asIdeal.ResidueField
           ∀ x y, e.baseChange k x = 0 → s.baseChange k x = j.baseChange k y →
             ∃ a, d.baseChange k a = x)
    (y : W) (hy : j y = 0)
    (span : let k := p.asIdeal.ResidueField
            ∀ w, j.baseChange k w = 0 → ∃ t : k,
              w - t • ((1 : k) ⊗ₜ[A] y) ∈ LinearMap.range (i.baseChange k))
    (nz : let k := p.asIdeal.ResidueField
          (1 : k) ⊗ₜ[A] y ∉ LinearMap.range (i.baseChange k))
    (pre : let k := p.asIdeal.ResidueField
           ∃ u, d.baseChange k u = 0 ∧
             (1 : k) ⊗ₜ[A] y - r.baseChange k u ∈ LinearMap.range (i.baseChange k)) :
    let k := p.asIdeal.ResidueField
    ∃ a, d a = 0 ∧ (1 : k) ⊗ₜ[A] r a ∉ LinearMap.range (i.baseChange k) := by
  let k := p.asIdeal.ResidueField
  let B := LinearMap.range (i.baseChange k)
  let v := (1 : k) ⊗ₜ[A] y
  obtain ⟨u,hu,hu'⟩ := pre
  have surj : ∀ w, j.baseChange k w = 0 → ∃ a b, d.baseChange k a = 0 ∧
      r.baseChange k a + i.baseChange k b = w := by
    intro w hw
    obtain ⟨t,ht⟩ := span w hw
    have h : w - r.baseChange k (t • u) ∈ B := by
      have h' : w - t • v + t • (v - r.baseChange k u) ∈ B :=
        B.add_mem ht (B.smul_mem t hu')
      rw [smul_sub, sub_add_sub_cancel] at h'
      rw [map_smul]
      exact h'
    obtain ⟨b,hb⟩ := h
    exact ⟨t • u,b,by rw [map_smul,hu,smul_zero],by rw [hb,add_sub_cancel]⟩
  obtain ⟨c,hc,H⟩ := liftFace p d e i j r s dd ji comm inj surj
  obtain ⟨a,b,ha,hab⟩ := H y hy
  refine ⟨a,ha,fun h => nz ?_⟩
  have h' : algebraMap A k c • v ∈ B := by
    have hb : (1 : k) ⊗ₜ[A] i b ∈ B := ⟨(1 : k) ⊗ₜ[A] b, rfl⟩
    have hh : (1 : k) ⊗ₜ[A] r a + (1 : k) ⊗ₜ[A] i b ∈ B := B.add_mem h hb
    rw [← TensorProduct.tmul_add,hab,TensorProduct.tmul_smul] at hh
    rw [IsScalarTower.algebraMap_smul]
    exact hh
  have hne : algebraMap A k c ≠ 0 := mt Ideal.algebraMap_residueField_eq_zero.mp hc
  simpa only [inv_smul_smul₀ hne] using B.smul_mem (algebraMap A k c)⁻¹ h'
end

theorem concreteFaces (k : Type u) [Field k] : Faces (operations k) := by
  apply faces (canonical k) (functorial k)
  intro X Y hx hy
  obtain ⟨I,o,fin,A,B,p⟩ := Grid.exists_rectangular hx hy
  obtain ⟨f,hf,he⟩ := Grid.comparison A B p hx hy
  exact (Grid.external_grid hx hy A B (Grid.rectangles A B p)
    (fun _ => inf_le_left) (fun _ => inf_le_right) f he hf 1).2

theorem face_detect {k : Type u} [Field k] {X Y : SchemeOverRing k}
    (hx : Good X) (hy : Good Y) (x : point k ⟶ X) (y : point k ⟶ Y)
    (a : H (pair X Y) 1)
    (hl : (operations k).pull (faceL X Y y) 1 a = 0)
    (hr : (operations k).pull (faceR X Y x) 1 a = 0) : a = 0 := by
  obtain ⟨E,hE,_⟩ := concreteFaces k X Y hx hy x y
  apply E.injective
  rw [hE,hl,hr,map_zero]
  rfl


open HomologicalComplex
section
variable {k : Type u} [Field k] {X Y : SchemeOverRing k}
    {I : Type u} [LinearOrder I] [Fintype I]

lemma atlas_pull (hx : Good X) (hy : Good Y) (f : X ⟶ Y)
    (S : Atlas X I) (T : Atlas Y I) (l : ∀ i, S.opens i ≤ f.left ⁻¹ᵁ T.opens i)
    (n : ℕ) (a : H Y n) :
    (S.cover hx |>.e n).hom ((operations k).pull f n a) =
      homologyMap (pullComplex f S.opens T.opens l) n ((T.cover hy |>.e n).hom a) := by
  let F := pullComplex f S.opens T.opens l
  obtain ⟨w,hw⟩ := rep_exists (T.cover hy) a
  obtain ⟨v,hv,ev⟩ := pull_matches hx hy f S T l n a w hw
  obtain ⟨z,rfl,hz⟩ := hw
  obtain ⟨b,hb,hb'⟩ := hv
  have he : b = cyclesMap F n z := by
    apply (ModuleCat.mono_iff_injective ((C X S.opens).iCycles n)).mp inferInstance
    have h : (C X S.opens).iCycles n (cyclesMap F n z) =
        F.f n ((C Y T.opens).iCycles n z) :=
      DFunLike.congr_fun (congrArg (fun m => m.hom) (cyclesMap_i F n)) z
    erw [h,hb]
    exact funext ev
  subst b
  rw [← hb',← hz]
  exact (DFunLike.congr_fun (congrArg (fun m => m.hom) (homologyπ_naturality F n)) z).symm

theorem atlas_detect (hx : Good X) (hy : Good Y) (x : point k ⟶ X) (y : point k ⟶ Y)
    (S : Atlas X I) (T : Atlas Y I) (U : Atlas (pair X Y) I)
    (l : ∀ i, S.opens i ≤ (faceL X Y y).left ⁻¹ᵁ U.opens i)
    (r : ∀ i, T.opens i ≤ (faceR X Y x).left ⁻¹ᵁ U.opens i)
    (a : (C (pair X Y) U.opens).homology 1)
    (hl : homologyMap (pullComplex (faceL X Y y) S.opens U.opens l) 1 a = 0)
    (hr : homologyMap (pullComplex (faceR X Y x) T.opens U.opens r) 1 a = 0) : a = 0 := by
  obtain ⟨b,rfl⟩ := ((U.cover (.prod hx hy)).e 1).toLinearEquiv.surjective a
  have h : b = 0 := by
    apply face_detect hx hy x y
    · apply ((S.cover hx).e 1).toLinearEquiv.injective
      rw [map_zero]
      exact (atlas_pull hx (.prod hx hy) _ S U l 1 b).trans hl
    · apply ((T.cover hy).e 1).toLinearEquiv.injective
      rw [map_zero]
      exact (atlas_pull hy (.prod hx hy) _ T U r 1 b).trans hr
  rw [h,map_zero]
end

open SchemeFoundations.LineBundleSpecs (Section nonvanishing sectionMap restrictSection)

theorem shrink {X T : Scheme.{u}} (p : X ⟶ T) [IsProper p] (b : T)
    {M : X.Modules} {V : X.Opens} (s : Section M V)
    (hs : ∀ z : p.fiber b, p.fiberι b z ∈ nonvanishing s) :
    ∃ U : T.Opens, b ∈ U ∧ Nonempty ((modulePullback (p ⁻¹ᵁ U).ι).obj M ≅ unit _) := by
  let Z := (nonvanishing s : Set X)ᶜ
  let U : T.Opens := ⟨(p '' Z)ᶜ,(p.isClosedMap Z (nonvanishing s).isOpen.isClosed_compl).isOpen_compl⟩
  have h : p ⁻¹ᵁ U ≤ nonvanishing s := by
    intro x hx
    by_contra hn
    exact hx ⟨x,hn,rfl⟩
  refine ⟨U,?_,?_⟩
  · rintro ⟨x,hx,he⟩
    have hm : x ∈ Set.range (p.fiberι b) := by
      rw [p.range_fiberι]
      exact he
    obtain ⟨z,rfl⟩ := hm
    exact hx (hs z)
  · have le := SchemeFoundations.LineBundles.nonvanishingLe X M V s
    have := SchemeFoundations.LineBundles.nonvanishingTrivializes X M V s le
    exact ⟨(Scheme.Modules.restrictFunctorIsoPullback (p ⁻¹ᵁ U).ι).symm.app M ≪≫
      SchemeFoundations.LineBundles.restrictFrame h
        (asIso (sectionMap (restrictSection (homOfLE le) s))).symm⟩

section
variable {k : Type u} [CommRing k] {K L R : CochainComplex (ModuleCat.{u} k) ℤ}

lemma integerCycle (i : ℤ) (x : K.X i) (hx : K.d i (i+1) x = 0) :
    ∃ z, K.iCycles i z = x := by
  have h : (K.sc i).g.hom x = 0 := by
    change K.d i ((ComplexShape.up ℤ).next i) x = 0
    rwa [(ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel i (i+1) from rfl)]
  let y : LinearMap.ker (K.sc i).g.hom := ⟨x,h⟩
  exact ⟨(K.sc i).moduleCatCyclesIso.inv y, DFunLike.congr_fun
    (congrArg (fun f => f.hom) (K.sc i).moduleCatCyclesIso_inv_iCycles) y⟩

lemma integerBoundary (i : ℤ) (z : K.cycles (i+1)) :
    K.homologyπ (i+1) z = 0 ↔ ∃ a, K.d i (i+1) a = K.iCycles (i+1) z := by
  have e : K.homologyι (i+1) (K.homologyπ (i+1) z) =
      K.pOpcycles (i+1) (K.iCycles (i+1) z) :=
    DFunLike.congr_fun (congrArg (fun f => f.hom) (K.homology_π_ι (i+1))) z
  constructor
  · intro h
    rw [h,map_zero] at e
    have H := ((K.sc (i+1)).moduleCat_pOpcycles_eq_zero_iff _).mp e.symm
    change ∃ a, K.d ((ComplexShape.up ℤ).prev (i+1)) (i+1) a = K.iCycles (i+1) z at H
    rwa [(ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel i (i+1) from rfl)] at H
  · rintro ⟨a,ha⟩
    apply (ModuleCat.mono_iff_injective (K.homologyι (i+1))).mp inferInstance
    rw [map_zero,e,← ha]
    exact DFunLike.congr_fun (congrArg (fun f => f.hom) (K.d_pOpcycles i (i+1))) a

lemma mapsToBoundary (f : K ⟶ L) (i : ℤ) (z : K.cycles (i+1))
    (y : L.X i) (h : f.f (i+1) (K.iCycles (i+1) z) = L.d i (i+1) y) :
    homologyMap f (i+1) (K.homologyπ (i+1) z) = 0 := by
  have e : homologyMap f (i+1) (K.homologyπ (i+1) z) =
      L.homologyπ (i+1) (cyclesMap f (i+1) z) :=
    DFunLike.congr_fun (congrArg (fun m => m.hom) (homologyπ_naturality f (i+1))) z
  rw [e,integerBoundary]
  exact ⟨y,h.symm.trans (DFunLike.congr_fun
    (congrArg (fun m => m.hom) (cyclesMap_i f (i+1))) z).symm⟩

lemma detectCycle (f : K ⟶ L) (g : K ⟶ R)
    (h : ∀ a, homologyMap f 1 a = 0 → homologyMap g 1 a = 0 → a = 0)
    (x : K.X 1) (y : L.X 0) (w : R.X 0) (hx : K.d 1 2 x = 0)
    (hy : f.f 1 x = L.d 0 1 y) (hw : g.f 1 x = R.d 0 1 w) :
    ∃ a, K.d 0 1 a = x := by
  obtain ⟨z,rfl⟩ := integerCycle 1 x hx
  exact (integerBoundary (K := K) 0 z).mp
    (h _ (mapsToBoundary f 0 z y hy) (mapsToBoundary g 0 z w hw))
end

section
variable {k : Type u} [Field k] {K L R C D E : CochainComplex (ModuleCat.{u} k) ℤ}

lemma zeroAcrossSquare (f : K ⟶ L) (a : K ⟶ C) (b : L ⟶ D) (t : C ⟶ D)
    (w : Nonempty (Homotopy (f ≫ b) (a ≫ t))) (x : K.homology 1)
    (hx : homologyMap f 1 x = 0) :
    homologyMap t 1 (homologyMap a 1 x) = 0 := by
  obtain ⟨w⟩ := w
  have he := w.homologyMap_eq 1
  rw [homologyMap_comp,homologyMap_comp] at he
  change (homologyMap a 1 ≫ homologyMap t 1) x = 0
  rw [← he,ModuleCat.comp_apply,hx,map_zero]

lemma modelDetect (f : K ⟶ L) (g : K ⟶ R)
    (a : K ⟶ C) [QuasiIso a] (b : L ⟶ D) (c : R ⟶ E)
    (t : C ⟶ D) (u : C ⟶ E)
    (w : Nonempty (Homotopy (f ≫ b) (a ≫ t)))
    (v : Nonempty (Homotopy (g ≫ c) (a ≫ u)))
    (h : ∀ x, homologyMap t 1 x = 0 → homologyMap u 1 x = 0 → x = 0)
    (x : K.X 1) (y : L.X 0) (z : R.X 0) (hx : K.d 1 2 x = 0)
    (hy : f.f 1 x = L.d 0 1 y) (hz : g.f 1 x = R.d 0 1 z) :
    ∃ m, K.d 0 1 m = x := by
  refine detectCycle f g ?_ x y z hx hy hz
  intro m hm hn
  apply (ModuleCat.mono_iff_injective (homologyMap a 1)).mp inferInstance
  rw [map_zero]
  exact h _ (zeroAcrossSquare f a b t w m hm) (zeroAcrossSquare g a c u v m hn)
end

section Products
variable {A M N P Q U : Type u} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
    [AddCommGroup U] [Module A U] (k : Type u) [Field k] [Algebra A k]

local notation "sep" => TensorProduct.prodRight A k k _ _

lemma tensorPair (f : M →ₗ[A] N) (g : M →ₗ[A] P) (x : k ⊗[A] M) :
    sep ((f.prod g).baseChange k x) = (f.baseChange k x, g.baseChange k x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]; rfl

lemma tensorProdMap (f : M →ₗ[A] N) (g : P →ₗ[A] Q) (x : k ⊗[A] (M × P)) :
    sep ((f.prodMap g).baseChange k x) =
      (f.baseChange k (sep x).1, g.baseChange k (sep x).2) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add x y hx hy =>
    rw [map_add,map_add,hx,hy,map_add,Prod.fst_add,Prod.snd_add,map_add,map_add]
    rfl

def augment (g : P →ₗ[A] Q) (z : Q) : P × A →ₗ[A] Q :=
  g.coprod (LinearMap.toSpanSingleton A Q z)

def SpansCycles (g : P →ₗ[A] Q) (j : Q →ₗ[A] U) (z : Q) : Prop :=
  ∀ w, j.baseChange k w = 0 → ∃ t : k,
    w - t • ((1 : k) ⊗ₜ[A] z) ∈ LinearMap.range (g.baseChange k)

lemma augmented_surj (g : P →ₗ[A] Q) (j : Q →ₗ[A] U) (z : Q)
    (h : SpansCycles k g j z) (w : k ⊗[A] Q) (hw : j.baseChange k w = 0) :
    ∃ v, (augment g z).baseChange k v = w := by
  obtain ⟨t,v,hv⟩ := h w hw
  let l := LinearMap.inl A P A
  have hl : augment g z ∘ₗ l = g := by ext; simp [augment,l]
  have H := congrArg (LinearMap.baseChange k) hl
  rw [LinearMap.baseChange_comp] at H
  refine ⟨l.baseChange k v + t • ((1 : k) ⊗ₜ[A] ((0,1) : P × A)),?_⟩
  have he : (augment g z).baseChange k (l.baseChange k v) = g.baseChange k v :=
    DFunLike.congr_fun H v
  rw [map_add,he,hv,map_smul,LinearMap.baseChange_tmul]
  simp [augment]

lemma augmentedRange (f : M →ₗ[A] N) (g : P →ₗ[A] Q) (j : Q →ₗ[A] U) (z : Q)
    (h : SpansCycles k g j z) (w : k ⊗[A] (N × Q)) (hw : j.baseChange k (sep w).2 = 0) :
    w ∈ LinearMap.range ((f.prodMap (augment g z)).baseChange k) ↔
      (sep w).1 ∈ LinearMap.range (f.baseChange k) := by
  constructor
  · rintro ⟨v,rfl⟩
    rw [tensorProdMap]
    exact ⟨_,rfl⟩
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb⟩ := augmented_surj k g j z h _ hw
    obtain ⟨v,hv⟩ := (TensorProduct.prodRight A k k M (P × A)).surjective (a,b)
    refine ⟨v,(TensorProduct.prodRight A k k N Q).injective ?_⟩
    rw [tensorProdMap,hv]
    exact Prod.ext ha hb

end Products

open SchemeFoundations.PerfectComplex (Cochain BoundedFiniteProjective)
section Models
variable {A : Type u} [CommRing A] {K L R : Cochain A}

lemma dd_apply (K : Cochain A) (i j l : ℤ) (x : K.X i) : K.d j l (K.d i j x) = 0 :=
  DFunLike.congr_fun (congrArg (fun m => m.hom) (K.d_comp_d i j l)) x

lemma comm_apply (f : K ⟶ L) (i j : ℤ) (x : K.X i) :
    f.f j (K.d i j x) = L.d i j (f.f i x) :=
  DFunLike.congr_fun (congrArg (fun m => m.hom) (f.comm i j).symm) x

/-- A degree-zero frame represented by a cycle of the original model. -/
def FrameCycle (k : Type u) [Field k] [Algebra A k] (L : Cochain A) (y : L.X 0) : Prop :=
  L.d 0 1 y = 0 ∧ SpansCycles k (L.d (-1) 0).hom (L.d 0 1).hom y ∧
    (1 : k) ⊗ₜ[A] y ∉ LinearMap.range ((L.d (-1) 0).hom.baseChange k)

def JointDetection (k : Type u) [Field k] [Algebra A k] (f : K ⟶ L) (g : K ⟶ R) : Prop :=
  ∀ x y z, (K.d 1 2).hom.baseChange k x = 0 →
    (f.f 1).hom.baseChange k x = (L.d 0 1).hom.baseChange k y →
    (g.f 1).hom.baseChange k x = (R.d 0 1).hom.baseChange k z →
    ∃ a, (K.d 0 1).hom.baseChange k a = x

def HitsFrame (k : Type u) [Field k] [Algebra A k] (f : K ⟶ L) (y : L.X 0) : Prop :=
  ∃ a, (K.d 0 1).hom.baseChange k a = 0 ∧
    (1 : k) ⊗ₜ[A] y - (f.f 0).hom.baseChange k a ∈
      LinearMap.range ((L.d (-1) 0).hom.baseChange k)

lemma tensorComm (k : Type u) [Field k] [Algebra A k] (f : K ⟶ L)
    (a : k ⊗[A] K.X 0) (ha : (K.d 0 1).hom.baseChange k a = 0) :
    (L.d 0 1).hom.baseChange k ((f.f 0).hom.baseChange k a) = 0 := by
  have h : (L.d 0 1).hom ∘ₗ (f.f 0).hom = (f.f 1).hom ∘ₗ (K.d 0 1).hom :=
    LinearMap.ext fun x => (comm_apply f 0 1 x).symm
  have H := congrArg (LinearMap.baseChange k) h
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at H
  exact (DFunLike.congr_fun H a).trans (by rw [LinearMap.comp_apply,ha,map_zero])

set_option maxHeartbeats 1200000 in
theorem liftPair (p : PrimeSpectrum A) (f : K ⟶ L) (g : K ⟶ R)
    (hK : BoundedFiniteProjective K) (hL : BoundedFiniteProjective L)
    (hR : BoundedFiniteProjective R) (y : L.X 0) (z : R.X 0)
    (hy : FrameCycle p.asIdeal.ResidueField L y)
    (hz : FrameCycle p.asIdeal.ResidueField R z)
    (inj : JointDetection p.asIdeal.ResidueField f g)
    (pre : HitsFrame p.asIdeal.ResidueField f y) :
    let k := p.asIdeal.ResidueField
    ∃ a, K.d 0 1 a = 0 ∧
      (1 : k) ⊗ₜ[A] f.f 0 a ∉ LinearMap.range ((L.d (-1) 0).hom.baseChange k) := by
  let k := p.asIdeal.ResidueField
  let i := (L.d (-1) 0).hom.prodMap (augment (R.d (-1) 0).hom z)
  let j := (L.d 0 1).hom.prodMap (R.d 0 1).hom
  let r := (f.f 0).hom.prod (g.f 0).hom
  let s := (f.f 1).hom.prod (g.f 1).hom
  let v : L.X 0 × R.X 0 := (y,0)
  let E := TensorProduct.prodRight A k k (L.X 0) (R.X 0)
  have hji : ∀ a, j (i a) = 0 := by
    rintro ⟨a,b,c⟩
    change (L.d 0 1 (L.d (-1) 0 a), R.d 0 1 (R.d (-1) 0 b + c • z)) = (0,0)
    rw [dd_apply,map_add,dd_apply,map_smul,hz.1,smul_zero,add_zero]
  have hc : ∀ a, s ((K.d 0 1).hom a) = j (r a) :=
    fun a => Prod.ext (comm_apply f 0 1 a) (comm_apply g 0 1 a)
  have hin : ∀ x w, (K.d 1 2).hom.baseChange k x = 0 →
      s.baseChange k x = j.baseChange k w → ∃ a, (K.d 0 1).hom.baseChange k a = x := by
    intro x w hx hw
    have h := congrArg (TensorProduct.prodRight A k k (L.X 1) (R.X 1)) hw
    unfold s j at h
    rw [tensorPair,tensorProdMap] at h
    exact inj x (E w).1 (E w).2 hx (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hv : j v = 0 := Prod.ext hy.1 (map_zero (R.d 0 1).hom)
  have ev : E ((1 : k) ⊗ₜ[A] v) = ((1 : k) ⊗ₜ[A] y,0) := by simp [E,v]
  have rangeI (w) (hw : (R.d 0 1).hom.baseChange k (E w).2 = 0) :
      w ∈ LinearMap.range (i.baseChange k) ↔
        (E w).1 ∈ LinearMap.range ((L.d (-1) 0).hom.baseChange k) :=
    augmentedRange k _ _ _ _ hz.2.1 w hw
  have span : SpansCycles k i j v := by
    intro w hw
    have h := congrArg (TensorProduct.prodRight A k k (L.X 1) (R.X 1)) hw
    unfold j at h
    rw [tensorProdMap,map_zero,Prod.mk_eq_zero] at h
    obtain ⟨t,ht⟩ := hy.2.1 (E w).1 h.1
    refine ⟨t,(rangeI _ ?_).mpr ?_⟩
    · rw [map_sub,map_smul,ev,Prod.snd_sub,Prod.smul_snd,smul_zero,sub_zero]
      exact h.2
    · rw [map_sub,map_smul,ev,Prod.fst_sub,Prod.smul_fst]
      exact ht
  have nz : (1 : k) ⊗ₜ[A] v ∉ LinearMap.range (i.baseChange k) := by
    rw [rangeI _ (by rw [ev]; exact map_zero _),ev]
    exact hy.2.2
  have er (a) : E (r.baseChange k a) =
      ((f.f 0).hom.baseChange k a,(g.f 0).hom.baseChange k a) := tensorPair k _ _ _
  have hp : ∃ u, (K.d 0 1).hom.baseChange k u = 0 ∧
      (1 : k) ⊗ₜ[A] v - r.baseChange k u ∈ LinearMap.range (i.baseChange k) := by
    obtain ⟨u,hu,he⟩ := pre
    refine ⟨u,hu,(rangeI _ ?_).mpr ?_⟩
    · rw [map_sub,ev,er,Prod.snd_sub,zero_sub,map_neg,tensorComm k g u hu,neg_zero]
    · rw [map_sub,ev,er,Prod.fst_sub]
      exact he
  have := (hK.2 0).1
  obtain ⟨_,_⟩ := hK.2 1
  have := (hK.2 2).2
  have := (hL.2 (-1)).1
  have := (hR.2 (-1)).1
  obtain ⟨_,_⟩ := hL.2 0
  obtain ⟨_,_⟩ := hR.2 0
  have := (hL.2 1).2
  have := (hR.2 1).2
  obtain ⟨a,ha,hn⟩ := liftGenerator p (K.d 0 1).hom (K.d 1 2).hom i j r s
    (dd_apply K 0 1 2) hji hc hin v hv span nz hp
  refine ⟨a,ha,fun he => hn ((rangeI _ ?_).mpr he)⟩
  exact tensorComm k g ((1 : k) ⊗ₜ[A] a) (by rw [LinearMap.baseChange_tmul,ha,TensorProduct.tmul_zero])
end Models

section Classes
variable {A : Type u} [CommRing A] {K L : Cochain A}

def Represents (K : Cochain A) (x : K.X 0) (a : K.homology 0) : Prop :=
  ∃ z, K.iCycles 0 z = x ∧ K.homologyπ 0 z = a

lemma represents_of_closed {x : K.X 0} (hx : K.d 0 1 x = 0) :
    ∃ a, Represents K x a := by
  obtain ⟨z,hz⟩ := integerCycle 0 x hx
  exact ⟨_,z,hz,rfl⟩

lemma represents_of_class (a : K.homology 0) : ∃ x, Represents K x a := by
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ 0)).mp inferInstance a
  exact ⟨_,z,rfl,hz⟩

variable {x y : K.X 0} {a b : K.homology 0}

lemma Represents.closed (h : Represents K x a) : K.d 0 1 x = 0 := by
  obtain ⟨z,rfl,_⟩ := h
  exact ConcreteCategory.congr_hom (K.iCycles_d 0 1) z

lemma Represents.map (h : Represents K x a) (f : K ⟶ L) :
    Represents L (f.f 0 x) (homologyMap f 0 a) := by
  obtain ⟨z,rfl,rfl⟩ := h
  exact ⟨cyclesMap f 0 z, ConcreteCategory.congr_hom (cyclesMap_i f 0) z,
    (ConcreteCategory.congr_hom (homologyπ_naturality f 0) z).symm⟩

lemma Represents.smul (h : Represents K x a) (t : A) : Represents K (t • x) (t • a) := by
  obtain ⟨z,rfl,rfl⟩ := h
  exact ⟨t • z,by rw [map_smul],by rw [map_smul]⟩

lemma Represents.sub (h : Represents K x a) (h' : Represents K y b) :
    Represents K (x-y) (a-b) := by
  obtain ⟨z,rfl,rfl⟩ := h
  obtain ⟨w,rfl,rfl⟩ := h'
  exact ⟨z-w,by rw [map_sub],by rw [map_sub]⟩

lemma Represents.zero (h : Represents K x a) :
    a = 0 ↔ x ∈ LinearMap.range (K.d (-1) 0).hom := by
  obtain ⟨z,rfl,rfl⟩ := h
  have H := integerBoundary (K := K) (-1)
  rw [neg_add_cancel] at H
  exact H z

lemma Represents.unique (h : Represents K x a) (h' : Represents K x b) : a = b := by
  rw [← sub_eq_zero,(h.sub h').zero,sub_self]
  exact Submodule.zero_mem _

lemma Represents.rawLift {y' : L.X 0} {b' : L.homology 0} (h : Represents L y' b') (f : K ⟶ L) [QuasiIso f]
    (neg : CategoryTheory.Limits.IsZero (L.X (-1))) :
    ∃ x, K.d 0 1 x = 0 ∧ f.f 0 x = y' := by
  obtain ⟨a,ha⟩ := (ModuleCat.epi_iff_surjective (homologyMap f 0)).mp inferInstance b'
  obtain ⟨x,hx⟩ := represents_of_class a
  have he := ((hx.map f).sub h).zero.mp (sub_eq_zero.mpr ha)
  obtain ⟨w,hw⟩ := he
  have h0 : L.d (-1) 0 = 0 := neg.eq_of_src _ _
  refine ⟨x,hx.closed,sub_eq_zero.mp ?_⟩
  exact hw.symm.trans (ConcreteCategory.congr_hom h0 w)
end Classes

section Specialization
variable {A k : Type u} [CommRing A] [Field k] (φ : A →+* k)
    {K L : Cochain A}

abbrev extC := (ModuleCat.extendScalars.{u,u,u} φ).mapHomologicalComplex (.up ℤ)

def reduce (K : Cochain A) (x : K.X 0) : ((extC φ).obj K).X 0 :=
  let := φ.toAlgebra
  (1 : k) ⊗ₜ[A] x

lemma reduce_map (f : K ⟶ L) (x : K.X 0) :
    ((extC φ).map f).f 0 (reduce φ K x) = reduce φ L (f.f 0 x) := rfl

lemma reduce_closed {x : K.X 0} (h : K.d 0 1 x = 0) :
    ((extC φ).obj K).d 0 1 (reduce φ K x) = 0 := by
  let := φ.toAlgebra
  change (1 : k) ⊗ₜ[A] (K.d 0 1 x) = 0
  rw [h,TensorProduct.tmul_zero]

def FrameClass (K : Cochain A) (y : K.X 0) : Prop :=
  K.d 0 1 y = 0 ∧ ∃ a, Represents ((extC φ).obj K) (reduce φ K y) a ∧
    a ≠ 0 ∧ ∀ b, ∃ t : k, b = t • a

lemma pullFrameClass (f : K ⟶ L) [QuasiIso ((extC φ).map f)] (x : K.X 0)
    (hx : K.d 0 1 x = 0) (h : FrameClass φ L (f.f 0 x)) : FrameClass φ K x := by
  obtain ⟨a,ha⟩ := represents_of_closed (K := (extC φ).obj K) (reduce_closed φ hx)
  obtain ⟨_,b,hb,hne,hs⟩ := h
  have e := ha.map ((extC φ).map f)
  rw [reduce_map] at e
  have he := e.unique hb
  subst b
  refine ⟨hx,a,ha,fun hz => hne (by rw [hz,map_zero]),fun c => ?_⟩
  obtain ⟨t,ht⟩ := hs (homologyMap ((extC φ).map f) 0 c)
  refine ⟨t,(ModuleCat.mono_iff_injective (homologyMap ((extC φ).map f) 0)).mp inferInstance ?_⟩
  rw [map_smul]
  exact ht

lemma frame_of_class [Algebra A k] (y : K.X 0) (h : FrameClass (algebraMap A k) K y) :
    FrameCycle k K y := by
  let ψ := algebraMap A k
  have H : letI := ψ.toAlgebra; FrameCycle k K y := by
    let := ψ.toAlgebra
    obtain ⟨hy,a,ha,hne,hs⟩ := h
    refine ⟨hy,?_,mt ha.zero.mpr hne⟩
    intro w hw
    obtain ⟨b,hb⟩ := represents_of_closed (K := (extC ψ).obj K) (x := w) hw
    obtain ⟨t,ht⟩ := hs b
    exact ⟨t,(hb.sub (ha.smul t)).zero.mp (sub_eq_zero.mpr ht)⟩
  exact (congrArg (fun alg : Algebra A k => letI := alg; FrameCycle k K y)
    (toAlgebra_algebraMap (R := A) (S := k))).mp H

lemma hits_of_surj [Algebra A k] (f : K ⟶ L) (y : L.X 0) (hy : L.d 0 1 y = 0)
    (hs : Function.Surjective (homologyMap ((extC (algebraMap A k)).map f) 0)) :
    HitsFrame k f y := by
  let ψ := algebraMap A k
  have H : letI := ψ.toAlgebra; HitsFrame k f y := by
    let := ψ.toAlgebra
    obtain ⟨b,hb⟩ := represents_of_closed (K := (extC ψ).obj L) (reduce_closed ψ hy)
    obtain ⟨a,ha⟩ := hs b
    obtain ⟨x,hx⟩ := represents_of_class a
    exact ⟨x,hx.closed,(hb.sub (hx.map ((extC ψ).map f))).zero.mp (sub_eq_zero.mpr ha.symm)⟩
  exact (congrArg (fun alg : Algebra A k => letI := alg; HitsFrame k f y)
    (toAlgebra_algebraMap (R := A) (S := k))).mp H
end Specialization

section Transfer
variable {A k : Type u} [CommRing A] [Field k] {K L R C D E : Cochain A}

lemma modelSurj {K L C D : Cochain k}
    (f : K ⟶ L) (a : K ⟶ C) (b : L ⟶ D) [QuasiIso a] [QuasiIso b]
    (t : C ⟶ D) (w : Nonempty (Homotopy (f ≫ b) (a ≫ t)))
    (h : Function.Surjective (homologyMap t 0)) :
    Function.Surjective (homologyMap f 0) := by
  intro y
  obtain ⟨x,hx⟩ := h (homologyMap b 0 y)
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective (homologyMap a 0)).mp inferInstance x
  obtain ⟨w⟩ := w
  have e := w.homologyMap_eq 0
  rw [homologyMap_comp,homologyMap_comp] at e
  refine ⟨z,(ModuleCat.mono_iff_injective (homologyMap b 0)).mp inferInstance ?_⟩
  change (homologyMap f 0 ≫ homologyMap b 0) z = _
  rw [e,ModuleCat.comp_apply,hz,hx]

lemma modelJoint [Algebra A k] (f : K ⟶ L) (g : K ⟶ R)
    (a : K ⟶ C) (b : L ⟶ D) (c : R ⟶ E) (t : C ⟶ D) (u : C ⟶ E)
    [QuasiIso ((extC (algebraMap A k)).map a)]
    (w : Nonempty (Homotopy ((extC (algebraMap A k)).map f ≫ (extC (algebraMap A k)).map b) ((extC (algebraMap A k)).map a ≫ (extC (algebraMap A k)).map t)))
    (v : Nonempty (Homotopy ((extC (algebraMap A k)).map g ≫ (extC (algebraMap A k)).map c) ((extC (algebraMap A k)).map a ≫ (extC (algebraMap A k)).map u)))
    (h : ∀ x, homologyMap ((extC (algebraMap A k)).map t) 1 x = 0 → homologyMap ((extC (algebraMap A k)).map u) 1 x = 0 → x = 0) :
    JointDetection k f g := by
  have H : letI := (algebraMap A k).toAlgebra; JointDetection k f g :=
    modelDetect _ _ ((extC (algebraMap A k)).map a) _ _ _ _ w v h
  exact (congrArg (fun alg : Algebra A k => letI := alg; JointDetection k f g)
    (toAlgebra_algebraMap (R := A) (S := k))).mp H

lemma toModelFrame [Algebra A k] (b : L ⟶ D) [QuasiIso b]
    [QuasiIso ((extC (algebraMap A k)).map b)]
    (hneg : CategoryTheory.Limits.IsZero (D.X (-1)))
    (h : ∃ y, FrameClass (algebraMap A k) D y) :
    ∃ y, FrameCycle k L y := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨_,hrep⟩ := represents_of_closed (K := D) hy.1
  obtain ⟨x,hx,he⟩ := hrep.rawLift b hneg
  subst y
  exact ⟨x,frame_of_class x (pullFrameClass _ b x hx hy)⟩

def LiftsSection (φ : A →+* k) (C : Cochain A) : Prop :=
  ∃ x, C.d 0 1 x = 0 ∧ ∃ a, Represents ((extC φ).obj C) (reduce φ C x) a ∧ a ≠ 0

lemma toRawLift [Algebra A k] (f : K ⟶ L) (a : K ⟶ C)
    [QuasiIso ((extC (algebraMap A k)).map a)]
    (x : K.X 0) (hx : K.d 0 1 x = 0)
    (hn : (1 : k) ⊗ₜ[A] f.f 0 x ∉ LinearMap.range ((L.d (-1) 0).hom.baseChange k)) :
    LiftsSection (algebraMap A k) C := by
  let φ := algebraMap A k
  let F := extC φ
  have hn' : reduce φ L (f.f 0 x) ∉ LinearMap.range (((F.obj L).d (-1) 0).hom) := by
    let Q (alg : Algebra A k) := letI := alg
                                (1 : k) ⊗ₜ[A] f.f 0 x ∉ LinearMap.range ((L.d (-1) 0).hom.baseChange k)
    exact (congrArg Q (toAlgebra_algebraMap (R := A) (S := k))).mpr hn
  obtain ⟨z,hz⟩ := represents_of_closed (K := F.obj K) (reduce_closed φ hx)
  have he := hz.map (F.map a)
  refine ⟨a.f 0 x,by rw [← comm_apply,hx,map_zero],_,he,fun h => hn' ?_⟩
  have h0 : z = 0 := (ModuleCat.mono_iff_injective (homologyMap (F.map a) 0)).mp
    inferInstance (h.trans (by rw [map_zero]))
  exact (hz.map (F.map f)).zero.mp (by rw [h0,map_zero])

/-- Translate lifting for perfect models to the raw complexes with no
negative terms. Only the first face needs surjectivity in degree zero. -/
theorem liftRaw (p : PrimeSpectrum A)
    (f : K ⟶ L) (g : K ⟶ R) (a : K ⟶ C) (b : L ⟶ D) (c : R ⟶ E)
    (t : C ⟶ D) (u : C ⟶ E)
    (hK : BoundedFiniteProjective K) (hL : BoundedFiniteProjective L)
    (hR : BoundedFiniteProjective R) [QuasiIso b] [QuasiIso c]
    (nd : CategoryTheory.Limits.IsZero (D.X (-1))) (ne : CategoryTheory.Limits.IsZero (E.X (-1))) :
    let φ := algebraMap A p.asIdeal.ResidueField
    let F := extC φ
    QuasiIso (F.map a) → QuasiIso (F.map b) → QuasiIso (F.map c) →
    Nonempty (Homotopy (F.map f ≫ F.map b) (F.map a ≫ F.map t)) →
    Nonempty (Homotopy (F.map g ≫ F.map c) (F.map a ≫ F.map u)) →
    (∃ y, FrameClass φ D y) → (∃ z, FrameClass φ E z) →
    Function.Surjective (homologyMap (F.map t) 0) →
    (∀ x, homologyMap (F.map t) 1 x = 0 → homologyMap (F.map u) 1 x = 0 → x = 0) →
    LiftsSection φ C := by
  intro φ F ha hb hc w v hd he hs hi
  let k := p.asIdeal.ResidueField
  obtain ⟨y,hy⟩ := toModelFrame (k := k) b nd hd
  obtain ⟨z,hz⟩ := toModelFrame (k := k) c ne he
  have inj := modelJoint (k := k) f g a b c t u w v hi
  have surj := modelSurj (F.map f) (F.map a) (F.map b) (F.map t) w hs
  obtain ⟨x,hx,hn⟩ := liftPair p f g hK hL hR y z hy hz inj
    (hits_of_surj (k := k) f y hy.1 surj)
  exact toRawLift (k := k) f a x hx hn
end Transfer

open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open Specs.GeoVolumeTwo.ModPerfect (faceMap)
open LinearAlgebraicGroups.Specs.OrderedCechComparison (intEmbedding)

section Affine
variable {A : CommRingCat.{u}} {X Y Z : Scheme.{u}}

lemma cechNegative (p : X ⟶ Spec A) {J : Type u} [LinearOrder J] (U : J → X.Opens)
    (M : X.Modules) : CategoryTheory.Limits.IsZero ((groundCech p U M).obj.X (-1)) :=
  (cechNat p U M).isZero_extend_X intEmbedding (-1) (by
    intro i
    rw [show intEmbedding.f i = (i : ℤ) by simp [intEmbedding]]
    omega)

open Specs.SchemeFoundations.CoherentModules (IsCoherent) in
set_option maxHeartbeats 1000000 in
theorem cechLift [IsNoetherianRing A] (p : X ⟶ Spec A) [IsProper p]
    (q : Y ⟶ Spec A) [IsProper q] (r : Z ⟶ Spec A) [IsProper r]
    (l : Y ⟶ X) [IsAffineHom l] (m : Z ⟶ X) [IsAffineHom m]
    (wl : l ≫ p = q) (wm : m ≫ p = r)
    {n : ℕ} (U : ULift.{u} (Fin n) → X.Opens) (hU : (⨆ j, U j) = ⊤)
    (ha : ∀ j, IsAffineOpen (U j)) (M : X.Modules)
    (hM : IsCoherent M) (hflat : RelativelyFlat p M) (b : PrimeSpectrum A) :
    let N := (modulePullback l).obj M
    let P := (modulePullback m).obj M
    let C := (groundCech p U M).obj
    let D := (groundCech q (pullCover l U) N).obj
    let E := (groundCech r (pullCover m U) P).obj
    let φ := algebraMap A b.asIdeal.ResidueField
    let t := (extC φ).map (faceMap p q l wl U M)
    let u := (extC φ).map (faceMap p r m wm U M)
    IsCoherent N → RelativelyFlat q N → IsCoherent P → RelativelyFlat r P →
    (∃ y, FrameClass φ D y) → (∃ z, FrameClass φ E z) →
    Function.Surjective (homologyMap t 0) →
    (∀ x, homologyMap t 1 x = 0 → homologyMap u 1 x = 0 → x = 0) →
    LiftsSection φ C := by
  intro N P C D E φ t u hn fn hp fp hd he hs hi
  obtain ⟨⟨K,a,hK⟩,⟨L,d,hL⟩,left⟩ := ModPerfect.faces p q l wl U hU ha M hM hflat hn fn
  obtain ⟨_,⟨R,e,hR⟩,right⟩ := ModPerfect.faces p r m wm U hU ha M hM hflat hp fp
  obtain ⟨f,_,hf⟩ := left K L a d hK hL
  obtain ⟨g,_,hg⟩ := right K R a e hK hR
  let ψ : A ⟶ CommRingCat.of b.asIdeal.ResidueField := CommRingCat.ofHom φ
  have := hL.2.1
  have := hR.2.1
  exact liftRaw b f g a d e (faceMap p q l wl U M) (faceMap p r m wm U M)
    hK.1 hL.1 hR.1 (cechNegative q (pullCover l U) N) (cechNegative r (pullCover m U) P)
    (hK.2.2 ψ) (hL.2.2 ψ) (hR.2.2 ψ) (hf ψ) (hg ψ) hd he hs hi
end Affine

section AtlasComparison
variable {k : Type u} [Field k] {X Y : SchemeOverRing k}
    {I : Type u} [LinearOrder I] [Fintype I]
    {K L R : Cochain k}

abbrev integralCech (S : Atlas X I) := (C X S.opens).extend intEmbedding

def atlasIso (hx : Good X) (S : Atlas X I) (e : K ≅ integralCech S) (n : ℕ) :
    K.homology (n : ℤ) ≅ H X n :=
  homologyMapIso e _ ≪≫ (C X S.opens).extendHomologyIso intEmbedding
    (show intEmbedding.f n = (n : ℤ) by simp [intEmbedding]) ≪≫ ((S.cover hx).e n).symm

def Compares (f : X ⟶ Y) (S : Atlas X I) (T : Atlas Y I)
    (l : ∀ i, S.opens i ≤ f.left ⁻¹ᵁ T.opens i) (a : K ≅ integralCech T)
    (b : L ≅ integralCech S) (t : K ⟶ L) :=
  t ≫ b.hom = a.hom ≫ extendMap (pullComplex f S.opens T.opens l) intEmbedding

lemma atlasIso_map (hx : Good X) (hy : Good Y) (f : X ⟶ Y)
    (S : Atlas X I) (T : Atlas Y I) (l : ∀ i, S.opens i ≤ f.left ⁻¹ᵁ T.opens i)
    (a : K ≅ integralCech T) (b : L ≅ integralCech S) (t : K ⟶ L)
    (w : Compares f S T l a b t) (n : ℕ) (x : K.homology (n : ℤ)) :
    (atlasIso hx S b n).hom (homologyMap t (n : ℤ) x) =
      (operations k).pull f n ((atlasIso hy T a n).hom x) := by
  let F := pullComplex f S.opens T.opens l
  have hn : intEmbedding.f n = (n : ℤ) := by simp [intEmbedding]
  let B := (C X S.opens).extendHomologyIso intEmbedding hn
  let A := (C Y T.opens).extendHomologyIso intEmbedding hn
  have e : homologyMap t (n : ℤ) ≫ homologyMap b.hom _ ≫ B.hom =
      homologyMap a.hom _ ≫ A.hom ≫ homologyMap F n := by
    rw [← Category.assoc,← homologyMap_comp,show t ≫ b.hom = _ from w,
      homologyMap_comp,Category.assoc]
    exact congrArg (homologyMap a.hom (n : ℤ) ≫ ·)
      (extendHomologyIso_hom_naturality F intEmbedding hn)
  apply ((S.cover hx).e n).toLinearEquiv.injective
  change (S.cover hx |>.e n).hom ((S.cover hx |>.e n).inv
      (B.hom (homologyMap b.hom _ (homologyMap t _ x)))) =
    (S.cover hx |>.e n).hom ((operations k).pull f n
      ((T.cover hy |>.e n).inv (A.hom (homologyMap a.hom _ x))))
  rw [Iso.inv_hom_id_apply,atlas_pull hx hy f S T l,Iso.inv_hom_id_apply]
  exact ConcreteCategory.congr_hom e x

lemma atlasSurj (hx : Good X) (hy : Good Y) (f : X ⟶ Y)
    (S : Atlas X I) (T : Atlas Y I) (l : ∀ i, S.opens i ≤ f.left ⁻¹ᵁ T.opens i)
    (a : K ≅ integralCech T) (b : L ≅ integralCech S) (t : K ⟶ L)
    (w : Compares f S T l a b t) : Function.Surjective (homologyMap t 0) := by
  intro z
  obtain ⟨r,hr⟩ := one_span hx ((atlasIso hx S b 0).hom z)
  obtain ⟨x,hx'⟩ := (atlasIso hy T a 0).toLinearEquiv.surjective (r • one hy)
  refine ⟨x,(atlasIso hx S b 0).toLinearEquiv.injective ?_⟩
  refine (atlasIso_map hx hy f S T l a b t w 0 x).trans ?_
  change (operations k).pull f 0 ((atlasIso hy T a 0).hom x) = (atlasIso hx S b 0).hom z
  rw [show (atlasIso hy T a 0).hom x = _ from hx',map_smul,pull_one hx hy,hr]

lemma atlasJoint (hx : Good X) (hy : Good Y) (x : point k ⟶ X) (y : point k ⟶ Y)
    (S : Atlas X I) (T : Atlas Y I) (U : Atlas (pair X Y) I)
    (l : ∀ i, S.opens i ≤ (faceL X Y y).left ⁻¹ᵁ U.opens i)
    (r : ∀ i, T.opens i ≤ (faceR X Y x).left ⁻¹ᵁ U.opens i)
    (a : K ≅ integralCech U) (b : L ≅ integralCech S) (c : R ≅ integralCech T)
    (t : K ⟶ L) (u : K ⟶ R)
    (w : Compares (faceL X Y y) S U l a b t) (v : Compares (faceR X Y x) T U r a c u)
    (z : K.homology 1) (ht : homologyMap t 1 z = 0) (hu : homologyMap u 1 z = 0) :
    z = 0 := by
  apply (atlasIso (.prod hx hy) U a 1).toLinearEquiv.injective
  rw [map_zero]
  apply face_detect hx hy x y
  · refine (atlasIso_map hx (.prod hx hy) _ S U l a b t w 1 z).symm.trans ?_
    erw [ht,map_zero]
  · refine (atlasIso_map hy (.prod hx hy) _ T U r a c u v 1 z).symm.trans ?_
    erw [hu,map_zero]
end AtlasComparison

section Comparison
open LinearAlgebraicGroups.Specs.OrderedCechComparison
variable {A B : CommRingCat.{u}} {X Y : Scheme.{u}}
    {J : Type u} [LinearOrder J]

lemma tensor_post (φ : A ⟶ B) (p : X ⟶ Spec A) (q : Y ⟶ Spec B) (a : Y ⟶ X)
    (wa : a ≫ p = q ≫ Spec.map φ) (U : J → X.Opens)
    {M : X.Modules} {N : Y.Modules} (α : M ⟶ (Scheme.Modules.pushforward a).obj N)
    (c : (extendComplex φ).obj (groundCech p U M).obj ⟶ (groundCech q (pullCover a U) N).obj)
    (hc : IsCechTensorComparison φ p q a wa U (F := M) (G := N) α c)
    {D : CochainComplex (ModuleCat.{u} B) ℕ} (f : cechNat q (pullCover a U) N ⟶ D)
    (n : ℕ) (hn : intEmbedding.f n = (n : ℤ)) :
    (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv ((cechNat p U M).X n) (D.X n)
      ((extension φ).map ((cechNat p U M).extendXIso intEmbedding hn).inv ≫
        (c ≫ extendMap f intEmbedding).f (n : ℤ) ≫ (D.extendXIso intEmbedding hn).hom) =
      (cechRestriction φ p q a wa U (F := M) (G := N) α).f n ≫
        (restriction φ).map (f.f n) := by
  rw [comp_f,extendMap_f _ _ hn]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [← Category.assoc (c.f _),← Category.assoc,Adjunction.homEquiv_naturality_right]
  exact congrArg (· ≫ (restriction φ).map (f.f n)) (hc n)

lemma tensor_unique (φ : A ⟶ B) (C : CochainComplex (ModuleCat.{u} A) ℕ)
    (D : CochainComplex (ModuleCat.{u} B) ℕ)
    (f g : (extendComplex φ).obj (C.extend intEmbedding) ⟶ D.extend intEmbedding)
    (h : ∀ (n : ℕ) (hn : intEmbedding.f n = (n : ℤ)),
      (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv (C.X n) (D.X n)
        ((extension φ).map (C.extendXIso intEmbedding hn).inv ≫ f.f (n : ℤ) ≫
          (D.extendXIso intEmbedding hn).hom) =
      (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv (C.X n) (D.X n)
        ((extension φ).map (C.extendXIso intEmbedding hn).inv ≫ g.f (n : ℤ) ≫
          (D.extendXIso intEmbedding hn).hom)) : f = g := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : 0 ≤ i
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    have hn : intEmbedding.f n = (n : ℤ) := by simp [intEmbedding]
    apply (cancel_mono (D.extendXIso intEmbedding hn).hom).mp
    apply (cancel_epi ((extension φ).map (C.extendXIso intEmbedding hn).inv)).mp
    exact ((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _).injective (h n hn)
  · exact (D.isZero_extend_X intEmbedding i (by
      intro n
      rw [show intEmbedding.f n = (n : ℤ) by simp [intEmbedding]]
      omega)).eq_of_tgt _ _

def coeffIso (q : Y ⟶ Spec B) (V : J → Y.Opens) {N P : Y.Modules} (e : N ≅ P) :
    (groundCech q V N).obj ≅ (groundCech q V P).obj :=
  (intEmbedding.extendFunctor _).mapIso ((sheafCechFunctor (X := Over.mk q) V).mapIso e)

lemma tensor_coeff (φ : A ⟶ B) (p : X ⟶ Spec A) (q : Y ⟶ Spec B) (a : Y ⟶ X)
    (wa : a ≫ p = q ≫ Spec.map φ) (U : J → X.Opens)
    {M : X.Modules} {N P : Y.Modules} (α : M ⟶ (Scheme.Modules.pushforward a).obj N)
    (c : (extendComplex φ).obj (groundCech p U M).obj ⟶ (groundCech q (pullCover a U) N).obj)
    (hc : IsCechTensorComparison φ p q a wa U (F := M) (G := N) α c) (e : N ≅ P) :
    IsCechTensorComparison φ p q a wa U (F := M) (G := P)
      (α ≫ (Scheme.Modules.pushforward a).map e.hom)
      (c ≫ (coeffIso q (pullCover a U) e).hom) := by
  intro n
  let f := (sheafCechFunctor (X := Over.mk q) (pullCover a U)).map e.hom
  refine (tensor_post φ p q a wa U α c hc f n (by simp [intEmbedding])).trans ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext t
  exact PresheafOfModules.naturality_apply e.hom.val
    (pullbackToIntersection (X := Over.mk p) (Y := Over.mk q) a U t).op
    (α.app (tupleOpen U t) (x t))
end Comparison

section Square
open SchemeFoundations.LineBundles (pullbackSection pullbackUnitIso)
open private SchemeFoundations.LineBundles.pullbackSection_map
  SchemeFoundations.LineBundles.pullbackSection_comp_hom
  SchemeFoundations.LineBundles.pullbackSection_comp
  SchemeFoundations.LineBundles.pullbackUnitIso_section
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open LinearAlgebraicGroups.Specs.OrderedCechComparison (tupleOpen pullbackToIntersection)
variable {X Y Z W : Scheme.{u}} {M : X.Modules}

def restrictIso (a : Z ⟶ X) (d : W ⟶ X) (f : W ⟶ Z) (h : d = f ≫ a)
    (e : (modulePullback a).obj M ≅ unit Z) : (modulePullback d).obj M ≅ unit W :=
  (Scheme.Modules.pullbackCongr h).app M ≪≫
    (Scheme.Modules.pullbackComp f a).symm.app M ≪≫
    (modulePullback f).mapIso e ≪≫ pullbackUnitIso f

lemma restrictIso_entry (a : Z ⟶ X) (d : W ⟶ X) (f : W ⟶ Z) (h : d = f ≫ a)
    (e : (modulePullback a).obj M ≅ unit Z) (U : X.Opens) (x : Section M U)
    (V : Z.Opens) (P : W.Opens) (i : V ⟶ a ⁻¹ᵁ U) (j : P ⟶ d ⁻¹ᵁ U)
    (l : P ≤ f ⁻¹ᵁ V) :
    W.presheaf.map j.op ((restrictIso a d f h e).hom.app (d ⁻¹ᵁ U) (pullbackSection d x)) =
      f.appLE V P l (Z.presheaf.map i.op (e.hom.app (a ⁻¹ᵁ U) (pullbackSection a x))) := by
  subst d
  have he : (restrictIso a (f ≫ a) f rfl e).hom.app ((f ≫ a) ⁻¹ᵁ U)
      (pullbackSection (f ≫ a) x) = f.app (a ⁻¹ᵁ U) (e.hom.app (a ⁻¹ᵁ U) (pullbackSection a x)) := by
    change (pullbackUnitIso f).hom.app _ (((Scheme.Modules.pullback f).map e.hom).app _
      (((Scheme.Modules.pullbackComp f a).inv.app M).app _ (pullbackSection (f ≫ a) x))) = _
    rw [SchemeFoundations.LineBundles.pullbackSection_comp]
    refine Eq.trans ?_ (SchemeFoundations.LineBundles.pullbackUnitIso_section f
      (a ⁻¹ᵁ U) (e.hom.app _ (pullbackSection a x)))
    exact congrArg (fun s => (pullbackUnitIso f).hom.app (f ⁻¹ᵁ (a ⁻¹ᵁ U)) s)
      (SchemeFoundations.LineBundles.pullbackSection_map f e.hom (a ⁻¹ᵁ U) (pullbackSection a x))
  rw [he,← CommRingCat.comp_apply,Scheme.Hom.map_appLE]
  rfl

def faceIso (l : Y ⟶ X) (a : Z ⟶ X) (b : W ⟶ Y) (f : W ⟶ Z)
    (h : b ≫ l = f ≫ a) (e : (modulePullback a).obj M ≅ unit Z) :
    (modulePullback b).obj ((modulePullback l).obj M) ≅ unit W :=
  (Scheme.Modules.pullbackComp b l).app M ≪≫ restrictIso a (b ≫ l) f h e

lemma faceIso_entry (l : Y ⟶ X) (a : Z ⟶ X) (b : W ⟶ Y) (f : W ⟶ Z)
    (h : b ≫ l = f ≫ a) (e : (modulePullback a).obj M ≅ unit Z)
    (U : X.Opens) (x : Section M U) (V : Z.Opens) (P : W.Opens)
    (i : V ⟶ a ⁻¹ᵁ U) (j : P ⟶ (b ≫ l) ⁻¹ᵁ U) (r : P ≤ f ⁻¹ᵁ V) :
    W.presheaf.map j.op ((faceIso l a b f h e).hom.app ((b ≫ l) ⁻¹ᵁ U)
      (pullbackSection b (pullbackSection l x))) =
      f.appLE V P r (Z.presheaf.map i.op (e.hom.app (a ⁻¹ᵁ U) (pullbackSection a x))) := by
  change W.presheaf.map j.op ((restrictIso a (b ≫ l) f h e).hom.app _
    (((Scheme.Modules.pullbackComp b l).hom.app M).app _
      (pullbackSection b (pullbackSection l x)))) = _
  rw [SchemeFoundations.LineBundles.pullbackSection_comp_hom]
  exact restrictIso_entry a _ f h e U x V P i j r
end Square

section FiberFace
open LinearAlgebraicGroups.Specs.OrderedCechComparison (tupleOpen pullbackToIntersection)
variable {A : CommRingCat.{u}} {X Y : Scheme.{u}} {k : Type u} [Field k]
    {Z W : SchemeOverRing k}

lemma faceLe (l : Y ⟶ X) (a : Z.left ⟶ X) (b : W.left ⟶ Y) (f : W ⟶ Z)
    (h : b ≫ l = f.left ≫ a) {J : Type u} (U : J → X.Opens) :
    ∀ i, pullCover b (pullCover l U) i ≤ f.left ⁻¹ᵁ pullCover a U i := by
  intro i
  change (b ≫ l) ⁻¹ᵁ U i ≤ (f.left ≫ a) ⁻¹ᵁ U i
  rw [h]

set_option maxHeartbeats 1600000 in
theorem tensorFace (φ : A ⟶ CommRingCat.of k) (p : X ⟶ Spec A)
    (q : Y ⟶ Spec A) [IsProper q] (l : Y ⟶ X) [IsAffineHom l] (wl : l ≫ p = q)
    (a : Z.left ⟶ X) (b : W.left ⟶ Y) (f : W ⟶ Z)
    (wa : a ≫ p = Z.hom ≫ Spec.map φ) (wb : IsPullback b W.hom q (Spec.map φ))
    (h : b ≫ l = f.left ≫ a)
    {n : ℕ} (U : ULift.{u} (Fin n) → X.Opens) (ha : ∀ j, IsAffineOpen (U j))
    (M : X.Modules) (hN : Specs.SchemeFoundations.CoherentModules.IsCoherent
      ((modulePullback l).obj M)) (e : (modulePullback a).obj M ≅ unit Z.left)
    (c : (extendComplex φ).obj (groundCech p U M).obj ≅
      (groundCech Z.hom (pullCover a U) ((modulePullback a).obj M)).obj)
    (hc : IsCechTensorComparison φ p Z.hom a wa U (F := M) (G := (modulePullback a).obj M)
      ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app M) c.hom) :
    ∃ d : (extendComplex φ).obj (groundCech q (pullCover l U) ((modulePullback l).obj M)).obj ≅
        (groundCech W.hom (pullCover b (pullCover l U)) (unit W.left)).obj,
      (extendComplex φ).map (faceMap p q l wl U M) ≫ d.hom =
        (c ≪≫ coeffIso Z.hom (pullCover a U) e).hom ≫
          extendMap (pullComplex f _ _ (faceLe l a b f h U)) intEmbedding := by
  let T : BaseExtension q φ := ⟨W.left,b,W.hom,wb⟩
  obtain ⟨d,_,hd⟩ := ModPerfect.faceSections p q l wl U ha M hN φ T
  let v := faceIso l a b f.left h e
  refine ⟨d ≪≫ coeffIso W.hom (pullCover b (pullCover l U)) v,?_⟩
  let α := (Scheme.Modules.pullbackPushforwardAdjunction l).unit.app M
  let β := (Scheme.Modules.pullbackPushforwardAdjunction b).unit.app ((modulePullback l).obj M)
  let γ := α ≫ (Scheme.Modules.pushforward l).map β ≫
    (Scheme.Modules.pushforwardComp b l).hom.app _
  have wa' : (b ≫ l) ≫ p = W.hom ≫ Spec.map φ := by rw [Category.assoc,wl,wb.w]
  have H := tensor_coeff φ p W.hom (b ≫ l) wa' U (M := M) γ _ hd v
  have G := tensor_coeff φ p Z.hom a wa U _ _ hc e
  rw [Iso.trans_hom,← Category.assoc]
  apply tensor_unique φ (cechNat p U M) (C W (pullCover b (pullCover l U)))
  intro i hi
  refine (H i).trans ?_
  refine Eq.trans ?_ (tensor_post φ p Z.hom a wa U _ _ G
    (pullComplex f _ _ (faceLe l a b f h U)) i hi).symm
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext t
  exact faceIso_entry l a b f.left h e (tupleOpen U t) (x t) _ _
    (pullbackToIntersection (X := Over.mk p) (Y := Z) a U t)
    (pullbackToIntersection (X := Over.mk p) (Y := W) (b ≫ l) U t)
    (tuple_le f _ _ (faceLe l a b f h U) t)
end FiberFace

section Augmentations
open LinearAlgebraicGroups.Specs.OrderedCechComparison (sectionAugmentation)
open LinearAlgebraicGroups.OrderedCechComparison (cechZeroAugmentation_closed
    cechZeroCycleAugmentation_isIso)
open private LinearAlgebraicGroups.OrderedCechComparison.cechZeroCycleAugmentation from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechComparison
variable {A : CommRingCat.{u}} {X : Scheme.{u}} {J : Type u} [LinearOrder J]
  (p : X ⟶ Spec A) (U : J → X.Opens) (M : X.Modules)

def zeroTerm {B : Type u} [CommRing B] (D : CochainComplex (ModuleCat.{u} B) ℕ) :
    (D.extend intEmbedding).X 0 ≅ D.X 0 :=
  D.extendXIso intEmbedding (show intEmbedding.f 0 = 0 by simp [intEmbedding])

lemma extendClosed {B : Type u} [CommRing B] (D : CochainComplex (ModuleCat.{u} B) ℕ)
    (x : (D.extend intEmbedding).X 0) :
    (D.extend intEmbedding).d 0 1 x = 0 ↔ D.d 0 1 ((zeroTerm D).hom x) = 0 := by
  let e := D.extendXIso intEmbedding (show intEmbedding.f 1 = 1 by simp [intEmbedding])
  rw [D.extend_d_eq intEmbedding (show intEmbedding.f 0 = 0 by simp [intEmbedding])
    (show intEmbedding.f 1 = 1 by simp [intEmbedding])]
  change e.inv (D.d 0 1 ((zeroTerm D).hom x)) = 0 ↔ _
  exact e.symm.toLinearEquiv.map_eq_zero_iff

def sectionCycle (x : Section M ⊤) : (groundCech p U M).obj.X 0 :=
  (zeroTerm (cechNat p U M)).inv (sectionAugmentation (X := Over.mk p) U M x)

lemma sectionCycle_closed (x : Section M ⊤) :
    (groundCech p U M).obj.d 0 1 (sectionCycle p U M x) = 0 := by
  apply (extendClosed (cechNat p U M) _).mpr
  unfold sectionCycle
  rw [Iso.inv_hom_id_apply]
  exact ConcreteCategory.congr_hom (cechZeroAugmentation_closed (Over.mk p) U M) x

lemma sectionCycle_surj (hU : (⨆ j, U j) = ⊤) (y : (groundCech p U M).obj.X 0)
    (hy : (groundCech p U M).obj.d 0 1 y = 0) :
    ∃ x : Section M ⊤, sectionCycle p U M x = y := by
  let K := cechNat p U M
  let u := sectionAugmentation (X := Over.mk p) U M
  let a := LinearAlgebraicGroups.OrderedCechComparison.cechZeroCycleAugmentation (Over.mk p) U M
  have ha : a ≫ K.iCycles 0 = u := K.liftCycles_i u 1
    ((ComplexShape.up ℕ).next_eq' (by decide)) (cechZeroAugmentation_closed (Over.mk p) U M)
  have : IsIso a := cechZeroCycleAugmentation_isIso (Over.mk p) U hU M
  have hw : (K.sc 0).g.hom ((zeroTerm K).hom y) = 0 := by
    change K.d 0 ((ComplexShape.up ℕ).next 0) _ = 0
    rw [(ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 0 1 by decide)]
    exact (extendClosed K y).mp hy
  let v : LinearMap.ker (K.sc 0).g.hom := ⟨_,hw⟩
  let z := (K.sc 0).moduleCatCyclesIso.inv v
  have hz : K.iCycles 0 z = (zeroTerm K).hom y :=
    ConcreteCategory.congr_hom (K.sc 0).moduleCatCyclesIso_inv_iCycles v
  obtain ⟨x,hx⟩ := (ModuleCat.epi_iff_surjective a).mp inferInstance z
  refine ⟨x,(zeroTerm K).toLinearEquiv.injective ?_⟩
  change (zeroTerm K).hom ((zeroTerm K).inv (u x)) = (zeroTerm K).hom y
  rw [Iso.inv_hom_id_apply,← ha,ModuleCat.comp_apply,hx,hz]
end Augmentations

section TensorSections
open LinearAlgebraicGroups.Specs.OrderedCechComparison (sectionAugmentation)
open LinearAlgebraicGroups.OrderedCechComparison (sectionAugmentation_pullback)
variable {A : CommRingCat.{u}} {X Y : Scheme.{u}} {k : Type u} [Field k]
    {J : Type u} [LinearOrder J]

lemma tensor_section (φ : A ⟶ CommRingCat.of k) (p : X ⟶ Spec A)
    (q : Y ⟶ Spec (CommRingCat.of k)) (a : Y ⟶ X)
    (wa : a ≫ p = q ≫ Spec.map φ) (U : J → X.Opens)
    {M : X.Modules} {N : Y.Modules} (α : M ⟶ (Scheme.Modules.pushforward a).obj N)
    (c : (extendComplex φ).obj (groundCech p U M).obj ⟶ (groundCech q (pullCover a U) N).obj)
    (hc : IsCechTensorComparison φ p q a wa U (F := M) (G := N) α c)
    (x : Section M ⊤) :
    c.f 0 (reduce φ.hom _ (sectionCycle p U M x)) =
      sectionCycle q (pullCover a U) N (α.app ⊤ x) := by
  let C := cechNat p U M
  let D := cechNat q (pullCover a U) N
  let v := sectionAugmentation (X := Over.mk p) U M x
  have h := ConcreteCategory.congr_hom (hc 0) v
  have e := ConcreteCategory.congr_hom
    (sectionAugmentation_pullback (X := Over.mk p) (Y := Over.mk q) φ.hom a wa U
      (F := M) (G := N) α) x
  apply (zeroTerm D).toLinearEquiv.injective
  change (zeroTerm D).hom _ = (zeroTerm D).hom ((zeroTerm D).inv _)
  rw [Iso.inv_hom_id_apply]
  exact h.trans e
end TensorSections

section FaceClass
variable {A : CommRingCat.{u}} {X : Scheme.{u}} {k : Type u} [Field k]
    {J : Type u} [LinearOrder J] [Fintype J] {Z : SchemeOverRing k}

lemma oneCycle_ne (hz : Good Z) (S : Atlas Z J) :
    sectionCycle Z.hom S.opens (unit Z.left) (1 : Γ(Z.left,⊤)) ≠ 0 := by
  intro h
  have he := (zeroTerm (C Z S.opens)).symm.toLinearEquiv.injective
    (show (zeroTerm (C Z S.opens)).symm.toLinearEquiv
      (LinearAlgebraicGroups.Specs.OrderedCechComparison.sectionAugmentation
        (X := Z) S.opens (unit Z.left) (1 : Γ(Z.left,⊤))) =
      (zeroTerm (C Z S.opens)).symm.toLinearEquiv 0 from h.trans (map_zero _).symm)
  have hr : Rep (S.cover hz) (0 : H Z 0) (0 : (C Z S.opens).X 0) :=
    ⟨0,map_zero _,by rw [map_zero,map_zero]⟩
  apply one_ne hz
  symm
  apply one_rep_iff hz (cup_atlas hz S 0 0) hr
  intro t
  rw [← he]
  exact map_one (Z.left.presheaf.map
    (LinearAlgebraicGroups.Specs.OrderedCechComparison.tupleOpen S.opens t).leTop.op).hom

lemma atlasSpan (hz : Good Z) (S : Atlas Z J) {K : Cochain k}
    (e : K ≅ integralCech S) (a : K.homology 0) (ha : a ≠ 0) (b : K.homology 0) :
    ∃ t : k, b = t • a := by
  let E : K.homology 0 ≃ₗ[k] H Z 0 := (atlasIso hz S e 0).toLinearEquiv
  obtain ⟨r,hr⟩ := one_span hz (E a)
  obtain ⟨s,hs⟩ := one_span hz (E b)
  have hn : r ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hr
    exact ha (E.injective (hr.trans E.map_zero.symm))
  refine ⟨s / r,E.injective ?_⟩
  rw [map_smul,hr,hs,smul_smul,div_mul_cancel₀ _ hn]

lemma classOfUnit (hz : Good Z) (S : Atlas Z J) {K : Cochain (↑A)}
    (φ : A ⟶ CommRingCat.of k) (e : (extendComplex φ).obj K ≅ integralCech S)
    (x : K.X 0) (hx : K.d 0 1 x = 0)
    (he : e.hom.f 0 (reduce φ.hom K x) =
      sectionCycle Z.hom S.opens (unit Z.left) (1 : Γ(Z.left,⊤))) :
    FrameClass φ.hom K x := by
  obtain ⟨a,ha⟩ := represents_of_closed (K := (extendComplex φ).obj K)
    (reduce_closed φ.hom hx)
  have hn : a ≠ 0 := by
    intro h
    obtain ⟨y,hy⟩ := (ha.map e.hom).zero.mp (by rw [h,map_zero])
    have h0 : (integralCech S).d (-1) 0 = 0 :=
      (cechNegative Z.hom S.opens (unit Z.left)).eq_of_src _ _
    exact oneCycle_ne hz S (he.symm.trans (hy.symm.trans (ConcreteCategory.congr_hom h0 y)))
  exact ⟨hx,a,ha,hn,atlasSpan hz S e a hn⟩

open SchemeFoundations.LineBundles (pullbackSection pullbackUnitIso)
open private SchemeFoundations.LineBundles.pullbackSection_map
  SchemeFoundations.LineBundles.pullbackUnitIso_section
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

lemma pullFrameOne (a : Z.left ⟶ X) {M : X.Modules} (e : M ≅ unit X) :
    ((modulePullback a).mapIso e ≪≫ pullbackUnitIso a).hom.app ⊤
      (pullbackSection a (e.inv.app ⊤ (1 : Γ(X,⊤)))) = (1 : Γ(Z.left,⊤)) := by
  have h : e.hom.app ⊤ (e.inv.app ⊤ (1 : Γ(X,⊤))) = (1 : Γ(X,⊤)) :=
    congrArg (fun m : unit X ⟶ unit X => m.app ⊤ (1 : Γ(X,⊤))) e.inv_hom_id
  refine Eq.trans ?_ ((SchemeFoundations.LineBundles.pullbackUnitIso_section a ⊤
    (e.hom.app ⊤ (e.inv.app ⊤ (1 : Γ(X,⊤))))).trans ?_)
  · exact congrArg (fun s => (pullbackUnitIso a).hom.app (a ⁻¹ᵁ ⊤) s)
      (SchemeFoundations.LineBundles.pullbackSection_map a e.hom ⊤
        (e.inv.app ⊤ (1 : Γ(X,⊤))))
  · rw [h]
    exact map_one (a.app ⊤).hom

def pulledAtlas (a : Z.left ⟶ X) [IsAffineHom a] (U : J → X.Opens)
    (hu : (⨆ i, U i) = ⊤) (ha : ∀ i, IsAffineOpen (U i)) : Atlas Z J :=
  ⟨pullCover a U, a.iSup_preimage_eq_top hu, fun i => (ha i).preimage a⟩

open private coherent_isQuasicoherent from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

set_option maxHeartbeats 800000 in
theorem trivialFrame (hz : Good Z) (φ : A ⟶ CommRingCat.of k) (p : X ⟶ Spec A)
    [IsProper p] (a : Z.left ⟶ X) [IsAffineHom a] (wa : IsPullback a Z.hom p (Spec.map φ))
    (U : J → X.Opens) (hu : (⨆ i, U i) = ⊤) (ha : ∀ i, IsAffineOpen (U i))
    (M : X.Modules) (hm : Specs.SchemeFoundations.CoherentModules.IsCoherent M)
    (e : M ≅ unit X) :
    ∃ y, FrameClass φ.hom (groundCech p U M).obj y := by
  have := coherent_isQuasicoherent hm
  let T : BaseExtension p φ := ⟨Z.left,a,Z.hom,wa⟩
  obtain ⟨c,hc⟩ := SchemeFoundations.ProperPerfectCohomologyModel.exists_cech_base_tensor
    p T M U (SchemeFoundations.AffineCoverCohomology.affineIntersections p U ha)
  let v := (modulePullback a).mapIso e ≪≫ pullbackUnitIso a
  let x := e.inv.app ⊤ (1 : Γ(X,⊤))
  let α := (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app M
  have h := tensor_coeff φ p Z.hom a wa.w U α c.hom hc v
  refine ⟨sectionCycle p U M x,classOfUnit hz (pulledAtlas (Z := Z) a U hu ha) φ
    (c ≪≫ coeffIso Z.hom (pullCover a U) v) _ (sectionCycle_closed p U M x) ?_⟩
  refine (tensor_section φ p Z.hom a wa.w U _ _ h x).trans ?_
  exact congrArg (sectionCycle Z.hom (pullCover a U) (unit Z.left)) (pullFrameOne (Z := Z) a e)
end FaceClass

section AffineSection
open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open SchemeFoundations.LineBundles (pullbackSection)
variable {A : CommRingCat.{u}} {X Y Z : Scheme.{u}} {k : Type u} [Field k]
    {J : Type u} [LinearOrder J]

lemma section_nonzero (φ : A ⟶ CommRingCat.of k) (p : X ⟶ Spec A)
    (q : Y ⟶ Spec (CommRingCat.of k)) (a : Y ⟶ X)
    (wa : a ≫ p = q ≫ Spec.map φ) (U : J → X.Opens) (hu : (⨆ i, U i) = ⊤)
    (M : X.Modules)
    (c : (extendComplex φ).obj (groundCech p U M).obj ≅
      (groundCech q (pullCover a U) ((modulePullback a).obj M)).obj)
    (hc : IsCechTensorComparison φ p q a wa U (F := M) (G := (modulePullback a).obj M)
      ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app M) c.hom)
    (h : LiftsSection φ.hom (groundCech p U M).obj) :
    ∃ x : Section M ⊤, pullbackSection a x ≠ 0 := by
  obtain ⟨y,hy,z,hz,hn⟩ := h
  obtain ⟨x,rfl⟩ := sectionCycle_surj p U M hu y hy
  refine ⟨x,fun hx => hn (hz.zero.mpr ?_)⟩
  suffices reduce φ.hom _ (sectionCycle p U M x) = 0 by rw [this]; exact Submodule.zero_mem _
  apply (ModuleCat.mono_iff_injective (c.hom.f 0)).mp inferInstance
  rw [map_zero]
  refine (tensor_section φ p q a wa U _ c.hom hc x).trans ?_
  change sectionCycle q _ _ (pullbackSection a x) = 0
  rw [hx]
  unfold sectionCycle
  rw [map_zero,map_zero]

open Specs.SchemeFoundations.CoherentModules (IsCoherent)
open SchemeFoundations.ProperPerfectCohomologyModel (exists_finite_affine_cover exists_cech_base_tensor)

set_option maxHeartbeats 2000000 in
theorem affineSection [IsNoetherianRing A] (p : X ⟶ Spec A) [IsProper p]
    (q : Y ⟶ Spec A) [IsProper q] (r : Z ⟶ Spec A) [IsProper r]
    (l : Y ⟶ X) [IsAffineHom l] (m : Z ⟶ X) [IsAffineHom m]
    (wl : l ≫ p = q) (wm : m ≫ p = r) (M : X.Modules)
    (hm : IsCoherent M) (ht : RelativelyFlat p M)
    (hn : IsCoherent ((modulePullback l).obj M)) (fn : RelativelyFlat q ((modulePullback l).obj M))
    (ho : IsCoherent ((modulePullback m).obj M)) (fo : RelativelyFlat r ((modulePullback m).obj M))
    (el : (modulePullback l).obj M ≅ unit Y) (er : (modulePullback m).obj M ≅ unit Z)
    (s : PrimeSpectrum A) :
    let K := s.asIdeal.ResidueField
    let φ : A ⟶ CommRingCat.of K := CommRingCat.ofHom (algebraMap A K)
    ∀ (D E : SchemeOverRing K), Good D → Good E →
    ∀ (x : point K ⟶ D) (y : point K ⟶ E)
      (a : (pair D E).left ⟶ X) (b : D.left ⟶ Y) (c : E.left ⟶ Z),
      IsPullback a (pair D E).hom p (Spec.map φ) →
      IsPullback b D.hom q (Spec.map φ) → IsPullback c E.hom r (Spec.map φ) →
      b ≫ l = (faceL D E y).left ≫ a → c ≫ m = (faceR D E x).left ≫ a →
      ((modulePullback a).obj M ≅ unit (pair D E).left) →
      ∃ v : Section M ⊤, pullbackSection a v ≠ 0 := by
  intro K φ D E hd he x y a b c wa wb wc bl cm e
  have : IsAffineHom a := MorphismProperty.of_isPullback wa.flip inferInstance
  have : IsAffineHom b := MorphismProperty.of_isPullback wb.flip inferInstance
  have : IsAffineHom c := MorphismProperty.of_isPullback wc.flip inferInstance
  obtain ⟨n,U,hu,ha⟩ := exists_finite_affine_cover p
  have := coherent_isQuasicoherent hm
  let T : BaseExtension p φ := ⟨_,a,(pair D E).hom,wa⟩
  obtain ⟨i,hi⟩ := exists_cech_base_tensor p T M U
    (SchemeFoundations.AffineCoverCohomology.affineIntersections p U ha)
  obtain ⟨j,hj⟩ := tensorFace φ p q l wl a b (faceL D E y) wa.w wb bl U ha M hn e i hi
  obtain ⟨o,hk⟩ := tensorFace φ p r m wm a c (faceR D E x) wa.w wc cm U ha M ho e i hi
  let V := pulledAtlas (Z := pair D E) a U hu ha
  let S := pulledAtlas (Z := D) b (pullCover l U) (l.iSup_preimage_eq_top hu)
    (fun t => (ha t).preimage l)
  let W := pulledAtlas (Z := E) c (pullCover m U) (m.iSup_preimage_eq_top hu)
    (fun t => (ha t).preimage m)
  let d := i ≪≫ coeffIso (pair D E).hom (pullCover a U) e
  let t := (extendComplex φ).map (faceMap p q l wl U M)
  let u := (extendComplex φ).map (faceMap p r m wm U M)
  have hl := faceLe l a b (faceL D E y) bl U
  have hr := faceLe m a c (faceR D E x) cm U
  refine section_nonzero φ p (pair D E).hom a wa.w U hu M i hi ?_
  refine cechLift p q r l m wl wm U hu ha M hm ht s hn fn ho fo ?_ ?_ ?_ ?_
  · exact trivialFrame hd φ q b wb (pullCover l U) (l.iSup_preimage_eq_top hu)
      (fun t => (ha t).preimage l) _ hn el
  · exact trivialFrame he φ r c wc (pullCover m U) (m.iSup_preimage_eq_top hu)
      (fun t => (ha t).preimage m) _ ho er
  · exact atlasSurj hd (.prod hd he) (faceL D E y) S V hl d j t hj
  · exact atlasJoint hd he x y S W V hl hr d j o t u hj hk
end AffineSection

section Nonvanishing
open SchemeFoundations.LineBundles (pullbackSection pullbackLineBundle)
open private SchemeFoundations.LineBundles.nonvanishing_iso
  SchemeFoundations.LineBundles.nonvanishing_criterion
  SchemeFoundations.LineBundles.isIso_sectionMap_iff
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private SchemeFoundations.FinitePullbackAmple.pullSection_nonvanishing from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple
variable {k : Type u} [Field k] {Z : SchemeOverRing k} {X : Scheme.{u}}

lemma constantUnit (hz : Good Z) (s : Γ(Z.left,⊤)) (hs : s ≠ 0) : IsUnit s := by
  have := constants hz
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).symm ≪≫ asIso Z.hom.appTop
  let r : k := e.inv s
  have hr : e.hom r = s := Iso.inv_hom_id_apply e s
  have hn : r ≠ 0 := fun h => hs (by rw [← hr,h]; exact map_zero e.hom.hom)
  rw [← hr]
  exact (isUnit_iff_ne_zero.mpr hn).map e.hom.hom

lemma unitSection_nv (hz : Good Z) (s : Γ(Z.left,⊤)) (hs : s ≠ 0) :
    nonvanishing (M := unit Z.left) (U := ⊤) s = ⊤ := by
  have ht : IsIso (sectionMap (M := unit Z.left) (U := ⊤) (1 : Γ(Z.left,⊤))) := by
    apply (SchemeFoundations.LineBundles.isIso_sectionMap_iff _).mpr
    intro V h
    change Function.Bijective fun r : Γ(Z.left,V) =>
      r * Z.left.presheaf.map (homOfLE h).op 1
    rw [map_one]
    simp only [mul_one]
    exact Function.bijective_id
  apply top_unique
  intro x hx
  have e := SchemeFoundations.LineBundles.nonvanishing_criterion
    (SchemeFoundations.LineBundles.unitIsLineBundle Z.left) (U := ⊤) s _ ht
    le_rfl le_rfl s (by
      rw [SchemeFoundations.LineBundles.restrictSection_self,
        SchemeFoundations.LineBundles.restrictSection_self]
      exact (mul_one s).symm) x hx
  apply e.mpr
  rw [Z.left.basicOpen_of_isUnit (constantUnit hz s hs)]
  trivial

lemma section_nv (hz : Good Z) (a : Z.left ⟶ X) (L : LineBundle X)
    (e : (modulePullback a).obj L.val ≅ unit Z.left) (x : Section L.val ⊤)
    (hx : pullbackSection a x ≠ 0) : ∀ z, a z ∈ nonvanishing x := by
  have hn : e.hom.app ⊤ (pullbackSection a x) ≠ 0 := by
    intro h
    apply hx
    have h' := congrArg (fun f : (modulePullback a).obj L.val ⟶ _ =>
      f.app ⊤ (pullbackSection a x)) e.hom_inv_id
    change e.inv.app ⊤ (e.hom.app ⊤ (pullbackSection a x)) = pullbackSection a x at h'
    rw [h,map_zero] at h'
    exact h'.symm
  have h := unitSection_nv hz _ hn
  have he := SchemeFoundations.LineBundles.nonvanishing_iso
    (SchemeFoundations.LineBundles.pullbackIsLineBundle a _ L.property)
    (SchemeFoundations.LineBundles.unitIsLineBundle Z.left) e (U := ⊤) (pullbackSection a x)
  have hv := (SchemeFoundations.FinitePullbackAmple.pullSection_nonvanishing a L.property x).symm.trans (he.symm.trans h)
  intro z
  change z ∈ a ⁻¹ᵁ nonvanishing x
  rw [hv]
  trivial
end Nonvanishing

section Restrict
variable {S T X Y : Scheme.{u}}

lemma trivialComp {a : X ⟶ T} {M : T.Modules}
    (e : Nonempty ((modulePullback a).obj M ≅ unit X)) (g : Y ⟶ X) :
    Nonempty ((modulePullback (g ≫ a)).obj M ≅ unit Y) :=
  e.map fun i => (Scheme.Modules.pullbackComp g a).symm.app M ≪≫
    (modulePullback g).mapIso i ≪≫ SchemeFoundations.LineBundles.pullbackUnitIso g

lemma trivialFactor {a : Y ⟶ S} {b : S ⟶ T} {c : X ⟶ T} {M : T.Modules}
    (e : Nonempty ((modulePullback c).obj M ≅ unit X))
    (g : Y ⟶ X) (w : a ≫ b = g ≫ c) :
    Nonempty ((modulePullback a).obj ((modulePullback b).obj M) ≅ unit Y) := by
  have h := trivialComp e g
  rw [← w] at h
  exact h.map fun i => (Scheme.Modules.pullbackComp a b).app M ≪≫ i

variable {A : CommRingCat.{u}}
abbrev residueMap (s : PrimeSpectrum A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A s.asIdeal.ResidueField))

lemma affineShrink (p : X ⟶ Spec A) [IsProper p] (s : PrimeSpectrum A)
    (a : Y ⟶ X) (q : Y ⟶ Spec (CommRingCat.of s.asIdeal.ResidueField))
    (w : IsPullback a q p (residueMap (A := A) s)) {M : X.Modules}
    (v : Section M ⊤) (h : ∀ z, a z ∈ nonvanishing v) :
    ∃ U : (Spec A).Opens, s ∈ U ∧ Nonempty ((modulePullback (p ⁻¹ᵁ U).ι).obj M ≅ unit _) := by
  let g := p.fiberToSpecResidueField s ≫ Spec.map (Scheme.Spec.residueFieldIso A s).inv
  have he : p.fiberι s ≫ p = g ≫ residueMap (A := A) s := by
    unfold g residueMap
    rw [Category.assoc,Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField,p.fiber_fac]
  let j := w.lift _ _ he
  have hj : j ≫ a = p.fiberι s := w.lift_fst _ _ _
  apply shrink p s v
  intro z
  rw [← hj]
  exact h (j z)

lemma trivialAtResidue (p : X ⟶ T) (g : Spec A ⟶ T) (s : PrimeSpectrum A)
    (a : Y ⟶ X) (q : Y ⟶ Spec (CommRingCat.of s.asIdeal.ResidueField))
    (w : a ≫ p = q ≫ residueMap (A := A) s ≫ g) {M : X.Modules}
    (h : Nonempty ((modulePullback (p.fiberι (g s))).obj M ≅ unit _)) :
    Nonempty ((modulePullback a).obj M ≅ unit Y) := by
  let d := Spec.map (Scheme.Spec.residueFieldIso A s).hom
  have hd : d ≫ (Spec A).fromSpecResidueField s = residueMap (A := A) s := by
    rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField A s]
    unfold d
    rw [← Category.assoc,← Spec.map_comp,Iso.inv_hom_id,Spec.map_id,Category.id_comp]
  let r := q ≫ d ≫ Spec.map (g.residueFieldMap s)
  have hr : a ≫ p = r ≫ T.fromSpecResidueField (g s) := by
    unfold r
    rw [Category.assoc,Category.assoc,Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Category.assoc d,hd,w]
  have e := trivialComp h (pullback.lift _ _ hr)
  rwa [Scheme.Hom.fiberι,pullback.lift_fst] at e
end Restrict

section Charts
variable {T S X Y : Scheme.{u}}
lemma chartNear (p : X ⟶ T) (g : S ⟶ T) [IsOpenImmersion g]
    (a : Y ⟶ X) (q : Y ⟶ S) (w : IsPullback a q p g) (M : X.Modules) (s : S)
    (h : ∃ V : S.Opens, s ∈ V ∧
      Nonempty ((modulePullback (q ⁻¹ᵁ V).ι).obj ((modulePullback a).obj M) ≅ unit _)) :
    ∃ U : T.Opens, g s ∈ U ∧ Nonempty ((modulePullback (p ⁻¹ᵁ U).ι).obj M ≅ unit _) := by
  obtain ⟨V,hv,⟨e⟩⟩ := h
  let U : T.Opens := g ''ᵁ V
  refine ⟨U,⟨s,hv,rfl⟩,?_⟩
  let i := (p ⁻¹ᵁ U).ι
  have hr : Set.range (i ≫ p) ⊆ Set.range g := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,_,hy⟩ := x.property
    exact ⟨y,hy⟩
  let d := IsOpenImmersion.lift g (i ≫ p) hr
  have hd : d ≫ g = i ≫ p := IsOpenImmersion.lift_fac _ _ _
  let j := w.lift i d hd.symm
  have hj : j ≫ q = d := w.lift_snd _ _ _
  have hr' : Set.range j ⊆ Set.range (q ⁻¹ᵁ V).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    change (j ≫ q) x ∈ V
    rw [hj]
    obtain ⟨y,hy,he⟩ := x.property
    have eq : d x = y := g.isOpenEmbedding.injective
      ((congrArg (fun f : (p ⁻¹ᵁ U).toScheme ⟶ T => f x) hd).trans he.symm)
    rwa [eq]
  have ht : Nonempty ((modulePullback ((q ⁻¹ᵁ V).ι ≫ a)).obj M ≅ unit _) :=
    ⟨(Scheme.Modules.pullbackComp _ _).symm.app M ≪≫ e⟩
  have H := trivialComp ht (IsOpenImmersion.lift _ _ hr')
  rw [← Category.assoc,IsOpenImmersion.lift_fac] at H
  have hj' : j ≫ a = i := w.lift_fst _ _ _
  rwa [hj'] at H

variable {k : Type u} [Field k] (D : SchemeOverRing k)
    (s : S ⟶ Spec (CommRingCat.of k)) (g : T ⟶ S)

def chartMap : pullback D.hom (g ≫ s) ⟶ pullback D.hom s :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g)
    (by rw [Category.assoc,pullback.condition])

lemma chartSquare : IsPullback (chartMap D s g) (pullback.snd D.hom (g ≫ s))
    (pullback.snd D.hom s) g := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback D.hom s)
  rw [show chartMap D s g ≫ pullback.fst D.hom s = _ from pullback.lift_fst _ _ _]
  exact IsPullback.of_hasPullback _ _

lemma chartNaturality {D E : SchemeOverRing k} (f : D ⟶ E) :
    chartMap D s g ≫ ((baseChange s).map f).left =
      ((baseChange (g ≫ s)).map f).left ≫ chartMap E s g := by
  apply pullback.hom_ext <;> simp [chartMap,Over.pullback]

lemma affineChange {D E : SchemeOverRing k} (f : D ⟶ E) [IsAffineHom f.left] :
    IsAffineHom ((baseChange s).map f).left := by
  let l := ((baseChange s).map f).left
  have w : IsPullback (pullback.fst D.hom s) l f.left (pullback.fst E.hom s) := by
    refine IsPullback.of_bot ?_ (by simp [l,Over.pullback]) (IsPullback.of_hasPullback E.hom s)
    rw [Over.w f,show l ≫ pullback.snd E.hom s = pullback.snd D.hom s from Over.w _]
    exact IsPullback.of_hasPullback _ _
  exact MorphismProperty.of_isPullback w inferInstance
end Charts

section ProductsOverFields
variable {k K : Type u} [Field k] [Field K]
    (g : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
    (X Y : SchemeOverRing k)

abbrev fieldExt : SchemeOverRing K := (baseChange g).obj X
abbrev down : (fieldExt g X).left ⟶ X.left := pullback.fst X.hom g

def pointed (x : point k ⟶ X) : point K ⟶ fieldExt g X :=
  Over.homMk (pullback.lift (g ≫ x.left) (𝟙 _) (by
    rw [Category.assoc,Over.w x,Category.id_comp]
    exact Category.comp_id g)) (pullback.lift_snd _ _ _)

def downPair : (pair (fieldExt g X) (fieldExt g Y)).left ⟶ (pair X Y).left :=
  pullback.lift (pullback.fst _ _ ≫ down g X) (pullback.snd _ _ ≫ down g Y) (by
    rw [Category.assoc,Category.assoc]
    unfold down
    rw [pullback.condition,pullback.condition]
    exact pullback.condition_assoc _)

lemma pairSquare : IsPullback (downPair g X Y)
    (pair (fieldExt g X) (fieldExt g Y)).hom (pair X Y).hom g := by
  let D := fieldExt g X
  let E := fieldExt g Y
  have w : IsPullback (downPair g X Y) (pullback.fst D.hom E.hom)
      (pullback.fst X.hom Y.hom) (down g X) := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback X.hom Y.hom).flip
    rw [show downPair g X Y ≫ pullback.snd X.hom Y.hom =
      pullback.snd D.hom E.hom ≫ down g Y from pullback.lift_snd _ _ _,
      show down g X ≫ X.hom = D.hom ≫ g from pullback.condition]
    exact (IsPullback.of_hasPullback D.hom E.hom).flip.paste_horiz
      (IsPullback.of_hasPullback Y.hom g)
  exact w.paste_vert (IsPullback.of_hasPullback X.hom g)

lemma downFaceL (y : point k ⟶ Y) :
    down g X ≫ (faceL X Y y).left =
      (faceL (fieldExt g X) (fieldExt g Y) (pointed g Y y)).left ≫ downPair g X Y := by
  apply pullback.hom_ext
  · simp [faceL,downPair]
  · simp [faceL,downPair,pointed,down,fieldExt,Over.pullback,pullback.condition_assoc]

lemma downFaceR (x : point k ⟶ X) :
    down g Y ≫ (faceR X Y x).left =
      (faceR (fieldExt g X) (fieldExt g Y) (pointed g X x)).left ≫ downPair g X Y := by
  apply pullback.hom_ext
  · simp [faceR,downPair,pointed,down,fieldExt,Over.pullback,pullback.condition_assoc]
  · simp [faceR,downPair]
end ProductsOverFields

section PairChart
variable {k K : Type u} [Field k] [Field K] {S : Scheme.{u}}
    (s : S ⟶ Spec (CommRingCat.of k)) (d : Spec (CommRingCat.of K) ⟶ S)
    (X Y : SchemeOverRing k)

abbrev productFiber := pair (fieldExt (d ≫ s) X) (fieldExt (d ≫ s) Y)

def fiberMap : (productFiber s d X Y).left ⟶ pullback (pair X Y).hom s :=
  pullback.lift (downPair (d ≫ s) X Y) ((productFiber s d X Y).hom ≫ d)
    (by rw [Category.assoc]; exact (pairSquare (d ≫ s) X Y).w)

lemma fiberSquare : IsPullback (fiberMap s d X Y) (productFiber s d X Y).hom
    (pullback.snd (pair X Y).hom s) d := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback (pair X Y).hom s)
  rw [show fiberMap s d X Y ≫ pullback.fst _ _ = downPair (d ≫ s) X Y from pullback.lift_fst _ _ _]
  exact pairSquare _ _ _

lemma fiberNatural {D : SchemeOverRing k} (f : D ⟶ pair X Y)
    (t : fieldExt (d ≫ s) D ⟶ productFiber s d X Y)
    (h : down (d ≫ s) D ≫ f.left = t.left ≫ downPair (d ≫ s) X Y) :
    chartMap D s d ≫ ((baseChange s).map f).left = t.left ≫ fiberMap s d X Y := by
  apply pullback.hom_ext
  · simp [chartMap,Over.pullback,fiberMap]
    exact h
  · simp [chartMap,Over.pullback,fiberMap]
    exact (Over.w_assoc t d).symm

lemma faceAffineL [IsProper Y.hom] (y : point k ⟶ Y) :
    IsAffineHom (faceL X Y y).left := by
  have : IsClosedImmersion ((faceL X Y y).left ≫ pullback.fst X.hom Y.hom) := by
    rw [show (faceL X Y y).left ≫ pullback.fst X.hom Y.hom = 𝟙 _ from pullback.lift_fst _ _ _]
    infer_instance
  have := IsClosedImmersion.of_comp (faceL X Y y).left (pullback.fst X.hom Y.hom)
  infer_instance

lemma faceAffineR [IsProper X.hom] (x : point k ⟶ X) :
    IsAffineHom (faceR X Y x).left := by
  have : IsClosedImmersion ((faceR X Y x).left ≫ pullback.snd X.hom Y.hom) := by
    rw [show (faceR X Y x).left ≫ pullback.snd X.hom Y.hom = 𝟙 _ from pullback.lift_snd _ _ _]
    infer_instance
  have := IsClosedImmersion.of_comp (faceR X Y x).left (pullback.snd X.hom Y.hom)
  infer_instance
end PairChart
section FlatLine
open Specs.SchemeFoundations.HigherImageBaseChangeMap (moduleAtPoint)
open private moduleStalk pullbackStalk from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.FlatPullback
open private stalkModelIso from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPerfectCohomologyModel
open private unit_flatAt_iff from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeFlatLocus
variable {A : CommRingCat.{u}} {W : Scheme.{u}}

lemma stalkFrame (L : LineBundle W) (x : W) :
    Nonempty (moduleAtPoint x L.val ≅ moduleAtPoint x (unit W)) := by
  obtain ⟨U,hx,⟨e⟩⟩ := L.property x
  let y : U.toScheme := ⟨x,hx⟩
  let a := (U.ι.stalkMap y).hom
  let R := ModuleCat.restrictScalars.{u} a
  let adj := ModuleCat.extendRestrictScalarsAdj.{u,u,u} a
  let : R.IsEquivalence := ModuleCat.restrictScalars_isEquivalence_of_ringEquiv
    (asIso (U.ι.stalkMap y)).commRingCatIsoToRingEquiv
  let : (ModuleCat.extendScalars.{u,u,u} a).IsEquivalence :=
    adj.isEquivalence_left_of_isEquivalence_right
  let d (M : W.Modules) : R.obj ((moduleStalk y).obj (M.restrict U.ι)) ≅ moduleAtPoint x M :=
    R.mapIso ((moduleStalk y).mapIso ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M) ≪≫
      (pullbackStalk U.ι y).app M) ≪≫ (asIso (adj.unit.app ((moduleStalk x).obj M))).symm ≪≫
      (stalkModelIso x M).symm
  exact ⟨(d L.val).symm ≪≫ R.mapIso ((moduleStalk y).mapIso
    (e ≪≫ (Scheme.Modules.restrictUnitIso U.ι).symm)) ≪≫ d (unit W)⟩

lemma lineFlat (q : W ⟶ Spec A) [Flat q] (L : LineBundle W) :
    RelativelyFlat q L.val := by
  intro x
  obtain ⟨e⟩ := stalkFrame L x
  have : Module.Flat ((Spec A).presheaf.stalk (q x))
      ((ModuleCat.restrictScalars (q.stalkMap x).hom).obj (moduleAtPoint x (unit W))) :=
    (unit_flatAt_iff q x).mpr (Flat.stalkMap q x)
  exact Module.Flat.of_linearEquiv
    ((ModuleCat.restrictScalars (q.stalkMap x).hom).mapIso e).toLinearEquiv
end FlatLine

section Local
open SchemeFoundations.LineBundles (pullbackLineBundle)
open SchemeFoundations.FiniteTwistPresentations (lineBundle_coherent)
variable {k : Type u} [Field k] {A : CommRingCat.{u}} [IsNoetherianRing A]
    (X Y : SchemeOverRing k) [IsProper X.hom] [GeometricallyIntegral X.hom]
    [IsProper Y.hom] [GeometricallyIntegral Y.hom]
    (x : point k ⟶ X) (y : point k ⟶ Y)

lemma goodExt {K : Type u} [Field K] (g : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)) :
    Good (fieldExt g X) := by
  have : IsProper (fieldExt g X).hom := inferInstanceAs (IsProper (pullback.snd X.hom g))
  have : GeometricallyIntegral (fieldExt g X).hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd X.hom g))
  exact Good.factor _

set_option maxHeartbeats 1600000 in
lemma localAffine (s : Spec A ⟶ Spec (CommRingCat.of k))
    (L : LineBundle (pullback (pair X Y).hom s))
    (hl : Nonempty ((modulePullback ((baseChange s).map (faceL X Y y)).left).obj L.val ≅ unit _))
    (hr : Nonempty ((modulePullback ((baseChange s).map (faceR X Y x)).left).obj L.val ≅ unit _))
    (b : PrimeSpectrum A)
    (he : Nonempty ((modulePullback (fiberMap s (residueMap (A := A) b) X Y)).obj L.val ≅ unit _)) :
    let p := pullback.snd (pair X Y).hom s
    ∃ V : (Spec A).Opens, b ∈ V ∧ Nonempty ((modulePullback (p ⁻¹ᵁ V).ι).obj L.val ≅ unit _) := by
  intro p
  let l := ((baseChange s).map (faceL X Y y)).left
  let m := ((baseChange s).map (faceR X Y x)).left
  let q := pullback.snd X.hom s
  let r := pullback.snd Y.hom s
  have := faceAffineL X Y y
  have := faceAffineR X Y x
  have : IsAffineHom l := affineChange s (faceL X Y y)
  have : IsAffineHom m := affineChange s (faceR X Y x)
  have : IsProper (pair X Y).hom := proper (.prod (.factor X) (.factor Y))
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := LocallyOfFiniteType.isLocallyNoetherian q
  have := LocallyOfFiniteType.isLocallyNoetherian r
  let N := pullbackLineBundle l L
  let P := pullbackLineBundle m L
  let d := residueMap (A := A) b
  let D := fieldExt (d ≫ s) X
  let E := fieldExt (d ≫ s) Y
  let a := fiberMap s d X Y
  have hd := goodExt X (d ≫ s)
  have hh := goodExt Y (d ≫ s)
  obtain ⟨e⟩ := he
  obtain ⟨el⟩ := hl
  obtain ⟨er⟩ := hr
  have wl : l ≫ p = q := Over.w ((baseChange s).map (faceL X Y y))
  have wm : m ≫ p = r := Over.w ((baseChange s).map (faceR X Y x))
  obtain ⟨v,hv⟩ := affineSection p q r l m wl wm L.val
    (lineBundle_coherent _ L.property) (lineFlat p L)
    (lineBundle_coherent _ N.property) (lineFlat q N)
    (lineBundle_coherent _ P.property) (lineFlat r P) el er b D E hd hh
    (pointed (d ≫ s) X x) (pointed (d ≫ s) Y y)
    a (chartMap X s d) (chartMap Y s d)
    (fiberSquare s d X Y) (chartSquare X s d) (chartSquare Y s d)
    (fiberNatural s d X Y (faceL X Y y) _ (downFaceL (d ≫ s) X Y y))
    (fiberNatural s d X Y (faceR X Y x) _ (downFaceR (d ≫ s) X Y x)) e
  exact affineShrink p b a (pair D E).hom (fiberSquare s d X Y) v
    (section_nv (.prod hd hh) a L e v hv)
end Local

set_option maxHeartbeats 1200000 in
/-- MOD02, the neighbourhood step. All specializations are to actual residue
fields, and the lifting argument works over arbitrary Noetherian affine charts. -/
theorem liftLocal : Specs.GeoVolumeTwo.CubeLocal.liftLocal.{u} := by
  intro k _ X Y T _ _ _ _ _ _ x y L hr hl p b hb
  have := LocallyOfFiniteType.isLocallyNoetherian T.hom
  obtain ⟨i,v,rfl⟩ := T.left.affineCover.exists_eq b
  let A := T.left.affineOpenCover.X i
  let g : Spec A ⟶ T.left := T.left.affineOpenCover.f i
  have : IsOpenImmersion g := inferInstanceAs (IsOpenImmersion (T.left.affineOpenCover.f i))
  have : IsNoetherianRing A := isLocallyNoetherian_Spec.mp
    (LocallyOfFiniteType.isLocallyNoetherian g)
  let s := g ≫ T.hom
  let j := chartMap (pair X Y) T.hom g
  let q := pullback.snd (pair X Y).hom s
  let M := SchemeFoundations.LineBundles.pullbackLineBundle j L
  refine chartNear p g j q (chartSquare (pair X Y) T.hom g) L.val v ?_
  refine localAffine X Y x y s M ?_ ?_ v ?_
  · exact trivialFactor hl (chartMap X T.hom g) (chartNaturality T.hom g (faceL X Y y)).symm
  · exact trivialFactor hr (chartMap Y T.hom g) (chartNaturality T.hom g (faceR X Y x)).symm
  · let d := residueMap (A := A) v
    let a := fiberMap s d X Y
    let r := (productFiber s d X Y).hom
    have hw : (a ≫ j) ≫ p = r ≫ d ≫ g := by
      have w : j ≫ p = q ≫ g := (chartSquare (pair X Y) T.hom g).w
      have h : a ≫ q = r ≫ d := (fiberSquare s d X Y).w
      rw [Category.assoc,w,← Category.assoc,h,Category.assoc]
    have ht := trivialAtResidue p g v (a ≫ j) r hw hb
    exact ht.map fun e => (Scheme.Modules.pullbackComp a j).app L.val ≪≫ e
end GeoVolumeTwo.CubeLocal
