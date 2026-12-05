import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Basic.Real.Basic

open CategoryTheory HomologicalComplex

namespace Top03.DeRham

universe u

/-- Real cochain complexes indexed by all integers. -/
abbrev RealCochain := CochainComplex (ModuleCat.{u} ℝ) ℤ

namespace ExactComparisonSpec

variable {C D C' D' : RealCochain.{u}}

/-- The degree `q` coordinates of the relative cone. -/
abbrev coneDegree (C D : RealCochain.{u}) (q : ℤ) :=
  ModuleCat.of ℝ (↑(C.X q) × ↑(D.X (q + (-1))))

/-- Identify `D.X i` with `D.X j` when the indices coincide. -/
noncomputable abbrev degreeCast (D : RealCochain.{u}) {i j : ℤ} (h : i = j) :
    D.X i ⟶ D.X j := eqToHom (congrArg D.X h)

private noncomputable def differential (r : C ⟶ D) (i j a b : ℤ) (h : i = b) :
    ModuleCat.of ℝ (↑(C.X i) × ↑(D.X a)) ⟶
      ModuleCat.of ℝ (↑(C.X j) × ↑(D.X b)) :=
  ModuleCat.ofHom
    (((C.d i j).hom.comp (LinearMap.fst ℝ _ _)).prod
      (((r.f i ≫ degreeCast D h).hom.comp (LinearMap.fst ℝ _ _)) -
        ((D.d a b).hom.comp (LinearMap.snd ℝ _ _))))

private theorem differential_apply (r : C ⟶ D) (i j a b : ℤ) (h : i = b)
    (x : ↑(C.X i) × ↑(D.X a)) :
    differential r i j a b h x =
      (C.d i j x.1, degreeCast D h (r.f i x.1) - D.d a b x.2) := rfl

private theorem differential_sq (r : C ⟶ D) (i j k a b c : ℤ) (h : i = b) (h' : j = c) :
    differential r i j a b h ≫ differential r j k b c h' = 0 := by
  subst b c
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change differential r j k i j rfl (differential r i j a i rfl x) = (0, 0)
  have hC := congrArg (fun m : C.X i ⟶ C.X k => m x.1) (C.d_comp_d i j k)
  have hD := congrArg (fun m : D.X a ⟶ D.X j => m x.2) (D.d_comp_d a i j)
  have hr := congrArg (fun m : C.X i ⟶ D.X j => m x.1) (r.comm i j)
  simp only [ModuleCat.comp_apply] at hC hD hr
  change _ = 0 at hC hD
  rw [differential_apply r j k i j rfl, differential_apply r i j a i rfl]
  simp [map_sub, hC, hD, hr]

/-- The relative cone with differential `(c, b) ↦ (dc, rc - db)`. -/
noncomputable def relativeCone (r : C ⟶ D) : RealCochain.{u} :=
  CochainComplex.of (coneDegree C D)
    (fun q => differential r q (q + 1) (q + (-1)) (q + 1 + (-1)) (by omega))
    (fun q => differential_sq r q (q + 1) (q + 1 + 1)
      (q + (-1)) (q + 1 + (-1)) (q + 1 + 1 + (-1)) (by omega) (by omega))

def relativeCone_d_apply : Prop :=
  ∀ {C D : RealCochain.{u}} (r : C ⟶ D) (q : ℤ) (x : coneDegree C D q),
    (relativeCone r).d q (q + 1) x =
      (C.d q (q + 1) x.1,
        degreeCast D (show q = q + 1 + (-1) by omega) (r.f q x.1) -
          D.d (q + (-1)) (q + 1 + (-1)) x.2)

private theorem differential_map (r : C ⟶ D) (r' : C' ⟶ D')
    (f : C ⟶ C') (g : D ⟶ D') (h : r ≫ g = f ≫ r')
    (i j a b : ℤ) (hb : i = b) :
    ModuleCat.ofHom ((f.f i).hom.prodMap (g.f a).hom) ≫ differential r' i j a b hb =
      differential r i j a b hb ≫ ModuleCat.ofHom ((f.f j).hom.prodMap (g.f b).hom) := by
  subst b
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change differential r' i j a i rfl (f.f i x.1, g.f a x.2) =
    (f.f j (differential r i j a i rfl x).1, g.f i (differential r i j a i rfl x).2)
  have hf := congrArg (fun m : C.X i ⟶ C'.X j => m x.1) (f.comm i j)
  have hg := congrArg (fun m : D.X a ⟶ D'.X i => m x.2) (g.comm a i)
  have hr := congrArg (fun m : C.X i ⟶ D'.X i => m x.1) (congr_hom h i)
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at hf hg hr
  rw [differential_apply r' i j a i rfl, differential_apply r i j a i rfl]
  simp [map_sub, hf, hg, hr]

/-- The map of relative cones induced by a commuting square. -/
noncomputable def relativeConeMap (r : C ⟶ D) (r' : C' ⟶ D')
    (f : C ⟶ C') (g : D ⟶ D') (h : r ≫ g = f ≫ r') :
    relativeCone r ⟶ relativeCone r' :=
  CochainComplex.ofHom
    (fun q => ModuleCat.ofHom ((f.f q).hom.prodMap (g.f (q + (-1))).hom))
    (by
      intro q
      simp only [relativeCone, CochainComplex.of_d]
      exact differential_map r r' f g h q (q + 1) (q + (-1))
        (q + 1 + (-1)) (by omega))

def relativeConeMap_f_apply : Prop :=
  ∀ {C D C' D' : RealCochain.{u}} (r : C ⟶ D) (r' : C' ⟶ D')
    (f : C ⟶ C') (g : D ⟶ D') (h : r ≫ g = f ≫ r')
    (q : ℤ) (x : coneDegree C D q),
    (relativeConeMap r r' f g h).f q x = (f.f q x.1, g.f (q + (-1)) x.2)

/-- Inclusion of the shifted target in the relative cone. -/
noncomputable def relativeConeInclusion (r : C ⟶ D) :
    (CochainComplex.shiftFunctor (ModuleCat.{u} ℝ) (-1)).obj D ⟶ relativeCone r :=
  CochainComplex.ofHom (fun _ => ModuleCat.ofHom (LinearMap.inr ℝ _ _)) (by
    intro q
    simp only [relativeCone, CochainComplex.of_d, CochainComplex.shiftFunctor_obj_d,
      Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change differential r q (q + 1) (q + (-1)) (q + 1 + (-1)) _ (0, x) =
      (0, (-D.d (q + (-1)) (q + 1 + (-1))) x)
    rw [differential_apply r q (q + 1) (q + (-1)) (q + 1 + (-1))]
    simp)

/-- Projection of the relative cone onto the source. -/
noncomputable def relativeConeProjection (r : C ⟶ D) : relativeCone r ⟶ C :=
  CochainComplex.ofHom (fun _ => ModuleCat.ofHom (LinearMap.fst ℝ _ _)) (by
    intro q
    apply ModuleCat.hom_ext
    ext x
    simp [relativeCone, differential])

/-- The canonical sequence `D[-1] ⟶ R(r) ⟶ C`. -/
noncomputable def relativeConeSequence (r : C ⟶ D) : ShortComplex RealCochain.{u} :=
  ShortComplex.mk (relativeConeInclusion r) (relativeConeProjection r) (by
    ext q x
    rfl)

/-- The comparison of canonical sequences associated to a commuting square. -/
noncomputable def relativeConeSequenceMap (r : C ⟶ D) (r' : C' ⟶ D')
    (f : C ⟶ C') (g : D ⟶ D') (h : r ≫ g = f ≫ r') :
    relativeConeSequence r ⟶ relativeConeSequence r' where
  τ₁ := (CochainComplex.shiftFunctor (ModuleCat.{u} ℝ) (-1)).map g
  τ₂ := relativeConeMap r r' f g h
  τ₃ := f
  comm₁₂ := by
    ext q x
    change (0, g.f (q + (-1)) x) = (f.f q 0, g.f (q + (-1)) x)
    rw [map_zero]
  comm₂₃ := by
    ext q x
    rfl

def relativeConeSequence_shortExact : Prop :=
  ∀ {C D : RealCochain.{u}} (r : C ⟶ D), (relativeConeSequence r).ShortExact

def quasiIso_left : Prop :=
  ∀ {S T : ShortComplex RealCochain.{u}} (φ : S ⟶ T),
    S.ShortExact → T.ShortExact → QuasiIso φ.τ₂ → QuasiIso φ.τ₃ → QuasiIso φ.τ₁

def quasiIso_middle : Prop :=
  ∀ {S T : ShortComplex RealCochain.{u}} (φ : S ⟶ T),
    S.ShortExact → T.ShortExact → QuasiIso φ.τ₁ → QuasiIso φ.τ₃ → QuasiIso φ.τ₂

def quasiIso_right : Prop :=
  ∀ {S T : ShortComplex RealCochain.{u}} (φ : S ⟶ T),
    S.ShortExact → T.ShortExact → QuasiIso φ.τ₁ → QuasiIso φ.τ₂ → QuasiIso φ.τ₃

def quasiIso_relativeConeMap : Prop :=
  ∀ {C D C' D' : RealCochain.{u}} (r : C ⟶ D) (r' : C' ⟶ D')
    (f : C ⟶ C') (g : D ⟶ D') (h : r ≫ g = f ≫ r'),
    QuasiIso f → QuasiIso g → QuasiIso (relativeConeMap r r' f g h)

def RelativeConeType :=
  ∀ {C D : RealCochain.{u}}, (C ⟶ D) → RealCochain.{u}

def RelativeConeMapType :=
  ∀ {C D C' D' : RealCochain.{u}} (r : C ⟶ D) (r' : C' ⟶ D')
    (f : C ⟶ C') (g : D ⟶ D'), r ≫ g = f ≫ r' → (relativeCone r ⟶ relativeCone r')

def RelativeConeInclusionType :=
  ∀ {C D : RealCochain.{u}} (r : C ⟶ D),
    (CochainComplex.shiftFunctor (ModuleCat.{u} ℝ) (-1)).obj D ⟶ relativeCone r

def RelativeConeProjectionType :=
  ∀ {C D : RealCochain.{u}} (r : C ⟶ D), relativeCone r ⟶ C

def RelativeConeSequenceType :=
  ∀ {C D : RealCochain.{u}}, (C ⟶ D) → ShortComplex RealCochain.{u}

def RelativeConeSequenceMapType :=
  ∀ {C D C' D' : RealCochain.{u}} (r : C ⟶ D) (r' : C' ⟶ D')
    (f : C ⟶ C') (g : D ⟶ D'), r ≫ g = f ≫ r' → (relativeConeSequence r ⟶ relativeConeSequence r')

end ExactComparisonSpec
end Top03.DeRham
