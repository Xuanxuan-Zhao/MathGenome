import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.MonadAlgebraRegularImages
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.MonadAlgebraLimitsAndFilteredColimits

/-! The regular-image and kernel-pair parts of Auxiliary Result S04. -/

namespace UniversalAlgebra

open CategoryTheory CategoryTheory.Limits

universe w v u

theorem lift_regularEpi_mono_factorization :
    Specs.UniversalAlgebra.lift_regularEpi_mono_factorization.{w, v, u} := by
  intro C _ _ _ T _ hT A B f I e m he hm hfac
  let : IsRegularEpi (T.map e) := hT e he
  let : IsRegularEpi (T.map (T.map e)) := hT _ (hT e he)
  have hcompat : A.a ≫ e ≫ m = T.map e ≫ T.map m ≫ B.a := by
    rw [hfac, ← T.toFunctor.map_comp_assoc, hfac, f.h]
  have heq : IsRegularEpi.left (T.map e) ≫ A.a ≫ e =
      IsRegularEpi.right (T.map e) ≫ A.a ≫ e := by
    apply (cancel_mono m).1
    simpa only [Category.assoc, hcompat] using
      congrArg (fun g => g ≫ T.map m ≫ B.a) (IsRegularEpi.w (T.map e))
  let c := IsRegularEpi.desc (T.map e) (A.a ≫ e) heq
  have hc : T.map e ≫ c = A.a ≫ e := IsRegularEpi.fac _ _ _
  have hc_assoc {Z : C} (g : I ⟶ Z) : T.map e ≫ c ≫ g = A.a ≫ e ≫ g := by
    rw [← Category.assoc, hc, Category.assoc]
  refine ⟨c, ?_, ?_, hc, ?_⟩
  · apply (cancel_epi e).1
    have hη : e ≫ T.η.app I ≫ c = T.η.app A.A ≫ T.map e ≫ c :=
      T.η.naturality_assoc e c
    rw [hη, hc, A.unit_assoc, Category.comp_id]
  · apply (cancel_epi (T.map (T.map e))).1
    calc
      T.map (T.map e) ≫ T.μ.app I ≫ c = (T.μ.app A.A ≫ A.a) ≫ e := by
        have hμ : T.map (T.map e) ≫ T.μ.app I ≫ c =
            T.μ.app A.A ≫ T.map e ≫ c := T.μ.naturality_assoc e c
        rw [hμ, hc, Category.assoc]
      _ = (T.map A.a ≫ A.a) ≫ e := by rw [A.assoc]
      _ = T.map (T.map e) ≫ T.map c ≫ c := by
        rw [← T.toFunctor.map_comp_assoc, hc, T.toFunctor.map_comp]
        simp only [Category.assoc, hc]
  · apply (cancel_epi (T.map e)).1
    rw [hc_assoc, hcompat]

theorem hasFactorization_monadAlgebra :
    Specs.UniversalAlgebra.hasFactorization_monadAlgebra.{w, v, u} := by
  intro C _ _ _ T _ hT
  constructor
  intro A B f
  let base := MorphismProperty.factorizationData (MorphismProperty.regularEpi C)
    (MorphismProperty.monomorphisms C) f.f
  obtain ⟨c, hunit, hassoc, hi, hp⟩ := lift_regularEpi_mono_factorization.{w, v, u}
    T hT f base.i base.p base.hi base.hp base.fac
  let I : T.Algebra := ⟨base.Z, c, hunit, hassoc⟩
  let i : A ⟶ I := ⟨base.i, hi⟩
  let p : I ⟶ B := ⟨base.p, hp⟩
  exact ⟨⟨I, i, p, Monad.Algebra.Hom.ext base.fac, base.hi, base.hp⟩⟩

theorem isColimit_kernelPair_of_underlyingRegularEpi :
    Specs.UniversalAlgebra.isColimit_kernelPair_of_underlyingRegularEpi.{w, v, u} := by
  intro C _ _ _ T _ hT R A B e r s k he
  let : IsRegularEpi e.f := he
  let : IsRegularEpi (T.map e.f) := hT _ he
  let : Epi e := Monad.algebra_epi_of_epi T e
  have basePair : IsKernelPair e.f r.f s.f :=
    forget_map_isKernelPair.{w, v, u} T e r s k
  let baseColimit := isColimitCoforkOfEffectiveEpi e.f basePair.cone basePair.isLimit
  refine ⟨Cofork.IsColimit.mk' (Cofork.ofπ e k.w) (fun t => ?_)⟩
  have ht : r.f ≫ t.π.f = s.f ≫ t.π.f :=
    congrArg (fun a : R ⟶ t.pt => a.f) t.condition
  let g := Cofork.IsColimit.desc baseColimit t.π.f ht
  have hg : e.f ≫ g = t.π.f := Cofork.IsColimit.π_desc' baseColimit _ _
  have hcompat : T.map g ≫ t.pt.a = B.a ≫ g := by
    apply (cancel_epi (T.map e.f)).1
    calc
      T.map e.f ≫ T.map g ≫ t.pt.a = T.map t.π.f ≫ t.pt.a := by
        rw [← T.toFunctor.map_comp_assoc, hg]
      _ = A.a ≫ t.π.f := t.π.h
      _ = T.map e.f ≫ B.a ≫ g := by rw [e.h_assoc, hg]
  let q : B ⟶ t.pt := ⟨g, hcompat⟩
  have hq : e ≫ q = t.π := Monad.Algebra.Hom.ext hg
  refine ⟨q, hq, fun {m} hm => (cancel_epi e).1 ?_⟩
  exact hm.trans hq.symm

theorem forget_preservesMonomorphisms :
    Specs.UniversalAlgebra.forget_preservesMonomorphisms.{w, v, u} := by
  intro C _ _ _ T _ hT
  let := hasFactorization_monadAlgebra.{w, v, u} T hT
  constructor
  intro A B f hf
  let image := MorphismProperty.factorizationData
    ((MorphismProperty.regularEpi C).inverseImage T.forget)
    ((MorphismProperty.monomorphisms C).inverseImage T.forget) f
  let : Mono image.i := mono_of_mono_fac image.fac
  let k := IsKernelPair.id_of_mono image.i
  obtain ⟨colimit⟩ := isColimit_kernelPair_of_underlyingRegularEpi.{w, v, u}
    T hT image.i (𝟙 A) (𝟙 A) k image.hi
  let : IsIso image.i := isIso_of_regularEpi_of_mono _ (Cofork.IsColimit.regularEpi colimit)
  let : Mono (T.forget.map image.p) := image.hp
  rw [← image.fac, T.forget.map_comp]
  infer_instance

theorem forget_reflectsMonomorphisms :
    Specs.UniversalAlgebra.forget_reflectsMonomorphisms.{v, u} := by
  intro C _ T
  exact ⟨fun f hf => T.forget.mono_of_mono_map hf⟩

end UniversalAlgebra
