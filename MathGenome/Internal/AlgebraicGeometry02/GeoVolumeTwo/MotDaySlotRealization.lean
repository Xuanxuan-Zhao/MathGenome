import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDaySlotRealization
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayExtensionModels
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayStrongTransitions
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayMixedTransport
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayOperations

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayRimTransport
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDay.Restriction.SlotRealization
open Mot Mot.SmallCategories Mot.Day MotYonedaFree MotYonedaFree.Transport Operations Transitions
open Invariance SSet RimTransport MotMappingCore MotMappingCopowers
variable {U V T X : SSet.{v}}

abbrev Param (s : U ⟶ V) := fiberProduct s (evalAt V 1 0)

/-- Choose one Kan filler for all pairs of a point and a path starting at its image. -/
lemma universal [V.KanComplex] {s t : U ⟶ V} (w : Step s t) :
    ∃ K : Param s ⊗ Δ[1] ⟶ V,
      ι₀ ≫ K = second s (evalAt V 1 0) ≫ evalAt V 1 1 ∧
      ι₁ ≫ K = first s (evalAt V 1 0) ≫ t := by
  obtain ⟨H,l,r⟩ := w
  let d := first s (evalAt V 1 0)
  let p := second s (evalAt V 1 0)
  let L := (β_ (Param s) Δ[1]).hom ≫ uncurry p
  have e : ι₀ ≫ L = ι₀ ≫ (d ▷ Δ[1]) ≫ H := by
    rw [ι₀_comp_assoc,l]
    refine (end_uncurry p 0).trans ?_
    ext m x
    exact x.property.symm
  obtain ⟨K,a,b,_⟩ := MotKan.moveStart ⊥ _ _ e (by
    ext m x
    exact False.elim x.1.property)
  exact ⟨K,a.trans (end_uncurry p 1),by rw [b,ι₁_comp_assoc,r]⟩

variable {F G : SymmetricMonoidal.{v}} (E : SymmetricMonoidal.{v}) {n k : ℕ}
  (φ : Fin n → Option (Fin k)) (f : value F.val 1 ⟶ value G.val 1)
  (a : value F.val n ⟶ value G.val n)

abbrev origin (k : ℕ) :=
  Core.induced ((MonoidalClosed.pre (tuple f n)).app (power (value E.val 1) k) ≫ coord F E n k)

lemma compareMaps (k : ℕ) (h : NaturallyEquivalent (a ≫ segalMap G.val n)
    (segalMap F.val n ≫ tuple f n)) :
    NaturallyEquivalent ((MonoidalClosed.pre (tuple f n)).app (power (value E.val 1) k) ≫ coord F E n k)
      (coord G E n k ≫ (MonoidalClosed.pre a).app (value E.val k)) := by
  have q := postNat (preEquiv (rev h) (power (value E.val 1) k))
    ((ihom (value F.val n)).map (chart E k))
  simp only [pre_map,NatTrans.comp_app,Category.assoc] at q
  unfold coord
  rw [Category.assoc,(MonoidalClosed.pre a).naturality]
  exact q

section
variable [Quasicategory (value E.val 1)]

def pack (b : Bases F E φ T) : T ⟶ Active.space (value F.val n) (value E.val k) :=
  Core.bundle φ b ≫ Core.induced (coord F E n k)

lemma pack_pre (b : Bases F E φ T) (i : X ⟶ T) :
    i ≫ pack (F := F) E φ b = pack (F := F) E φ (fun o => i ≫ b o) := rfl

variable (C : Data.{u,v} (F := F) (G := G) E φ f T)

def path : T ⟶ Mapping Δ[1] (Active.space (value F.val n) (value E.val k)) :=
  curry (pack (F := F) E φ (fun o => uncurry (C.H o)))

lemma path_end (i : Fin 2) :
    path E φ f C ≫ evalAt _ 1 i = pack (F := F) E φ (fun o => C.H o ≫ evalAt _ 1 i) := by
  rw [← end_uncurry,path,uncurry_curry,pack_pre]
  simp only [end_uncurry]

lemma path_pre (i : X ⟶ T) : i ≫ path E φ f C = path E φ f (C.restrict i) := by
  rw [path,← curry_natural_left,pack_pre,path]
  apply congrArg curry
  apply congrArg (pack (F := F) E φ)
  funext o
  exact (uncurry_natural_left i (C.H o)).symm

/-- Block selection commutes with applying the unary component in every input. -/
lemma path_start :
    Flags.realize φ C.d ≫ origin (F := F) (G := G) (n := n) E f k =
      path E φ f C ≫ evalAt _ 1 0 := by
  rw [path_end]
  simp only [C.startEq]
  let d := fun o => C.d o ≫ Core.induced (operations.{u,v} (value G.val 1)
    (value E.val 1) (Core.arity φ o)).ι
  change (Core.bundle φ d ≫ Core.induced ((MonoidalClosed.pre (tuple f n)).app
    (power (value E.val 1) k))) ≫ Core.induced (coord F E n k) = _
  rw [Core.bundle_pre]
  rfl

def classify : T ⟶ Param (origin (F := F) (G := G) (n := n) E f k) :=
  pairOver (Flags.realize φ C.d) (path E φ f C) (path_start E φ f C)

lemma slots_pre (i : X ⟶ T) :
    i ≫ Flags.realize φ C.d = Flags.realize φ (C.restrict i).d := by
  apply (cancel_mono (core _).ι).mp
  rw [Category.assoc,Flags.realize_eq,Flags.realize_eq]
  rfl

lemma pair_pre {A B D : SSet.{v}} {s : A ⟶ D} {t : B ⟶ D}
    {a : T ⟶ A} {b : T ⟶ B} {a' : X ⟶ A} {b' : X ⟶ B}
    (i : X ⟶ T) (e : a ≫ s = b ≫ t) (e' : a' ≫ s = b' ≫ t)
    (l : i ≫ a = a') (r : i ≫ b = b') :
    i ≫ pairOver a b e = pairOver a' b' e' :=
  over_ext l r

lemma classify_pre (i : X ⟶ T) :
    i ≫ classify E φ f C = classify E φ f (C.restrict i) :=
  pair_pre i _ _ (slots_pre E φ f C i) (path_pre E φ f C i)

end

set_option maxHeartbeats 800000 in
/-- Pull the universal correction back along the bundled slot path. -/
lemma build (h : NaturallyEquivalent (a ≫ segalMap G.val n)
    (segalMap F.val n ≫ tuple f n)) :
    Nonempty (Rule.{u,v} (F := F) (G := G) E φ f a) := by
  have := valueQuasi E 1
  have := valueQuasi E k
  have := Core.powerQuasi (value E.val 1) k
  have : (Active.space (value F.val n) (value E.val k)).KanComplex := coreKan
  obtain ⟨K,l,r⟩ := universal (coreStep (compareMaps (F := F) (G := G) E f a k h))
  refine ⟨{ base := fun b => pack (F := F) E φ b
            base_eq := fun _ => rfl
            run := fun C =>
              { b := pack (F := F) E φ C.b
                d := Flags.realize φ C.d ≫ Core.induced (coord G E n k)
                K := (classify E φ f C ▷ Δ[1]) ≫ K
                startEq := ?_
                endEq := ?_ }
            run_b := fun _ => rfl
            run_d := fun _ => rfl
            natural := ?_ }⟩
  · rw [ι₀_comp_assoc,l,← Category.assoc]
    change path E φ f _ ≫ evalAt _ 1 1 = _
    rw [path_end]
    simp only [Normal.endEq]
  · rw [ι₁_comp_assoc,r]
    rfl
  · intro X T C i
    refine Comparison.ext rfl ?_ ?_
    · change i ≫ Flags.realize φ C.d ≫ Core.induced (coord G E n k) =
        Flags.realize φ (C.restrict i).d ≫ Core.induced (coord G E n k)
      rw [← Category.assoc,slots_pre]
    change (i ▷ Δ[1]) ≫ (classify E φ f C ▷ Δ[1]) ≫ K =
      (classify E φ f (C.restrict i) ▷ Δ[1]) ≫ K
    rw [← comp_whiskerRight_assoc,classify_pre]

section
variable {E : SymmetricMonoidal.{v}} {φ : Fin n → Option (Fin k)}
  {f : value F.val 1 ⟶ value G.val 1} {a : value F.val n ⟶ value G.val n}
  (r : Rule.{u,v} (F := F) (G := G) E φ f a)

/-- The base rule is natural even for bases with no given slot lifts. -/
lemma Rule.base_pre (b : Bases F E φ T) (i : X ⟶ T) :
    i ≫ r.base b = r.base (fun o => i ≫ b o) := by
  apply (cancel_mono (core _).ι).mp
  rw [Category.assoc,r.base_eq,r.base_eq]
  rfl

lemma Rule.slots [Quasicategory (value E.val 1)]
    (C : Data.{u,v} (F := F) (G := G) E φ f T) :
    (r.run C).d = Flags.realize φ C.d ≫ Core.induced (coord G E n k) := by
  apply (cancel_mono (core _).ι).mp
  rw [r.run_d]
  rfl

end
lemma liftRule
    (rim : RimTransport.Expected.active.{v})
    (hy : ∀ m, CategoricalEquivalence (restriction.{u,v} f (value E.val 1) m))
    (r : Rule.{u,v} (F := F) (G := G) E φ f a) : Lifts E φ f a r := by
  have := valueQuasi E 1
  have := valueQuasi E k
  intro T S C b hb R b₀ L l₀ l₁ J jb j₀ j₁
  obtain ⟨d,K,hd,hK,s,t⟩ := Invariance.compareOutputs f hy S.ι φ C.d b C.H C.startEq
    (fun o => (C.endEq o).trans (hb o).symm)
  let D : Data.{u,v} (F := F) (G := G) E φ f T := ⟨d,b,K,s,t⟩
  have e : D.restrict S.ι = C := Normal.ext (funext hd) (funext hb) (funext hK)
  have z : (r.run D).restrict S.ι = r.run C := by rw [r.natural,e]
  obtain ⟨W,w⟩ := rim a S (r.run D) R b₀ L l₀ (by rw [r.run_b]; exact l₁) J jb j₀
    (j₁.trans z.symm)
  exact ⟨D,W,rfl,e,w⟩

theorem realization_conditional (rim : RimTransport.Expected.active.{v}) :
    Expected.realization.{u,v} := by
  intro F G E j f hj he hy n k φ a ha
  obtain ⟨c,hc,coord,_⟩ := strongComparison j f hj
  have eq := coord n
  rw [Unary.uniqueRealization (hc n) ha] at eq
  obtain ⟨r⟩ := build.{u,v} (F := F) (G := G) E φ f a eq
  have := valueQuasi E 1
  exact ⟨r,liftRule E φ f a rim (hy _ he.2) r⟩

end GeoVolumeTwo.MotDay.Restriction.SlotRealization

universe v8_closure_21930a5279a6b71e_u0 v8_closure_21930a5279a6b71e_u1
theorem _root_.«GeoVolumeTwo».«MotDay».«Restriction».«SlotRealization».«realization» : _root_.«GeoVolumeTwo».«MotDay».«Restriction».«SlotRealization».«Expected».«realization».{v8_closure_21930a5279a6b71e_u0, v8_closure_21930a5279a6b71e_u1} :=
  @_root_.«GeoVolumeTwo».«MotDay».«Restriction».«SlotRealization».«realization_conditional».{v8_closure_21930a5279a6b71e_u0, v8_closure_21930a5279a6b71e_u1} (@_root_.«GeoVolumeTwo».«MotDay».«Restriction».«RimTransport».«active».{v8_closure_21930a5279a6b71e_u1})
