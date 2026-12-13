import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayRelativeMotion
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayMotionFiltration
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayMotionOutputs
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayRelativeInterpolation

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayMotionFiltration
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayMotionHorns
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayMotionOutputs
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling
open Mot Mot.Day Interpolation SSet

lemma basedOfConnect
    {F G E : SymmetricMonoidal.{v}} {n : ℕ} {j : Vertex (strong F G)}
    {b : Vertex (strong F E)} {y : Vertex (Mapping Δ[2] Monoidal.Ambient.{v})}
    {d : Δ[n] ⟶ Mapping Δ[2] Monoidal.Ambient.{v}}
    (hy : Family.{u,v} j (SSet.const (X := Δ[n]) b) (SSet.const y))
    (h : Connect (SSet.const y) d ∂Δ[n].ι) :
    ∃ H : Δ[n] ⊗ Δ[1] ⟶ Mapping Δ[2] Monoidal.Ambient.{v},
      ι₀ ≫ H = SSet.const y ∧ ι₁ ≫ H = d ∧
      (∂Δ[n].ι ▷ _) ≫ H = SSet.const y ∧
      H ≫ edgeRestriction _ 2 = SSet.const ((forgetEndpoints _ _).app _ j) ∧
      H ≫ edgeRestriction _ 1 = SSet.const b ≫ forgetEndpoints _ _ := by
  obtain ⟨H,a,c,r,s,t⟩ := connectRealize h
  refine ⟨H,a,c,?_,?_,?_⟩
  · rw [r,comp_const,comp_const]
  · rw [s,hy.1,comp_const]
  · rw [t,hy.2.1,← Category.assoc,comp_const]

end GeoVolumeTwo.MotDay.Restriction.Relative.Filling

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Gluing
open Mot Mot.Day Interpolation SSet Opposite Transitions Long

variable {T : SSet.{v+1}}

def endpoints (y : Vertex (Mapping Δ[2] Monoidal.Ambient.{v}))
    (a : T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}) :
    Fin 2 → (T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}) :=
  fun i => if i = 0 then SSet.const y else a

variable {N : ℕ} {F G E : SymmetricMonoidal.{v}} {J : Vertex (strong F G)}
  {b : Δ[N] ⟶ strong F E}
  {h : Fin 2 → (Δ[N] ⟶ Mapping Δ[2] Monoidal.Ambient.{v})}

/-- All endpoint diagrams coincide on the specified subcomplex. When the parameter
covers the simplex, one of the two prescribed cofaces must contain the triangle. -/
private lemma agreeOnRegion (fam : ∀ j, Family.{u,v} J b (h j))
    (bd : ∀ j, ∂Δ[N].ι ≫ h 0 = ∂Δ[N].ι ≫ h j)
    {m : SimplexCategory} (x : (domain.{v} Δ[N]).obj (op m))
    (hx : x ∈ (fixedRegion N).obj _) (j : Fin 2) :
    endsAt h x 0 = endsAt h x j := by
  by_cases hs : Function.Surjective (stdSimplex.asOrderHom x.2.2)
  · obtain ⟨i,hi,he⟩ : ∃ i : Fin 3, (i = 1 ∨ i = 2) ∧
        i ∉ Set.range (stdSimplex.asOrderHom x.1) := by
      by_cases h₁ : 1 ∈ Set.range (stdSimplex.asOrderHom x.1)
      · exact ⟨2,Or.inr rfl,fun h₂ => hx ⟨h₁,h₂,hs⟩⟩
      · exact ⟨1,Or.inl rfl,h₁⟩
    obtain ⟨r,hr⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' (n := 1)
      (stdSimplex.objEquiv x.1) i (fun a ha => he ⟨a,ha⟩)
    have eq : h 0 ≫ edgeRestriction _ i = h j ≫ edgeRestriction _ i := by
      rcases hi with rfl | rfl
      · exact (fam 0).2.1.trans (fam j).2.1.symm
      · exact (fam 0).1.trans (fam j).1.symm
    have w := congrArg (fun p => uncurry (uncurry p)) eq
    unfold edgeRestriction at w
    rw [uncurry_pre_app,uncurry_pre_app,uncurry_natural_left,uncurry_natural_left] at w
    unfold endsAt
    rw [hr]
    have val := ConcreteCategory.congr_hom (NatTrans.congr_app w (op m))
      (show (base ⊗ (Δ[1] ⊗ Δ[N])).obj (op m) from
        (x.2.1,stdSimplex.objEquiv.symm r,x.2.2))
    exact val
  · let z : (∂Δ[N] : SSet.{v+1}).obj (op m) := ⟨x.2.2,hs⟩
    have w := congrArg (fun p => tile p x.2.1 (stdSimplex.objEquiv x.1) z) (bd j)
    rw [tilePre,tilePre] at w
    exact w

/-- At a fixed simplex the lift constant in time is unique. This forces compatibility
under every simplicial operator, including those crossing between the fixed faces. -/
private lemma uniqueFixedLift {m : SimplexCategory} (x : (domain.{v} Δ[N]).obj (op m))
    (e : ∀ j, endsAt h x 0 = endsAt h x j) :
    ∃! z : Data h m, z.val.1 = x ∧ ∀ i j, z.val.2.Still i j := by
  let c := endsAt h x 0
  let t : Track.{v} m :=
    { ob := c.ob
      act := fun i j l s g _ => c.act i j l s g
      inv := fun i j l s g _ => c.inv i j l s g rfl
      natural := fun i j l s g _ => c.natural i j l s g
      unit := fun i l s g _ => c.unit i l s g (MotMappingCore.LongHom.singletonFlag g)
      comp := fun i j k l s r q a b d _ => c.comp i j k l s r q a b d }
  refine ⟨⟨(x,t),fun _ _ _ _ _ _ _ _ => rfl,e⟩,⟨rfl,fun _ _ _ _ _ _ _ => rfl⟩,?_⟩
  rintro ⟨⟨y,p⟩,st,en⟩ ⟨hy,hs⟩
  change y = x at hy
  subst y
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change p = t
  have atZero : p.atTime 0 = c := en 0
  have obs : p.ob = c.ob := congrArg CoherentSimplex.ob atZero
  apply trackEq _ _ obs
  suffices ∀ C : Cell.{v} m, p.atTime 0 = C →
      HEq p.act (fun i j l s g (_ : Index l →o Fin 2) => C.act i j l s g) from this c atZero
  rintro _ rfl
  apply heq_of_eq
  funext i j l s g u
  exact hs i j l s g u _

/-- Extend the unique fixed lifts and keep their strict equations in every degree. -/
private lemma sectionWithFixedTracks (fam : ∀ j, Family.{u,v} J b (h j))
    (bd : ∀ j, ∂Δ[N].ι ≫ h 0 = ∂Δ[N].ι ≫ h j)
    (ext : Ext (fixedRegion N).ι (proj h) (𝟙 _)) :
    ∃ s : domain Δ[N] ⟶ total h, s ≫ proj h = 𝟙 _ ∧
      ∀ (m : SimplexCategory) (x : (domain Δ[N]).obj (op m)),
        x ∈ (fixedRegion N).obj _ → ∀ i j, (s.app _ x).val.2.Still i j := by
  let S := fixedRegion.{v} N
  have uniq (m : SimplexCategoryᵒᵖ) (x : S.toSSet.obj m) :
      ∃! z : Data h m.unop, z.val.1 = x.val ∧ ∀ i j, z.val.2.Still i j :=
    uniqueFixedLift x.val (agreeOnRegion fam bd x.val x.property)
  let a (m : SimplexCategoryᵒᵖ) (x : S.toSSet.obj m) : Data h m.unop :=
    Classical.choose (uniq m x)
  have ha (m : SimplexCategoryᵒᵖ) (x : S.toSSet.obj m) :
      (a m x).val.1 = x.val ∧ ∀ i j, (a m x).val.2.Still i j :=
    (Classical.choose_spec (uniq m x)).1
  let r : S.toSSet ⟶ total h :=
    { app m := ↾(a m)
      naturality := by
        intro k l f
        apply ConcreteCategory.hom_ext
        intro x
        symm
        apply (Classical.choose_spec (uniq l (S.toSSet.map f x))).2
        refine ⟨congrArg ((domain Δ[N]).map f) (ha k x).1,?_⟩
        intro i j m t g p q
        exact (ha k x).2 _ _ _ _ (admissible_image f.unop g) p q }
  have over : r ≫ proj h = S.ι ≫ 𝟙 _ := by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    exact fun x => (ha m x).1
  obtain ⟨s,hs,hp⟩ := ext r over
  refine ⟨s,hp,?_⟩
  intro m x hx
  let z : S.toSSet.obj (op m) := ⟨x,hx⟩
  have e : s.app _ x = a _ z := ConcreteCategory.congr_hom (NatTrans.congr_app hs (op m)) z
  rw [e]
  exact (ha _ z).2

/-- Read the section on all triples. The second fixed side misses triangle vertex 1,
and a boundary parameter misses a vertex of the parameter simplex. -/
private lemma connectFromRegion (fam : ∀ j, Family.{u,v} J b (h j))
    (bd : ∀ j, ∂Δ[N].ι ≫ h 0 = ∂Δ[N].ι ≫ h j)
    (ext : Ext (fixedRegion N).ι (proj h) (𝟙 _)) :
    Connect (h 0) (h 1) ∂Δ[N].ι := by
  obtain ⟨s,hp,fixed⟩ := sectionWithFixedTracks fam bd ext
  have read {m : SimplexCategory} (x : (domain Δ[N]).obj (op m)) :
      (s.app _ x).val.2.Stable (stdSimplex.objEquiv x.1) ∧
      ∀ j, (s.app _ x).val.2.atTime j = endsAt h x j := by
    have projEq : (s.app _ x).val.1 = x :=
      congrArg (fun p : domain Δ[N] ⟶ domain Δ[N] => p.app _ x) hp
    have e := (s.app _ x).property
    rw [projEq] at e
    exact e
  let M : Motion.{v} Δ[N] :=
    { track := fun x t z => (s.app _ (stdSimplex.objEquiv.symm t,x,z)).val.2
      stable := fun x t z => (read (stdSimplex.objEquiv.symm t,x,z)).1
      natural := by
        intro m l x t z α
        let w : (domain Δ[N]).obj (op m) := (stdSimplex.objEquiv.symm t,x,z)
        exact congrArg (fun a : Data h l => a.val.2) (s.naturality_apply α.op w).symm }
  have starts (j) : M.Starts (h j) j :=
    fun _ x t z => (read (stdSimplex.objEquiv.symm t,x,z)).2 j
  refine ⟨M,starts 0,starts 1,?_,?_⟩
  · intro m x t z
    apply fixed m (stdSimplex.objEquiv.symm (t ≫ SimplexCategory.δ (1 : Fin 3)),x,z)
    rintro ⟨⟨i,hi⟩,_⟩
    exact Fin.succAbove_ne (1 : Fin 3) (t.toOrderHom i) hi
  · intro m x t z
    exact fixed m (stdSimplex.objEquiv.symm t,x,z.val) (fun H => z.property H.2.2)

end GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Gluing

end

namespace GeoVolumeTwo.MotDay.Restriction.Relative
open Mot Mot.Day SSet Filling

/-- Based comparison in every dimension, conditional on the filtration, horn
and simultaneous output lifting results. -/
theorem basedComparison_conditional.{u,v}
    (filtration : Gluing.Expected.filtration.{max (u+1) v})
    (horns : Gluing.Expected.horns.{u,max (u+1) v})
    (outputs : Gluing.Expected.outputs.{u,max (u+1) v}) :
    Expected.basedComparison.{u,v} := by
  intro X _ _ F e _ yon _ _ _ G q J f _ hj _ _ _ _ equivs E present compatible
    N b₀ y d hy hd boundary
  obtain ⟨κ,hκ⟩ := present.1
  have : (value E.val 1).Quasicategory := hκ.1
  let h := Gluing.endpoints y d
  have fam : ∀ i, Family.{u,_} J (SSet.const b₀) (h i) := by
    intro i
    fin_cases i
    · exact hy
    · exact hd
  have bd : ∀ i, ∂Δ[N].ι ≫ h 0 = ∂Δ[N].ι ≫ h i := by
    intro i
    fin_cases i
    · rfl
    · change ∂Δ[N].ι ≫ SSet.const y = ∂Δ[N].ι ≫ d
      rw [boundary,comp_const]
  have eqv := equivs (value E.val 1) present.2
  have localLifts := @horns F G E J f compatible hj eqv N (SSet.const b₀) h fam
  have lastLift := @outputs F G E J N (SSet.const b₀) h fam
  have extend := filtration (Gluing.proj h) localLifts.1 localLifts.2 lastLift
  have cmp := Gluing.connectFromRegion (h := h) fam bd extend
  exact basedOfConnect hy cmp

end GeoVolumeTwo.MotDay.Restriction.Relative

universe v8_closure_4102bff22f18d9cd_u0 v8_closure_4102bff22f18d9cd_u1
theorem _root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«basedComparison» : _root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Expected».«basedComparison».{v8_closure_4102bff22f18d9cd_u0, v8_closure_4102bff22f18d9cd_u1} :=
  @_root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«basedComparison_conditional».{v8_closure_4102bff22f18d9cd_u0, v8_closure_4102bff22f18d9cd_u1} (@_root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Filling».«Gluing».«filtration».{(max (v8_closure_4102bff22f18d9cd_u0 + 1) v8_closure_4102bff22f18d9cd_u1)}) (@_root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Filling».«Gluing».«horns».{v8_closure_4102bff22f18d9cd_u0, (max (v8_closure_4102bff22f18d9cd_u0 + 1) v8_closure_4102bff22f18d9cd_u1)}) (@_root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Filling».«Gluing».«outputs».{v8_closure_4102bff22f18d9cd_u0, (max (v8_closure_4102bff22f18d9cd_u0 + 1) v8_closure_4102bff22f18d9cd_u1)})
