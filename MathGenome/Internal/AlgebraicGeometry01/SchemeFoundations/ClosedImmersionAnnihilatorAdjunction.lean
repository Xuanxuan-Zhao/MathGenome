import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClosedImmersionAnnihilatorAdjunction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomCochains
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.ClosedImmersionAnnihilatorAdjunction

open Specs.SchemeFoundations.ClosedImmersionAnnihilatorAdjunction
open _root_.SchemeFoundations.LineBundleSpecs

noncomputable section

set_option backward.isDefEq.respectTransparency false

open private homOn_ext from MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles
open private homAddPresheaf_isSheaf from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

section Annihilator

open _root_.SchemeFoundations.LineBundleSpecs
open SchemeFoundations.DerivedSheafHom.Cochains (localMapEquiv)

open private homOnFromSection from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private abbrev closedUnitMap {Z P : Scheme.{u}} (i : Z ⟶ P) :
    unit P ⟶ (push i).obj (unit Z) :=
  SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom

private theorem closedUnitMap_epi {Z P : Scheme.{u}} (i : Z ⟶ P)
    [IsClosedImmersion i] : Epi (closedUnitMap i) := by
  let F := SheafOfModules.toSheaf.{u} P.ringCatSheaf
  let e := F.map (closedUnitMap i)
  have : Epi e := by
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi e).mp
    rw [TopCat.Presheaf.isLocallySurjective_iff]
    intro U t x hx
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      P.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
    refine ⟨V, hVU, ?_, hxV⟩
    exact i.app_surjective V hV (
      ((push i).obj (unit Z)).presheaf.map (homOfLE hVU).op t)
  constructor
  intro T f g h
  apply F.map_injective
  apply (cancel_epi e).mp
  dsimp only [e]
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h]

private lemma valueAtOne_restrict {Z P : Scheme.{u}} {i : Z ⟶ P} {N : P.Modules}
    {U : P.Opens} (v : HomOn ((push i).obj (unit Z)) N U) (V : Over U) :
    v.val.apply V (1 : Γ(Z, i ⁻¹ᵁ V.left)) =
      N.presheaf.map V.hom.op (valueAtOne v) := by
  let f : V ⟶ Over.mk (𝟙 U) := Over.homMk V.hom
  have h := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (v.val.naturality f.op))
    (1 : Γ(Z, i ⁻¹ᵁ U))
  change v.val.apply V ((Z.presheaf.map ((Opens.map i.base).map V.hom).op) 1) =
    N.presheaf.map V.hom.op (valueAtOne v) at h
  simpa only [map_one] using h

private lemma closedUnit_apply {Z P : Scheme.{u}} {i : Z ⟶ P} {N : P.Modules}
    {U : P.Opens} (v : HomOn ((push i).obj (unit Z)) N U) (V : Over U) (a : Γ(P, V.left)) :
    v.val.apply V (i.app V.left a) = a • N.presheaf.map V.hom.op (valueAtOne v) := by
  rw [← valueAtOne_restrict v V]
  have h := v.map_smul V a (1 : Γ(Z, i ⁻¹ᵁ V.left))
  change v.val.apply V (i.app V.left a * (1 : Γ(Z, i ⁻¹ᵁ V.left))) =
    a • v.val.apply V (1 : Γ(Z, i ⁻¹ᵁ V.left)) at h
  simpa only [mul_one] using h

set_option synthInstance.maxHeartbeats 120000 in
/-- Evaluation at the unit section identifies the internal Hom from the
closed structure sheaf with the sections killed by the defining ideal. -/
theorem closedUnitHomOn {Z P : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i]
    (N : P.Modules) (U : P.Opens) :
    Function.Injective (valueAtOne (i := i) (N := N) (U := U)) ∧
      ∀ s : Γ(N, U), s ∈ Set.range (valueAtOne (i := i)) ↔ Annihilated i s := by
  let M := (push i).obj (unit Z)
  let e := localMapEquiv M N U
  let e₀ := localMapEquiv (unit P) N U
  have : Epi (closedUnitMap i) := closedUnitMap_epi i
  let q := (SheafOfModules.overFunctor P.ringCatSheaf U).map (closedUnitMap i)
  have : Epi q := by
    dsimp only [q]
    infer_instance
  let m (s : Γ(N, U)) := e₀ (homOnFromSection N U s)
  have hmap (v : HomOn M N U) : q ≫ e v = m (valueAtOne v) := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change v.val.apply V.unop (i.app V.unop.left r) =
      (show Γ(P, V.unop.left) from r) • N.presheaf.map V.unop.hom.op (valueAtOne v)
    exact closedUnit_apply v V.unop r
  constructor
  · intro v w h
    apply e.injective
    apply (cancel_epi q).mp
    rw [hmap, hmap, h]
  · intro s
    constructor
    · rintro ⟨v, rfl⟩ V j a
      have he := closedUnit_apply v (Over.mk j) a.val
      change v.val.apply (Over.mk j) (i.app V a.val) = _ at he
      have hzero : i.app V a.val = 0 := a.property
      rw [hzero] at he
      let m : Γ(M, V) ⟶ Γ(N, V) := v.val.app (op (Over.mk j))
      exact he.symm.trans m.hom.map_zero
    · intro hs
      have hker : kernel.ι q ≫ m s = 0 := by
        ext V r
        let a : Γ(P, V.unop.left) := (kernel.ι q).val.app V r
        have hq := congrArg (fun f => f.val.app V r) (kernel.condition q)
        change i.app V.unop.left a = 0 at hq
        change a • N.presheaf.map V.unop.hom.op s = 0
        exact hs V.unop.left V.unop.hom ⟨a, hq⟩
      let g := Abelian.epiDesc q (m s) hker
      refine ⟨e.symm g, ?_⟩
      have h := hmap (e.symm g)
      rw [Equiv.apply_symm_apply, Abelian.comp_epiDesc] at h
      have he := e₀.injective h
      have hv := congrArg (fun w : HomOn (unit P) N U =>
        w.val.apply (Over.mk (𝟙 U)) (1 : Γ(P, U))) he
      change (1 : Γ(P, U)) • N.presheaf.map (𝟙 U).op s =
        (1 : Γ(P, U)) • N.presheaf.map (𝟙 U).op (valueAtOne (e.symm g)) at hv
      simpa using hv.symm

end Annihilator

theorem evaluation : evaluationType.{u} := by
  intro Z X i _ N U
  exact closedUnitHomOn i N U

open private closed_pushforward_epi from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

theorem pushforward_preservesFiniteColimits {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] : PreservesFiniteColimits (push i) := by
  let F := push i
  apply (F.preservesFiniteColimits_iff_forall_exact_map_and_epi).mpr
  intro S hS
  have := hS.epi_g
  exact ⟨(F.preservesFiniteLimits_iff_forall_exact_map_and_mono.mp inferInstance S hS).1,
    closed_pushforward_epi i S.g⟩

section ClosedOpens

variable {Z P : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i]

/-- The largest ambient open whose preimage is the given open of the
closed subscheme. -/
def ambientOpen (V : Z.Opens) : P.Opens :=
  ⟨(i '' (V : Set Z)ᶜ)ᶜ, (i.isClosedEmbedding.isClosedMap _ V.isOpen.isClosed_compl).isOpen_compl⟩

theorem le_ambientOpen_iff (U : P.Opens) (V : Z.Opens) :
    U ≤ ambientOpen i V ↔ i ⁻¹ᵁ U ≤ V := by
  constructor
  · intro h z hz
    by_contra hz'
    exact (h hz) ⟨z, hz', rfl⟩
  · intro h x hx hV
    obtain ⟨z, hz, rfl⟩ := hV
    exact hz (h hx)

@[simp]
theorem preimage_ambientOpen (V : Z.Opens) : i ⁻¹ᵁ (ambientOpen i V) = V := by
  refine le_antisymm ((le_ambientOpen_iff i _ _).mp le_rfl) ?_
  intro z hz
  change i z ∉ i '' (V : Set Z)ᶜ
  rintro ⟨w, hw, e⟩
  exact hw ((i.isClosedEmbedding.injective e).symm ▸ hz)

theorem ambientOpen_mono : Monotone (ambientOpen i) := by
  intro U V h
  rw [le_ambientOpen_iff, preimage_ambientOpen]
  exact h

/-- The preimage functor on opens has this largest ambient representative
as right adjoint. -/
def ambientOpensAdjunction : Opens.map i.base ⊣ (ambientOpen_mono i).functor :=
  (show GaloisConnection (fun U => i ⁻¹ᵁ U) (ambientOpen i) from
    fun U V => (le_ambientOpen_iff i U V).symm).adjunction

end ClosedOpens

section Descent

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

private abbrev restrictAb (F : TopCat.Presheaf Ab.{u} X) {U V : X.Opens} (h : U ≤ V)
    (s : F.obj (op V)) : F.obj (op U) :=
  F.map (homOfLE h).op s

private lemma restrictAb_comp (F : TopCat.Presheaf Ab.{u} X) {U V W : X.Opens}
    (h : U ≤ V) (k : V ≤ W) (s : F.obj (op W)) :
    restrictAb F h (restrictAb F k s) = restrictAb F (h.trans k) s := by
  change F.map (homOfLE h).op (F.map (homOfLE k).op s) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- Sections of a sheaf supported on the closed image depend only on the preimage open. -/
theorem restriction_bijective_of_preimage_eq (F : TopCat.Sheaf Ab.{u} X)
    (hzero : ∀ V : X.Opens, i ⁻¹ᵁ V = ⊥ → Subsingleton (F.obj.obj (op V)))
    {U W : X.Opens} (h : U ≤ W) (e : i ⁻¹ᵁ U = i ⁻¹ᵁ W) :
    Function.Bijective (F.obj.map (homOfLE h).op) := by
  let C : X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let V := W ⊓ C
  have hv : i ⁻¹ᵁ V = ⊥ := by
    ext z
    exact ⟨fun hz ↦ hz.2 ⟨z, rfl⟩, False.elim⟩
  have cover : W ≤ U ⊔ V := by
    intro x hx
    by_cases hC : x ∈ Set.range i
    · obtain ⟨z, rfl⟩ := hC
      exact Or.inl (show z ∈ i ⁻¹ᵁ U by rw [e]; exact hx)
    · exact Or.inr ⟨hx, hC⟩
  let B : Bool → X.Opens := fun b ↦ if b then U else V
  let j (b : Bool) : B b ⟶ W := homOfLE (by cases b <;> simp [B, h, V])
  have hB : W ≤ ⨆ b, B b := cover.trans (sup_le
    (by simpa [B] using le_iSup B true) (by simpa [B] using le_iSup B false))
  constructor
  · intro s t hst
    apply F.eq_of_locally_eq₂ (homOfLE h) (homOfLE (inf_le_left : V ≤ W)) cover
      s t hst
    exact (hzero V hv).elim _ _
  · intro s
    let t (b : Bool) : F.obj.obj (op (B b)) :=
      match b with
      | true => s
      | false => 0
    have ht : TopCat.Presheaf.IsCompatible F.obj B t := by
      intro a b
      cases a <;> cases b
      · rfl
      · exact (hzero (V ⊓ U) (bot_unique (fun z hz ↦ (hv.le hz.1)))).elim _ _
      · exact (hzero (U ⊓ V) (bot_unique (fun z hz ↦ (hv.le hz.2)))).elim _ _
      · rfl
    obtain ⟨g, hg, _⟩ := F.existsUnique_gluing' B W j hB t ht
    exact ⟨g, hg true⟩

private abbrev descendAb (F : TopCat.Presheaf Ab.{u} X) : TopCat.Presheaf Ab.{u} Z :=
  (ambientOpen_mono i).functor.op ⋙ F

private lemma ambientOpen_inf (U V : Z.Opens) :
    ambientOpen i (U ⊓ V) = ambientOpen i U ⊓ ambientOpen i V := by
  apply le_antisymm
  · exact le_inf ((ambientOpen_mono i) inf_le_left) ((ambientOpen_mono i) inf_le_right)
  · rw [le_ambientOpen_iff]
    exact le_inf ((le_ambientOpen_iff i _ _).mp inf_le_left)
      ((le_ambientOpen_iff i _ _).mp inf_le_right)

private theorem descendAb_isSheaf (F : TopCat.Sheaf Ab.{u} X)
    (hzero : ∀ V : X.Opens, i ⁻¹ᵁ V = ⊥ → Subsingleton (F.obj.obj (op V))) :
    (descendAb i F.obj).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U s hs
  let W (a : ι) := ambientOpen i (U a)
  let V := ⨆ a, W a
  let T := ambientOpen i (⨆ a, U a)
  have hVT : V ≤ T := iSup_le fun a ↦ (ambientOpen_mono i) (le_iSup U a)
  have he : i ⁻¹ᵁ V = i ⁻¹ᵁ T := by
    rw [preimage_ambientOpen, Scheme.Hom.preimage_iSup]
    simp [W]
  have hcompat : TopCat.Presheaf.IsCompatible F.obj W s := by
    intro a b
    have h := hs a b
    change restrictAb F.obj ((ambientOpen_mono i) inf_le_left) (s a) =
      restrictAb F.obj ((ambientOpen_mono i) inf_le_right) (s b) at h
    have hh := congrArg (restrictAb F.obj (ambientOpen_inf i (U a) (U b)).ge) h
    rw [restrictAb_comp, restrictAb_comp] at hh
    exact hh
  obtain ⟨g, hg, hu⟩ := F.existsUnique_gluing W s hcompat
  let E := Equiv.ofBijective _ (restriction_bijective_of_preimage_eq i F hzero hVT he)
  refine ⟨E.symm g, ?_, ?_⟩
  · intro a
    change restrictAb F.obj ((ambientOpen_mono i) (le_iSup U a)) (E.symm g) = s a
    rw [← restrictAb_comp F.obj (le_iSup W a) hVT]
    exact (congrArg (restrictAb F.obj (le_iSup W a)) (E.apply_symm_apply g)).trans (hg a)
  · intro g' hg'
    apply E.injective
    rw [E.apply_symm_apply]
    apply hu
    intro a
    change restrictAb F.obj (le_iSup W a) (restrictAb F.obj hVT g') = s a
    rw [restrictAb_comp]
    exact hg' a

end Descent

section Coinduction

variable {Z X : Scheme.{u}} (i : Z ⟶ X)

private abbrev preimageHom {U V : X.Opens} (j : U ⟶ V) :
    (i ⁻¹ᵁ U) ⟶ (i ⁻¹ᵁ V) := (Opens.map i.base).map j

private abbrev closedHomAb (N : X.Modules) :=
  homAddPresheaf ((push i).obj (unit Z)) N

private lemma local_naturality {A B : X.Modules} {U : X.Opens} (v : HomOn A B U)
    {V W : X.Opens} (j : V ⟶ W) (k : W ⟶ U) (m : Γ(A, W)) :
    B.presheaf.map j.op (v.val.apply (Over.mk k) m) =
      v.val.apply (Over.mk (j ≫ k)) (A.presheaf.map j.op m) :=
  (NatTrans.naturality_apply v.val (Over.homMk j :
    Over.mk (j ≫ k) ⟶ Over.mk k).op m).symm

private lemma restrict_local_naturality {A B : X.Modules} {U : X.Opens}
    (v : HomOn A B U) {V W : Over U} (f : V ⟶ W) (s : Γ(A, W.left)) :
    B.presheaf.map f.left.op (v.val.apply W s) =
      v.val.apply V (A.presheaf.map f.left.op s) :=
  (NatTrans.naturality_apply v.val f.op s).symm

/-- Transpose a local map by sending a section `s` to the multiplication map
`b ↦ v (b • s)` on each subopen. -/
private def coinduce {M : Z.Modules} {N : X.Modules} {U : X.Opens}
    (v : HomOn ((push i).obj M) N U) (s : Γ(M, i ⁻¹ᵁ U)) :
    HomOn ((push i).obj (unit Z)) N U :=
  ⟨{ app V := AddCommGrpCat.ofHom
      { toFun := fun b ↦ v.val.apply V.unop
          ((show Γ(Z, i ⁻¹ᵁ V.unop.left) from b) • M.presheaf.map (preimageHom i V.unop.hom).op s)
        map_zero' := by
          change (v.val.app V).hom ((0 : Γ(Z, i ⁻¹ᵁ V.unop.left)) • M.presheaf.map (preimageHom i V.unop.hom).op s) = 0
          rw [zero_smul, map_zero]
        map_add' := by
          intro a b
          change (v.val.app V).hom
            (((show Γ(Z, i ⁻¹ᵁ V.unop.left) from a) + (show Γ(Z, i ⁻¹ᵁ V.unop.left) from b)) •
              M.presheaf.map (preimageHom i V.unop.hom).op s) = _
          rw [add_smul, map_add] }
     naturality V W f := by
       apply AddCommGrpCat.ext
       intro (b : Γ(Z, i ⁻¹ᵁ V.unop.left))
       change v.val.apply W.unop
           (Z.presheaf.map (preimageHom i f.unop.left).op b •
             M.presheaf.map (preimageHom i W.unop.hom).op s) =
         N.presheaf.map f.unop.left.op (v.val.apply V.unop
           (b • M.presheaf.map (preimageHom i V.unop.hom).op s))
       rw [restrict_local_naturality v f.unop]
       congr 1
       change _ = M.presheaf.map (preimageHom i f.unop.left).op (b • _)
       rw [M.map_smul]
       congr 1
       rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
       rfl },
   by
     intro V a b
     let k := M.presheaf.map (preimageHom i V.hom).op s
     change v.val.apply V ((i.app V.left a * (show Γ(Z, i ⁻¹ᵁ V.left) from b)) • k) =
       a • v.val.apply V ((show Γ(Z, i ⁻¹ᵁ V.left) from b) • k)
     rw [mul_smul]
     exact v.map_smul V a _⟩

private lemma coinduce_restrict {M : Z.Modules} {N : X.Modules} {U V : X.Opens}
    (j : V ⟶ U) (v : HomOn ((push i).obj M) N U) (s : Γ(M, i ⁻¹ᵁ U)) :
    (coinduce i v s).restrict j =
      coinduce i (v.restrict j) (M.presheaf.map (preimageHom i j).op s) := by
  apply homOn_ext
  intro W b
  change v.val.apply ((Over.map j).obj W)
      ((show Γ(Z, i ⁻¹ᵁ W.left) from b) • M.presheaf.map
        (preimageHom i (W.hom ≫ j)).op s) =
    v.val.apply ((Over.map j).obj W)
      ((show Γ(Z, i ⁻¹ᵁ W.left) from b) • M.presheaf.map (preimageHom i W.hom).op
        (M.presheaf.map (preimageHom i j).op s))
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private lemma coinduce_eval {M : Z.Modules} {N : X.Modules} {U : X.Opens}
    (v : HomOn ((push i).obj M) N U) (s : Γ(M, i ⁻¹ᵁ U)) :
    valueAtOne (coinduce i v s) = v.val.apply (Over.mk (𝟙 U)) s := by
  change v.val.apply (Over.mk (𝟙 U))
    ((1 : Γ(Z, i ⁻¹ᵁ U)) • M.presheaf.map (preimageHom i (𝟙 U)).op s) = _
  simp

@[instance_reducible] private def coinducedModule (N : X.Modules) (U : X.Opens) :
    Module Γ(Z, i ⁻¹ᵁ U) (HomOn ((push i).obj (unit Z)) N U) where
  smul r f := coinduce i f r
  one_smul f := by
    apply homOn_ext
    intro V b
    change f.val.apply V ((show Γ(Z, i ⁻¹ᵁ V.left) from b) *
      Z.presheaf.map (preimageHom i V.hom).op 1) = _
    rw [map_one, mul_one]
  mul_smul r s f := by
    apply homOn_ext
    intro V b
    change f.val.apply V ((show Γ(Z, i ⁻¹ᵁ V.left) from b) *
      Z.presheaf.map (preimageHom i V.hom).op (r * s)) =
      f.val.apply V (((show Γ(Z, i ⁻¹ᵁ V.left) from b) * Z.presheaf.map (preimageHom i V.hom).op r) *
        Z.presheaf.map (preimageHom i V.hom).op s)
    rw [map_mul, mul_assoc]
  smul_zero r := homOn_ext _ _ fun _ _ ↦ rfl
  smul_add r f g := homOn_ext _ _ fun _ _ ↦ rfl
  add_smul r s f := by
    apply homOn_ext
    intro V b
    change (f.val.app (op V)).hom ((show Γ(Z, i ⁻¹ᵁ V.left) from b) *
      Z.presheaf.map (preimageHom i V.hom).op (r + s)) =
      (f.val.app (op V)).hom ((show Γ(Z, i ⁻¹ᵁ V.left) from b) * Z.presheaf.map (preimageHom i V.hom).op r) +
      (f.val.app (op V)).hom ((show Γ(Z, i ⁻¹ᵁ V.left) from b) * Z.presheaf.map (preimageHom i V.hom).op s)
    rw [map_add, mul_add, map_add]
  zero_smul f := by
    apply homOn_ext
    intro V b
    change (f.val.app (op V)).hom ((show Γ(Z, i ⁻¹ᵁ V.left) from b) *
      Z.presheaf.map (preimageHom i V.hom).op 0) = 0
    rw [map_zero, mul_zero, map_zero]

end Coinduction

section RightAdjoint

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

private lemma emptySections (M : Z.Modules) :
    Subsingleton (Γ(M, (⊥ : Z.Opens))) := by
  let F : TopCat.Sheaf Ab.{u} Z := ⟨M.presheaf, M.isSheaf⟩
  exact AddCommGrpCat.isZero_iff_subsingleton.1
    ((isZero_zero Ab).of_iso
      (F.isTerminalOfEmpty.uniqueUpToIso (HasZeroObject.zeroIsTerminal (C := Ab))))


private def closedHomSheaf (N : X.Modules) : TopCat.Sheaf Ab.{u} X :=
  ⟨closedHomAb i N, homAddPresheaf_isSheaf _ _⟩

omit [IsClosedImmersion i] in
private lemma closedHom_disjoint (N : X.Modules) (V : X.Opens) (hV : i ⁻¹ᵁ V = ⊥) :
    Subsingleton ((closedHomAb i N).obj (op V)) := by
  constructor
  intro f g
  apply homOn_ext
  intro W b
  have hW : i ⁻¹ᵁ W.left = ⊥ :=
    bot_unique (hV ▸ i.preimage_mono W.hom.le)
  have he : Subsingleton (Γ(unit Z, i ⁻¹ᵁ W.left)) := hW ▸ emptySections (unit Z)
  have hb : b = 0 := he.elim _ _
  subst b
  exact ((f.val.app (op W)).hom.map_zero).trans ((g.val.app (op W)).hom.map_zero).symm

private abbrev fromRepresentative (V : Z.Opens) : i ⁻¹ᵁ ambientOpen i V ⟶ V :=
  eqToHom (preimage_ambientOpen i V)

/-- The sheaf on the closed subscheme obtained from the local maps out of the closed
structure sheaf. The action on local maps is by precomposition with multiplication. -/
private def rightObj (N : X.Modules) : Z.Modules := by
  let F := descendAb i (closedHomAb i N)
  letI (V : Z.Opensᵒᵖ) : Module (Z.ringCatSheaf.obj.obj V) (F.obj V) :=
    letI : Module Γ(Z, i ⁻¹ᵁ ambientOpen i V.unop) (F.obj V) :=
      coinducedModule i N (ambientOpen i V.unop)
    Module.compHom (F.obj V) (Z.presheaf.map (fromRepresentative i V.unop).op).hom
  refine ⟨PresheafOfModules.ofPresheaf F ?_, ?_⟩
  · intro V W f r s
    let j := (ambientOpen_mono i).functor.map f.unop
    change (coinduce i s (Z.presheaf.map (fromRepresentative i V.unop).op r)).restrict j =
      coinduce i (s.restrict j) (Z.presheaf.map (fromRepresentative i W.unop).op
        (Z.presheaf.map f r))
    rw [coinduce_restrict]
    congr 1
    change Γ(Z, V.unop) at r
    change Z.presheaf.map (preimageHom i j).op
      (Z.presheaf.map (fromRepresentative i V.unop).op r) =
        Z.presheaf.map (fromRepresentative i W.unop).op (Z.presheaf.map f r)
    calc
      _ = (Z.presheaf.map (fromRepresentative i V.unop).op ≫
          Z.presheaf.map (preimageHom i j).op) r := rfl
      _ = (Z.presheaf.map f ≫ Z.presheaf.map (fromRepresentative i W.unop).op) r := by
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
        rfl
      _ = _ := rfl
  · exact descendAb_isSheaf i (closedHomSheaf i N) (closedHom_disjoint i N)

private lemma unitOpen_le (U : X.Opens) : U ≤ ambientOpen i (i ⁻¹ᵁ U) :=
  (le_ambientOpen_iff i _ _).mpr le_rfl

private abbrev representativeInclusion (U : X.Opens) : U ⟶ ambientOpen i (i ⁻¹ᵁ U) :=
  homOfLE (unitOpen_le i U)

private def toLocal (N : X.Modules) (U : X.Opens) :
    Γ(rightObj i N, i ⁻¹ᵁ U) ≃ HomOn ((push i).obj (unit Z)) N U :=
  Equiv.ofBijective _ (restriction_bijective_of_preimage_eq i (closedHomSheaf i N)
    (closedHom_disjoint i N) (unitOpen_le i U) (preimage_ambientOpen i _).symm)

private lemma toLocal_add {N : X.Modules} {U : X.Opens}
    (s t : Γ(rightObj i N, i ⁻¹ᵁ U)) :
    toLocal i N U (s + t) = toLocal i N U s + toLocal i N U t :=
  (closedHomAb i N).map (representativeInclusion i U).op |>.hom.map_add s t

private lemma toLocal_restrict {N : X.Modules} {U V : X.Opens} (j : V ⟶ U)
    (s : Γ(rightObj i N, i ⁻¹ᵁ U)) :
    toLocal i N V ((rightObj i N).presheaf.map (preimageHom i j).op s) =
      (toLocal i N U s).restrict j := by
  change restrictAb (closedHomAb i N) (unitOpen_le i V)
    (restrictAb (closedHomAb i N) ((ambientOpen_mono i) ((preimageHom i j).le)) s) =
      restrictAb (closedHomAb i N) j.le
        (restrictAb (closedHomAb i N) (unitOpen_le i U) s)
  rw [restrictAb_comp, restrictAb_comp]

private lemma toLocal_smul {N : X.Modules} {U : X.Opens} (r : Γ(Z, i ⁻¹ᵁ U))
    (s : Γ(rightObj i N, i ⁻¹ᵁ U)) :
    toLocal i N U (r • s) = coinduce i (toLocal i N U s) r := by
  change (coinduce i s (Z.presheaf.map (fromRepresentative i (i ⁻¹ᵁ U)).op r)).restrict
      (representativeInclusion i U) = coinduce i (toLocal i N U s) r
  rw [coinduce_restrict]
  congr 1
  change Z.presheaf.map (preimageHom i (representativeInclusion i U)).op
    (Z.presheaf.map (fromRepresentative i (i ⁻¹ᵁ U)).op r) = r
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  change Z.presheaf.map (𝟙 (i ⁻¹ᵁ U)).op r = r
  simp

open private mapHomOn from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private abbrev postLocal {N K : X.Modules} {U : X.Opens} (g : N ⟶ K)
    (v : HomOn ((push i).obj (unit Z)) N U) :
    HomOn ((push i).obj (unit Z)) K U :=
  mapHomOn (𝟙 _) g v

private def rightMap {N K : X.Modules} (g : N ⟶ K) : rightObj i N ⟶ rightObj i K :=
  ⟨PresheafOfModules.homMk
    { app V := AddCommGrpCat.ofHom
        { toFun := postLocal i g
          map_zero' := by
            apply homOn_ext
            intro W b
            exact (g.app W.left).hom.map_zero
          map_add' := by
            intro s t
            apply homOn_ext
            intro W b
            exact (g.app W.left).hom.map_add _ _ }
      naturality V W f := by
        apply AddCommGrpCat.ext
        intro s
        apply homOn_ext
        intro T b
        rfl }
    (by
      intro V r s
      apply homOn_ext
      intro W b
      rfl)⟩

private def rightFunctor : X.Modules ⥤ Z.Modules where
  obj := rightObj i
  map := rightMap i
  map_id N := by
    apply Scheme.Modules.hom_ext
    intro U
    apply AddCommGrpCat.ext
    intro s
    apply homOn_ext
    intro V m
    rfl
  map_comp g h := by
    apply Scheme.Modules.hom_ext
    intro U
    apply AddCommGrpCat.ext
    intro s
    apply homOn_ext
    intro V m
    rfl

private instance : (rightFunctor i).Additive where
  map_add := by
    intro N K f g
    apply Scheme.Modules.hom_ext
    intro U
    apply AddCommGrpCat.ext
    intro s
    apply homOn_ext
    intro V m
    rfl

private def counitComponent (N : X.Modules) : (push i).obj (rightObj i N) ⟶ N :=
  ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom
        { toFun := fun s ↦ valueAtOne (toLocal i N U.unop s)
          map_zero' := by
            change valueAtOne (toLocal i N U.unop 0) = 0
            rw [show toLocal i N U.unop 0 = 0 from
              ((closedHomAb i N).map (representativeInclusion i U.unop).op).hom.map_zero]
            rfl
          map_add' := by
            intro s t
            change valueAtOne (toLocal i N U.unop (s + t)) =
              valueAtOne (toLocal i N U.unop s) + valueAtOne (toLocal i N U.unop t)
            rw [toLocal_add]
            rfl }
      naturality U V f := by
        apply AddCommGrpCat.ext
        intro s
        change valueAtOne (toLocal i N V.unop
          ((rightObj i N).presheaf.map (preimageHom i f.unop).op s)) =
            N.presheaf.map f (valueAtOne (toLocal i N U.unop s))
        rw [toLocal_restrict]
        change (toLocal i N U.unop s).val.apply (Over.mk f.unop)
          (1 : Γ(Z, i ⁻¹ᵁ V.unop)) = _
        exact valueAtOne_restrict (toLocal i N U.unop s) (Over.mk f.unop) }
    (by
      intro U a s
      change valueAtOne (toLocal i N U.unop (i.app U.unop a •
        (show Γ(rightObj i N, i ⁻¹ᵁ U.unop) from s))) =
          (show Γ(X, U.unop) from a) • valueAtOne (toLocal i N U.unop s)
      rw [toLocal_smul, coinduce_eval]
      simpa using closedUnit_apply (toLocal i N U.unop s) (Over.mk (𝟙 U.unop)) a)⟩

private lemma counitComponent_injective (N : X.Modules) (U : X.Opens) :
    Function.Injective ((counitComponent i N).app U) :=
  (closedUnitHomOn i N U).1.comp (toLocal i N U).injective

private lemma counitComponent_image (N : X.Modules) (U : X.Opens) (s : Γ(N, U)) :
    s ∈ Set.range ((counitComponent i N).app U) ↔ Annihilated i s := by
  rw [← (closedUnitHomOn i N U).2]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨toLocal i N U t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(toLocal i N U).symm t, congrArg valueAtOne ((toLocal i N U).apply_symm_apply t)⟩

private def counitNat : rightFunctor i ⋙ push i ⟶ 𝟭 X.Modules where
  app := counitComponent i
  naturality _ _ g := by
    apply Scheme.Modules.hom_ext
    intro U
    apply AddCommGrpCat.ext
    intro s
    rfl

end RightAdjoint

section LocalAdjunction

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
variable {N : X.Modules} {R M : Z.Modules}
variable (ε : (push i).obj R ⟶ N)
variable (hε : ∀ V, Function.Injective (ε.app V))
variable (himage : ∀ (V : X.Opens) (s : Γ(N, V)), Annihilated i s →
  s ∈ Set.range (ε.app V))

private lemma app_naturality {X : Scheme.{u}} {A B : X.Modules} (f : A ⟶ B)
    {V W : X.Opens} (j : V ⟶ W) (s : Γ(A, W)) :
    f.app V (A.presheaf.map j.op s) = B.presheaf.map j.op (f.app W s) :=
  NatTrans.naturality_apply f.mapPresheaf j.op s

omit [IsClosedImmersion i] in
private lemma map_image_annihilated {U : X.Opens} (v : HomOn ((push i).obj M) N U)
    (V : Over U) (s : Γ(M, i ⁻¹ᵁ V.left)) : Annihilated i (v.val.apply V s) := by
  intro W j a
  have he : N.presheaf.map j.op (v.val.apply V s) =
      v.val.apply (Over.mk (j ≫ V.hom)) (M.presheaf.map (preimageHom i j).op s) :=
    local_naturality v j V.hom s
  rw [he, ← v.map_smul (Over.mk (j ≫ V.hom)) a.val]
  have ha : i.app W a.val = 0 := a.property
  change (v.val.app (op (Over.mk (j ≫ V.hom)))).hom
    (i.app W a.val • M.presheaf.map (preimageHom i j).op s) = 0
  rw [ha, zero_smul, map_zero]

private def liftAt {U : X.Opens} (v : HomOn ((push i).obj M) N U)
    (V : Over U) (s : Γ(M, i ⁻¹ᵁ V.left)) : Γ(R, i ⁻¹ᵁ V.left) :=
  Classical.choose (himage V.left _ (map_image_annihilated i v V s))

omit [IsClosedImmersion i] in
private lemma liftAt_spec {U : X.Opens} (v : HomOn ((push i).obj M) N U)
    (V : Over U) (s : Γ(M, i ⁻¹ᵁ V.left)) :
    ε.app V.left (liftAt i ε himage v V s) = v.val.apply V s :=
  Classical.choose_spec (himage V.left _ (map_image_annihilated i v V s))

include hε in
private lemma liftAt_restrict {U : X.Opens} (v : HomOn ((push i).obj M) N U)
    {V W : Over U} (j : V ⟶ W) (s : Γ(M, i ⁻¹ᵁ W.left)) :
    R.presheaf.map (preimageHom i j.left).op (liftAt i ε himage v W s) =
      liftAt i ε himage v V (M.presheaf.map (preimageHom i j.left).op s) := by
  apply hε V.left
  rw [show ε.app V.left
      (R.presheaf.map (preimageHom i j.left).op (liftAt i ε himage v W s)) =
    N.presheaf.map j.left.op (ε.app W.left (liftAt i ε himage v W s)) from
      app_naturality ε j.left _]
  rw [liftAt_spec, liftAt_spec]
  exact restrict_local_naturality v j s

include hε in
private lemma liftAt_smul {U : X.Opens} (v : HomOn ((push i).obj M) N U)
    (V : Over U) (b : Γ(Z, i ⁻¹ᵁ V.left)) (s : Γ(M, i ⁻¹ᵁ V.left)) :
    liftAt i ε himage v V (b • s) = b • liftAt i ε himage v V s := by
  apply hε V.left
  apply N.isSheaf.section_ext
  intro x hx
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx V.left.isOpen
  let j : W ⟶ V.left := homOfLE hWV
  let T : Over U := Over.mk (j ≫ V.hom)
  let k : T ⟶ V := Over.homMk j
  let j' := preimageHom i j
  obtain ⟨a, ha⟩ := i.app_surjective W hW (Z.presheaf.map j'.op b)
  refine ⟨W, hWV, hxW, ?_⟩
  change N.presheaf.map j.op (ε.app V.left (liftAt i ε himage v V (b • s))) =
    N.presheaf.map j.op (ε.app V.left (b • liftAt i ε himage v V s))
  rw [← app_naturality ε j, ← app_naturality ε j]
  change ε.app W (R.presheaf.map j'.op (liftAt i ε himage v V (b • s))) =
    ε.app W (R.presheaf.map j'.op (b • liftAt i ε himage v V s))
  rw [R.map_smul, ← ha]
  change ε.app W (R.presheaf.map j'.op (liftAt i ε himage v V (b • s))) =
    ε.app W (a • (show Γ((push i).obj R, W) from
      R.presheaf.map j'.op (liftAt i ε himage v V s)))
  rw [ε.app_smul]
  have hleft := liftAt_restrict i ε hε himage v k (b • s)
  have hright := liftAt_restrict i ε hε himage v k s
  change R.presheaf.map j'.op _ = _ at hleft hright
  calc
    _ = ε.app W (liftAt i ε himage v T (M.presheaf.map j'.op (b • s))) :=
      congrArg (fun t : Γ(R, i ⁻¹ᵁ W) ↦ ε.app W t) hleft
    _ = v.val.apply T (M.presheaf.map j'.op (b • s)) :=
      liftAt_spec i ε himage v T _
    _ = (show Γ(X, T.left) from a) • v.val.apply T (M.presheaf.map j'.op s) := by
      rw [M.map_smul, ← ha]
      exact v.map_smul T a _
    _ = a • ε.app W (liftAt i ε himage v T (M.presheaf.map j'.op s)) :=
      congrArg (fun t : Γ(N, W) ↦ a • t) (liftAt_spec i ε himage v T _).symm
    _ = _ := congrArg (fun t : Γ(R, i ⁻¹ᵁ W) ↦ a • ε.app W t) hright.symm

private def liftLinear {U : X.Opens} (v : HomOn ((push i).obj M) N U) (V : Over U) :
    Γ(M, i ⁻¹ᵁ V.left) →ₗ[Γ(Z, i ⁻¹ᵁ V.left)] Γ(R, i ⁻¹ᵁ V.left) where
  toFun := liftAt i ε himage v V
  map_add' s t := by
    apply hε V.left
    rw [map_add, liftAt_spec, liftAt_spec, liftAt_spec]
    exact (v.val.app (op V)).hom.map_add s t
  map_smul' := liftAt_smul i ε hε himage v V

private abbrev representativeWithin {U : X.Opens} (W : Over (i ⁻¹ᵁ U)) : Over U :=
  Over.mk (homOfLE (inf_le_right : ambientOpen i W.left ⊓ U ≤ U))

private lemma preimage_representativeWithin {U : X.Opens} (W : Over (i ⁻¹ᵁ U)) :
    i ⁻¹ᵁ (representativeWithin i W).left = W.left := by
  change i ⁻¹ᵁ (ambientOpen i W.left ⊓ U) = W.left
  rw [i.preimage_inf, preimage_ambientOpen, inf_eq_left.mpr W.hom.le]

private abbrev restrictToRepresentative {U : X.Opens} (W : Over (i ⁻¹ᵁ U)) :
    i ⁻¹ᵁ (representativeWithin i W).left ⟶ W.left :=
  eqToHom (preimage_representativeWithin i W)

private abbrev restrictFromRepresentative {U : X.Opens} (W : Over (i ⁻¹ᵁ U)) :
    W.left ⟶ i ⁻¹ᵁ (representativeWithin i W).left :=
  eqToHom (preimage_representativeWithin i W).symm

private abbrev representativeWithinMap {U : X.Opens} {V W : Over (i ⁻¹ᵁ U)}
    (j : V ⟶ W) : representativeWithin i V ⟶ representativeWithin i W :=
  Over.homMk (homOfLE (inf_le_inf_right _ ((ambientOpen_mono i) j.left.le)))

private abbrev overPreimage {U : X.Opens} (V : Over U) : Over (i ⁻¹ᵁ U) :=
  Over.mk (preimageHom i V.hom)

private abbrev intoRepresentative {U : X.Opens} (V : Over U) :
    V ⟶ representativeWithin i (overPreimage i V) :=
  Over.homMk (homOfLE (le_inf (unitOpen_le i V.left) V.hom.le))

private abbrev sourceRestrict {X : Scheme.{u}} (A : X.Modules) {V W : X.Opens}
    (f : V ⟶ W) (s : Γ(A, W)) : Γ(A, V) := A.presheaf.map f.op s

private lemma sourceRestrict_comp {X : Scheme.{u}} (A : X.Modules) {V W T : X.Opens}
    (f : V ⟶ W) (g : W ⟶ T) (s : Γ(A, T)) :
    sourceRestrict A f (sourceRestrict A g s) = sourceRestrict A (f ≫ g) s := by
  change A.presheaf.map f.op (A.presheaf.map g.op s) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private lemma sourceRestrict_smul {X : Scheme.{u}} (A : X.Modules) {V W : X.Opens}
    (f : V ⟶ W) (r : Γ(X, W)) (s : Γ(A, W)) :
    sourceRestrict A f (r • s) = X.presheaf.map f.op r • sourceRestrict A f s :=
  A.map_smul f r s

private def localLift {U : X.Opens} (v : HomOn ((push i).obj M) N U) :
    HomOn M R (i ⁻¹ᵁ U) :=
  ⟨{ app W := M.presheaf.map (restrictToRepresentative i W.unop).op ≫
        AddCommGrpCat.ofHom (liftLinear i ε hε himage v
          (representativeWithin i W.unop)).toAddMonoidHom ≫
        R.presheaf.map (restrictFromRepresentative i W.unop).op
     naturality V W f := by
       apply AddCommGrpCat.ext
       intro s
       let j := representativeWithinMap i f.unop
       let j' := preimageHom i j.left
       change sourceRestrict R (restrictFromRepresentative i W.unop)
           (liftAt i ε himage v (representativeWithin i W.unop)
             (sourceRestrict M (restrictToRepresentative i W.unop)
               (sourceRestrict M f.unop.left s))) =
         sourceRestrict R f.unop.left
           (sourceRestrict R (restrictFromRepresentative i V.unop)
             (liftAt i ε himage v (representativeWithin i V.unop)
               (sourceRestrict M (restrictToRepresentative i V.unop) s)))
       have eq := liftAt_restrict i ε hε himage v j
         (sourceRestrict M (restrictToRepresentative i V.unop) s)
       change sourceRestrict R j' _ =
         liftAt i ε himage v (representativeWithin i W.unop)
           (sourceRestrict M j' (sourceRestrict M (restrictToRepresentative i V.unop) s)) at eq
       calc
         _ = sourceRestrict R (restrictFromRepresentative i W.unop)
           (liftAt i ε himage v (representativeWithin i W.unop)
             (sourceRestrict M j' (sourceRestrict M (restrictToRepresentative i V.unop) s))) := by
           rw [sourceRestrict_comp, sourceRestrict_comp]
           rfl
         _ = sourceRestrict R (restrictFromRepresentative i W.unop)
           (sourceRestrict R j' (liftAt i ε himage v (representativeWithin i V.unop)
             (sourceRestrict M (restrictToRepresentative i V.unop) s))) :=
           congrArg (sourceRestrict R (restrictFromRepresentative i W.unop)) eq.symm
         _ = _ := by
           rw [sourceRestrict_comp, sourceRestrict_comp]
           rfl },
    by
      intro W b s
      change sourceRestrict R (restrictFromRepresentative i W)
        (liftAt i ε himage v (representativeWithin i W)
          (sourceRestrict M (restrictToRepresentative i W) (b • s))) =
        b • sourceRestrict R (restrictFromRepresentative i W)
          (liftAt i ε himage v (representativeWithin i W)
            (sourceRestrict M (restrictToRepresentative i W) s))
      rw [sourceRestrict_smul, liftAt_smul i ε hε himage, sourceRestrict_smul]
      congr 1
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      change Z.presheaf.map (𝟙 W.left).op b = b
      simp⟩

private lemma localLift_onPreimage {U : X.Opens} (v : HomOn ((push i).obj M) N U)
    (V : Over U) (s : Γ(M, i ⁻¹ᵁ V.left)) :
    (localLift i ε hε himage v).val.apply (overPreimage i V) s =
      liftAt i ε himage v V s := by
  let W := overPreimage i V
  let j := intoRepresentative i V
  change sourceRestrict R (restrictFromRepresentative i W)
    (liftAt i ε himage v (representativeWithin i W)
      (sourceRestrict M (restrictToRepresentative i W) s)) = _
  change sourceRestrict R (preimageHom i j.left) _ = _
  have eq := liftAt_restrict i ε hε himage v j
    (sourceRestrict M (restrictToRepresentative i W) s)
  change sourceRestrict R (preimageHom i j.left) _ =
    liftAt i ε himage v V
      (sourceRestrict M (preimageHom i j.left) (sourceRestrict M (restrictToRepresentative i W) s)) at eq
  rw [eq, sourceRestrict_comp]
  change liftAt i ε himage v V (M.presheaf.map (𝟙 (i ⁻¹ᵁ V.left)).op s) = _
  simp

private lemma localLift_spec {U : X.Opens} (v : HomOn ((push i).obj M) N U)
    (V : Over U) (s : Γ(M, i ⁻¹ᵁ V.left)) :
    ε.app V.left ((localLift i ε hε himage v).val.apply (overPreimage i V) s) =
      v.val.apply V s := by
  rw [localLift_onPreimage, liftAt_spec]

private lemma homOn_ext_preimages {U : X.Opens} {A B : Z.Modules}
    (v w : HomOn A B (i ⁻¹ᵁ U))
    (h : ∀ (V : Over U) (s : Γ(A, i ⁻¹ᵁ V.left)),
      v.val.apply (overPreimage i V) s = w.val.apply (overPreimage i V) s) : v = w := by
  apply homOn_ext
  intro W s
  let V := representativeWithin i W
  let f : W ⟶ overPreimage i V := Over.homMk (restrictFromRepresentative i W)
  have hs : sourceRestrict A f.left (sourceRestrict A (restrictToRepresentative i W) s) = s := by
    rw [sourceRestrict_comp]
    change A.presheaf.map (𝟙 W.left).op s = s
    simp
  have eq := congrArg (sourceRestrict B f.left) (h V (sourceRestrict A (restrictToRepresentative i W) s))
  dsimp only [sourceRestrict] at eq hs
  rw [restrict_local_naturality v f, restrict_local_naturality w f] at eq
  exact Eq.mp (congrArg (fun t ↦ v.val.apply W t = w.val.apply W t) hs) eq

private def localUnlift {U : X.Opens} (w : HomOn M R (i ⁻¹ᵁ U)) :
    HomOn ((push i).obj M) N U :=
  ⟨{ app V := w.val.app (op (overPreimage i V.unop)) ≫ ε.app V.unop.left
     naturality V W j := by
       apply AddCommGrpCat.ext
       intro s
       let k : overPreimage i W.unop ⟶ overPreimage i V.unop :=
         Over.homMk (preimageHom i j.unop.left)
       change ε.app W.unop.left
         (w.val.apply (overPreimage i W.unop) (M.presheaf.map k.left.op s)) = _
       rw [← restrict_local_naturality w k]
       exact app_naturality ε j.unop.left _ },
    by
      intro V a s
      change ε.app V.left (w.val.apply (overPreimage i V) (i.app V.left a •
        (show Γ(M, i ⁻¹ᵁ V.left) from s))) =
          a • ε.app V.left (w.val.apply (overPreimage i V) s)
      rw [w.map_smul]
      exact ε.app_smul a _⟩

private def localAdjunctEquiv (U : X.Opens) :
    HomOn ((push i).obj M) N U ≃ HomOn M R (i ⁻¹ᵁ U) where
  toFun := localLift i ε hε himage
  invFun := localUnlift i ε
  left_inv v := homOn_ext _ _ (localLift_spec i ε hε himage v)
  right_inv w := by
    apply homOn_ext_preimages i
    intro V s
    exact hε V.left (localLift_spec i ε hε himage (localUnlift i ε w) V s)

end LocalAdjunction

section Adjunction

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

private abbrev topComponent {X : Scheme.{u}} (V : X.Opens) : Over (⊤ : X.Opens) :=
  Over.mk (homOfLE le_top : V ⟶ ⊤)

private def globalHomEquiv {X : Scheme.{u}} (A B : X.Modules) :
    (A ⟶ B) ≃ HomOn A B ⊤ where
  toFun f := ⟨Functor.whiskerLeft (Over.forget ⊤).op f.mapPresheaf,
    fun V r s ↦ f.app_smul r s⟩
  invFun v := ⟨PresheafOfModules.homMk
    { app U := v.val.app (op (topComponent U.unop))
      naturality U V j := by
        exact v.val.naturality
          (Over.homMk j.unop : topComponent V.unop ⟶ topComponent U.unop).op }
    (fun U r s ↦ v.map_smul (topComponent U.unop) r s)⟩
  left_inv f := by
    apply Scheme.Modules.hom_ext
    intro V
    rfl
  right_inv v := by
    apply homOn_ext
    intro V s
    cases V
    rfl

private abbrev localRightEquiv (M : Z.Modules) (N : X.Modules) :
    (((push i).obj M) ⟶ N) ≃ (M ⟶ (rightFunctor i).obj N) :=
  globalHomEquiv _ _ |>.trans
    ((localAdjunctEquiv i (counitComponent i N) (counitComponent_injective i N)
      (fun V s ↦ (counitComponent_image i N V s).mpr) (M := M) ⊤).trans
      (globalHomEquiv M (rightObj i N)).symm)

private lemma localRightEquiv_symm (M : Z.Modules) (N : X.Modules)
    (g : M ⟶ (rightFunctor i).obj N) :
    (localRightEquiv i M N).symm g = (push i).map g ≫ counitComponent i N := by
  apply Scheme.Modules.hom_ext
  intro V
  rfl

private def rightAdjunction : push i ⊣ rightFunctor i :=
  Adjunction.mkOfHomEquiv {
    homEquiv := localRightEquiv i
    homEquiv_naturality_left_symm f g := by
      rw [localRightEquiv_symm, localRightEquiv_symm, Functor.map_comp, Category.assoc]
    homEquiv_naturality_right f g := by
      apply (localRightEquiv i _ _).symm.injective
      rw [Equiv.symm_apply_apply, localRightEquiv_symm, Functor.map_comp, Category.assoc]
      have h := (counitNat i).naturality g
      change (push i).map ((rightFunctor i).map g) ≫ counitComponent i _ =
        counitComponent i _ ≫ g at h
      rw [h, ← Category.assoc, ← localRightEquiv_symm, Equiv.symm_apply_apply] }

private lemma rightAdjunction_counit (N : X.Modules) :
    (rightAdjunction i).counit.app N = counitComponent i N := by
  change (localRightEquiv i _ _).symm (𝟙 _) = _
  rw [localRightEquiv_symm]
  change (push i).map (𝟙 (rightObj i N)) ≫ counitComponent i N = counitComponent i N
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

theorem closedAdjunction : closedAdjunctionType.{u} := by
  intro Z X i _
  exact ⟨{
    right := rightFunctor i
    adj := rightAdjunction i
    exactPush := pushforward_preservesFiniteColimits i
    additiveRight := inferInstance
    counitInjective := fun N U ↦ rightAdjunction_counit i N ▸ counitComponent_injective i N U
    counitImage := fun N U s ↦ rightAdjunction_counit i N ▸ counitComponent_image i N U s }⟩

end Adjunction

section SheafHom

open Specs.SchemeFoundations.DerivedSheafHomCochains (InternalMaps)
open private homUnitIso_onHomOn from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomCochains

private def localHomModule {X : Scheme.{u}} (M N : X.Modules) : X.Modules :=
  ⟨homPresheaf M N, homAddPresheaf_isSheaf M N⟩

private def localHomIso {X : Scheme.{u}} (M N : X.Modules) :
    localHomModule M N ≅ internalHom M N :=
  haveI := LineBundles.homSections X M N
  (SheafOfModules.fullyFaithfulForget _).preimageIso (asIso (homToSheaf M N))

private lemma representLocal {X : Scheme.{u}} {M N : X.Modules} (U : X.Opens)
    (s : Γ(internalHom M N, U)) :
    ∃ v : HomOn M N U, (homToSheaf M N).app (op U) v = s := by
  let e := localHomIso M N
  exact ⟨e.inv.app U s, congrArg (fun f : internalHom M N ⟶ _ ↦ f.app U s) e.inv_hom_id⟩

variable {Z X : Scheme.{u}} {i : Z ⟶ X} [IsClosedImmersion i]
variable (A : ClosedAdjunction i)

private def sheafUnlift (M : Z.Modules) (N : X.Modules) :
    (push i).obj (localHomModule M (A.right.obj N)) ⟶ localHomModule ((push i).obj M) N :=
  ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom
        { toFun := localUnlift i (A.adj.counit.app N)
          map_zero' := by
            apply homOn_ext
            intro V s
            exact ((A.adj.counit.app N).app V.left).hom.map_zero
          map_add' := by
            intro w w'
            apply homOn_ext
            intro V s
            exact ((A.adj.counit.app N).app V.left).hom.map_add _ _ }
      naturality U V j := by
        apply AddCommGrpCat.ext
        intro s
        apply homOn_ext
        intro W t
        rfl }
    (by
      intro U r w
      apply homOn_ext
      intro V t
      let b : Γ(A.right.obj N, i ⁻¹ᵁ V.left) := w.val.apply (overPreimage i V) t
      change (A.adj.counit.app N).app V.left
        (Z.presheaf.map (preimageHom i V.hom).op (i.app U.unop r) • b) =
        X.presheaf.map V.hom.op r • (A.adj.counit.app N).app V.left b
      have he := congrArg (fun f : Γ(X, U.unop) ⟶ Γ(Z, i ⁻¹ᵁ V.left) ↦ f r)
        (i.naturality V.hom.op).symm
      change Z.presheaf.map (preimageHom i V.hom).op (i.app U.unop r) =
        i.app V.left (X.presheaf.map V.hom.op r) at he
      rw [he]
      exact (A.adj.counit.app N).app_smul _ _)⟩

private instance sheafUnlift_isIso (M : Z.Modules) (N : X.Modules) :
    IsIso (sheafUnlift A M N) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact (localAdjunctEquiv i (A.adj.counit.app N) (A.counitInjective N)
    (fun V s ↦ (A.counitImage N V s).mpr) (M := M) U).symm.bijective

private def sheafLiftIso (M : Z.Modules) (N : X.Modules) :
    internalHom ((push i).obj M) N ≅ (push i).obj (internalHom M (A.right.obj N)) :=
  (localHomIso _ _).symm ≪≫ (asIso (sheafUnlift A M N)).symm ≪≫
    (push i).mapIso (localHomIso _ _)

private lemma sheafLiftIso_onSections (M : Z.Modules) (N : X.Modules) (U : X.Opens)
    (v : HomOn ((push i).obj M) N U) :
    ∃ w : HomOn M (A.right.obj N) (i ⁻¹ᵁ U),
      (sheafLiftIso A M N).hom.app U ((homToSheaf _ _).app (op U) v) =
        (homToSheaf _ _).app (op (i ⁻¹ᵁ U)) w ∧
      ∀ (V : Over U) (t : Γ(M, i ⁻¹ᵁ V.left)),
        (A.adj.counit.app N).app V.left (w.val.apply (overPreimage i V) t) =
          v.val.apply V t := by
  let ε := A.adj.counit.app N
  let w := localLift i ε (A.counitInjective N) (fun V s ↦ (A.counitImage N V s).mpr) v
  have hw : (sheafUnlift A M N).app U w = v :=
    homOn_ext _ _ (localLift_spec i ε (A.counitInjective N) _ v)
  refine ⟨w, ?_, localLift_spec i ε (A.counitInjective N) _ v⟩
  let e := localHomIso ((push i).obj M) N
  let d := asIso (sheafUnlift A M N)
  have he : e.inv.app U (e.hom.app U v) = v := by
    exact congrArg (fun f : localHomModule ((push i).obj M) N ⟶ _ ↦ f.app U v) e.hom_inv_id
  have hd : d.inv.app U (d.hom.app U w) = w := by
    exact congrArg (fun f : (push i).obj (localHomModule M (A.right.obj N)) ⟶ _ ↦ f.app U w)
      d.hom_inv_id
  change (localHomIso M (A.right.obj N)).hom.app (i ⁻¹ᵁ U)
    (d.inv.app U (e.inv.app U (e.hom.app U v))) = _
  rw [he, ← hw]
  exact congrArg (fun t : HomOn M (A.right.obj N) (i ⁻¹ᵁ U) ↦
    (localHomIso M (A.right.obj N)).hom.app (i ⁻¹ᵁ U) t) hd

private theorem sheafLiftIso_naturality (H : InternalMaps.{u})
    {M M' : Z.Modules} {N N' : X.Modules} (f : M' ⟶ M) (g : N ⟶ N') :
    H.map ((push i).map f) g ≫ (sheafLiftIso A M' N').hom =
      (sheafLiftIso A M N).hom ≫ (push i).map (H.map f (A.right.map g)) := by
  apply Scheme.Modules.hom_ext
  intro U
  apply AddCommGrpCat.ext
  intro x
  obtain ⟨v, rfl⟩ := representLocal U x
  obtain ⟨v', hv', hv⟩ := H.app ((push i).map f) g U v
  obtain ⟨w, hw, h₁⟩ := sheafLiftIso_onSections A M N U v
  obtain ⟨w', hw', h₂⟩ := sheafLiftIso_onSections A M' N' U v'
  obtain ⟨w'', hw'', h₃⟩ := H.app f (A.right.map g) (i ⁻¹ᵁ U) w
  change (sheafLiftIso A M' N').hom.app U
      ((H.map ((push i).map f) g).app U ((homToSheaf _ _).app (op U) v)) =
    (H.map f (A.right.map g)).app (i ⁻¹ᵁ U)
      ((sheafLiftIso A M N).hom.app U ((homToSheaf _ _).app (op U) v))
  rw [hv', hw', hw, hw'']
  apply congrArg (fun t : HomOn M' (A.right.obj N') (i ⁻¹ᵁ U) ↦
    (homToSheaf _ _).app (op (i ⁻¹ᵁ U)) t)
  apply homOn_ext_preimages i
  intro V t
  apply A.counitInjective N' V.left
  rw [h₂, h₃]
  have eh := congrArg (fun k : (push i).obj (A.right.obj N) ⟶ N' ↦ k.app V.left
    (w.val.apply (overPreimage i V) (f.app (i ⁻¹ᵁ V.left) t))) (A.adj.counit.naturality g)
  simp only [Functor.comp_map, Scheme.Modules.Hom.comp_app, AddCommGrpCat.comp_apply,
    Functor.id_map, Scheme.Modules.pushforward_map_app] at eh
  change v'.val.apply V t = (A.adj.counit.app N').app V.left
    ((A.right.map g).app (i ⁻¹ᵁ V.left)
      (w.val.apply (overPreimage i V) (f.app (i ⁻¹ᵁ V.left) t)))
  exact (hv V t).trans
    ((congrArg (fun s : Γ(N, V.left) ↦ g.app V.left s)
      (h₁ V (f.app (i ⁻¹ᵁ V.left) t))).symm.trans eh.symm)

theorem sheafHom : sheafHomType.{u} := by
  intro Z X i _ A H
  refine ⟨{
    iso := sheafLiftIso A
    onSections := sheafLiftIso_onSections A
    naturality := sheafLiftIso_naturality A H
    unitIso := fun N ↦ sheafLiftIso A (unit Z) N ≪≫ (push i).mapIso (LineBundles.homUnitIso _)
    unitIso_counit := ?_ }⟩
  intro N U v
  obtain ⟨w, hw, h⟩ := sheafLiftIso_onSections A (unit Z) N U v
  change (A.adj.counit.app N).app U
    ((LineBundles.homUnitIso (A.right.obj N)).hom.app (i ⁻¹ᵁ U)
      ((sheafLiftIso A (unit Z) N).hom.app U ((homToSheaf _ _).app (op U) v))) = _
  rw [hw, homUnitIso_onHomOn]
  exact h (Over.mk (𝟙 U)) (1 : Γ(Z, i ⁻¹ᵁ U))

end SheafHom

end

end SchemeFoundations.ClosedImmersionAnnihilatorAdjunction
