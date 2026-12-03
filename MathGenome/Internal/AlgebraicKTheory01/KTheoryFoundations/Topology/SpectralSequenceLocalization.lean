import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.SpectralSequenceLocalization

/-!
# Localization of first-quadrant spectral sequences

An exact localization commutes with each page transition. A comparison on E²
therefore gives comparisons on the stabilized pages, and short exact sequences
of successive filtration levels carry them to the given abutment map.

The monoid-ring construction and the constant-coefficient nerve contraction
supply the algebraic comparisons used in the group-completion calculation.
-/

open CategoryTheory CategoryTheory.Limits Category Opposite
open scoped Simplicial MonoidAlgebra

namespace KTheoryFoundations.SpectralSequenceLocalization

universe u v

noncomputable section

section Modules

variable {R : Type u} [CommRing R] [Small.{v} R]

theorem mapsLocalizedPages : MapsLocalizedPages.{u,v} := by
  intro R _ _ D E E' f
  exact ⟨(mapSequenceFunctor (localize D) homologicalShape 1).map f, fun _ _ => rfl⟩

private theorem successorPageIso {C : Type*} [Category* C] [Abelian C]
    {E E' : FirstQuadrant C} (f : E ⟶ E') (r : ℤ) (hr : 1 ≤ r)
    (h : ∀ pq, IsIso ((f.hom r hr).f pq)) (r' : ℤ) (hr' : 1 ≤ r')
    (hrr' : r + 1 = r') (pq : ℕ × ℕ) : IsIso ((f.hom r' hr').f pq) := by
  subst r'
  let : ∀ pq, IsIso ((f.hom r hr).f pq) := h
  let : IsIso (f.hom r hr) := HomologicalComplex.Hom.isIso_of_components _
  have hcomm := f.comm r (r + 1) pq rfl hr
  have : IsIso ((E.iso r (r + 1) pq rfl hr).hom ≫ (f.hom (r + 1)).f pq) := by
    rw [← hcomm]
    infer_instance
  exact IsIso.of_isIso_comp_left (E.iso r (r + 1) pq rfl hr).hom _

theorem pagesIsoFromTwo : PagesIsoFromTwo.{u,v} := by
  intro R _ _ D E E' f h₂ r hr
  let g := (mapSequenceFunctor (localize D) homologicalShape 1).map f
  have h : ∀ n : ℕ, ∀ pq, IsIso ((g.hom (2 + (n : ℤ)) (by omega)).f pq) := by
    intro n
    induction n with
    | zero => exact h₂
    | succ n ih =>
      intro pq
      exact successorPageIso g _ (by omega) ih _ (by omega) (by omega) pq
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = 2 + (m : ℤ) := ⟨(r - 2).toNat, by omega⟩
  exact h m

theorem localizedGradedQuotient : LocalizedGradedQuotient.{u,v} := by
  intro R _ _ D H n F p
  let L := localize D
  let i := L.map (step F p)
  refine ⟨PreservesCokernel.iso L (step F p) ≪≫ ModuleCat.cokernelIsoRangeQuotient i, ?_⟩
  change L.map (cokernel.π (step F p)) ≫
    (PreservesCokernel.iso L (step F p)).hom ≫
    (ModuleCat.cokernelIsoRangeQuotient i).hom = _
  rw [← Category.assoc, PreservesCokernel.π_iso_hom,
    ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom]

variable {H K : ModuleCat.{v} R} {n : ℕ}

omit [Small.{v} R] in
private theorem stepMono (F : FiniteFiltration H n) (p : ℕ) : Mono (step F p) :=
  (ModuleCat.mono_iff_injective _).2 fun _ _ h =>
    Subtype.ext (congrArg (fun y : F.level (p + 1) => (y : H)) h)

omit [Small.{v} R] in
private theorem gradedShortExact (F : FiniteFiltration H n) (p : ℕ) :
    (ShortComplex.cokernelSequence (step F p)).ShortExact where
  exact := ShortComplex.cokernelSequence_exact _
  mono_f := stepMono F p
  epi_g := inferInstance

private def gradedShortMap {F : FiniteFiltration H n} {G : FiniteFiltration K n}
    (f : H ⟶ K) (hf : ∀ p x, x ∈ F.level p → f x ∈ G.level p) (p : ℕ) :
    ShortComplex.cokernelSequence (step F p) ⟶ ShortComplex.cokernelSequence (step G p) where
  τ₁ := atLevel f hf p
  τ₂ := atLevel f hf (p + 1)
  τ₃ := gradedMap f hf p
  comm₁₂ := rfl
  comm₂₃ := by
    change _ ≫ _ = cokernel.π (step F p) ≫ _
    dsimp only [gradedMap, cokernel.map]
    exact (cokernel.π_desc _ _ _).symm

omit [Small.{v} R] in
private theorem bottomLevelZero (F : FiniteFiltration H n) :
    IsZero (levelModule (F.level 0)) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  constructor
  intro x y
  have h (z : F.level 0) : (z : H) = 0 := by
    exact (Submodule.mem_bot R).1 ((le_of_eq F.bottom) z.property)
  exact Subtype.ext ((h x).trans (h y).symm)

private abbrev levelIncl (P : Submodule R H) : levelModule P ⟶ H := ModuleCat.ofHom P.subtype

omit [Small.{v} R] in
private theorem topLevelIso (F : FiniteFiltration H n) :
    IsIso (levelIncl (F.level (n + 1))) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(F.level (n + 1)).subtype_injective, fun x => ⟨⟨x, ?_⟩, rfl⟩⟩
  rw [F.top]
  exact Submodule.mem_top

private theorem filteredIso (D : Submonoid R)
    {F : FiniteFiltration H n} {G : FiniteFiltration K n}
    (f : H ⟶ K) (hf : ∀ p x, x ∈ F.level p → f x ∈ G.level p)
    (h : ∀ p ≤ n, IsIso ((localize D).map (gradedMap f hf p))) :
    IsIso ((localize D).map f) := by
  let L := localize D
  have hlevel : ∀ p ≤ n + 1, IsIso (L.map (atLevel f hf p)) := by
    intro p
    induction p with
    | zero =>
      intro _
      exact (L.map_isZero (bottomLevelZero F)).isIso (L.map_isZero (bottomLevelZero G)) _
    | succ p ih =>
      intro hp
      have h₁ := ih (by omega)
      have h₃ := h p (by omega)
      exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃'
        (L.mapShortComplex.map (gradedShortMap f hf p))
        ((gradedShortExact F p).map_of_exact L) ((gradedShortExact G p).map_of_exact L)
        h₁ h₃
  let := hlevel (n + 1) le_rfl
  let := topLevelIso F
  let := topLevelIso G
  have he : L.map (levelIncl (F.level (n + 1))) ≫ L.map f =
      L.map (atLevel f hf (n + 1)) ≫ L.map (levelIncl (G.level (n + 1))) := by
    rw [← L.map_comp, ← L.map_comp]
    rfl
  have : IsIso (L.map (levelIncl (F.level (n + 1))) ≫ L.map f) := he ▸ inferInstance
  exact IsIso.of_isIso_comp_left (L.map (levelIncl (F.level (n + 1)))) (L.map f)

theorem localizedAbutmentIso : LocalizedAbutmentIso.{u,v} := by
  intro R _ _ D E E' a n H K F G f hf hstab h₂
  let L := localize D
  apply filteredIso D f hf
  intro p hp
  obtain ⟨r, hr, e, e', hcomm⟩ := hstab p hp
  have := pagesIsoFromTwo D a h₂ r hr (p, n - p)
  have he := congrArg (fun g => L.map g) hcomm
  simp only [L.map_comp] at he
  have : IsIso (L.map e.hom ≫ L.map (gradedMap f hf p)) := by
    rw [← he]
    infer_instance
  exact IsIso.of_isIso_comp_left (L.map e.hom) _

theorem columnZeroAbutmentIso : ColumnZeroAbutmentIso.{u,v} := by
  intro R _ _ D E E' a n H K F G f hf hstab hE hE' hzero
  refine localizedAbutmentIso D a n H K F G f hf hstab ?_
  rintro ⟨p, q⟩
  cases p with
  | zero => exact hzero q
  | succ p =>
    exact ((localize D).map_isZero (hE (p + 1) q (by omega))).isIso
      (hE' (p + 1) q (by omega)) _

end Modules

section DirectSum

variable {R : Type u} [CommRing R] [Small.{v} R] (D : Submonoid R)

private abbrev localizationRestriction :=
  ModuleCat.restrictScalars.{v} (algebraMap R (Localization D))

private instance restrictionTower (Y : ModuleCat.{v} (Localization D)) :
    IsScalarTower R (Localization D) ((localizationRestriction D).obj Y) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

omit [Small.{v} R] in
private theorem restrictionUnits (Y : ModuleCat.{v} (Localization D)) (d : D) :
    IsUnit (algebraMap R (Module.End R ((localizationRestriction D).obj Y)) d.val) := by
  let Z := (localizationRestriction D).obj Y
  let ρ : Localization D →ₐ[R] Module.End R Z := Algebra.lsmul R R Z
  have he : ρ (algebraMap R (Localization D) d.val) = algebraMap R (Module.End R Z) d.val :=
    ρ.commutes _
  rw [← he]
  exact (IsLocalization.map_units (Localization D) d).map ρ.toRingHom

private def localizationTranspose (X : ModuleCat.{v} R) (Y : ModuleCat.{v} (Localization D)) :
    ((localize D).obj X ⟶ Y) ≃ (X ⟶ (localizationRestriction D).obj Y) where
  toFun f := by
    let f' : X.localizedModule D →ₗ[Localization D] (localizationRestriction D).obj Y := f.hom
    let l : X.localizedModule D →ₗ[R] (localizationRestriction D).obj Y := f'.restrictScalars R
    exact ConcreteCategory.ofHom (C := ModuleCat R) (X := X)
      (Y := (localizationRestriction D).obj Y) (l.comp (X.localizedModuleMkLinearMap D))
  invFun g := ModuleCat.ofHom <| LinearMap.extendScalarsOfIsLocalization D (Localization D)
    (M := X.localizedModule D) (N := (localizationRestriction D).obj Y)
    (IsLocalizedModule.lift D (X.localizedModuleMkLinearMap D) g.hom (restrictionUnits D Y))
  left_inv f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let f' : X.localizedModule D →ₗ[Localization D] (localizationRestriction D).obj Y := f.hom
    exact DFunLike.congr_fun
      (IsLocalizedModule.lift_unique D (X.localizedModuleMkLinearMap D) _
        (restrictionUnits D Y) (f'.restrictScalars R) rfl) x
  right_inv g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact IsLocalizedModule.lift_apply D (X.localizedModuleMkLinearMap D)
      g.hom (restrictionUnits D Y) x

private theorem localize_naturality {X Y : ModuleCat.{v} R} (f : X ⟶ Y) (x : X) :
    (localize D).map f (X.localizedModuleMkLinearMap D x) =
      Y.localizedModuleMkLinearMap D (f x) :=
  DFunLike.congr_fun (IsLocalizedModule.map_comp D
    (X.localizedModuleMkLinearMap D) (Y.localizedModuleMkLinearMap D) f.hom) x

/-- Module localization is left adjoint to restriction along the localization map. -/
def localizationAdjunction : localize D ⊣ localizationRestriction D :=
  Adjunction.mkOfHomEquiv {
    homEquiv := localizationTranspose D
    homEquiv_naturality_left_symm := by
      intro X' X Y f g
      apply (localizationTranspose D X' Y).injective
      rw [Equiv.apply_symm_apply]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change g (f x) = ((localizationTranspose D X Y).symm g)
        ((localize D).map f (X'.localizedModuleMkLinearMap D x))
      rw [localize_naturality]
      exact (IsLocalizedModule.lift_apply D (X.localizedModuleMkLinearMap D)
        g.hom (restrictionUnits D Y) (f x)).symm
    homEquiv_naturality_right := by
      intros
      ext
      rfl }

theorem localizedDirectSum : LocalizedDirectSum.{u,v} := by
  intro R _ _ D ι A
  let : (localize D).IsLeftAdjoint := (localizationAdjunction D).isLeftAdjoint
  have : IsIso (sigmaComparison (localize D) A) := inferInstance
  exact ⟨asIso (sigmaComparison (localize D) A), fun i => Sigma.ι_comp_desc _ i⟩
end DirectSum

section Nerve

variable {C : Type u} [SmallCategory C] {o : C} (ho : IsInitial o)
variable {R : Type v} [Ring R] (A : ModuleCat.{u} R)
open ComposableArrows

private abbrev prepend {n : ℕ} (s : ComposableArrows C n) :=
  s.precomp (ho.to s.left)

private abbrev simplexFun {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    Fin (n + 1) ⥤ Fin (m + 1) :=
  (SimplexCategory.toCat.map f).toFunctor


private theorem prepend_whisker {n m : ℕ} (s : ComposableArrows C m)
    (f : ⦋n⦌ ⟶ ⦋m⦌) (g : ⦋n + 1⦌ ⟶ ⦋m + 1⦌)
    (h₀ : g.toOrderHom 0 = 0)
    (hs : ∀ i : Fin (n + 1), g.toOrderHom i.succ = (f.toOrderHom i).succ) :
    (prepend ho s).whiskerLeft (simplexFun g) =
      prepend ho (s.whiskerLeft (simplexFun f)) := by
  have h₀' : ((prepend ho s).whiskerLeft (simplexFun g)).obj' 0 = o := by
    change (prepend ho s).obj (g.toOrderHom 0) = o
    rw [h₀]
    rfl
  have hfun : Fin.succFunctor (n + 1) ⋙ simplexFun g =
      simplexFun f ⋙ Fin.succFunctor (m + 1) :=
    CategoryTheory.Functor.ext (fun i => hs i) (fun _ _ _ => Subsingleton.elim _ _)
  refine ComposableArrows.ext_succ h₀' ?_ ?_
  · change (Fin.succFunctor (n + 1) ⋙ simplexFun g) ⋙ prepend ho s =
      s.whiskerLeft (simplexFun f)
    rw [hfun]
    rfl
  · exact (ho.ofIso (eqToIso h₀'.symm)).hom_ext _ _

private theorem prepend_δ₀ {n : ℕ} (s : ComposableArrows C n) :
    (prepend ho s).whiskerLeft (simplexFun (SimplexCategory.δ 0)) = s := rfl

private theorem prepend_δ₁ (s : ComposableArrows C 0) :
    (prepend ho s).whiskerLeft (simplexFun (SimplexCategory.δ 1)) =
      ComposableArrows.mk₀ o :=
  ComposableArrows.ext₀ rfl

private theorem prepend_δ {n : ℕ} (i : Fin (n + 2)) (s : ComposableArrows C (n + 1)) :
    (prepend ho s).whiskerLeft (simplexFun (SimplexCategory.δ i.succ)) =
      prepend ho (s.whiskerLeft (simplexFun (SimplexCategory.δ i))) :=
  prepend_whisker ho s _ _ (Fin.succ_succAbove_zero i) (Fin.succ_succAbove_succ i)

private theorem prepend_σ {n : ℕ} (i : Fin (n + 1)) (s : ComposableArrows C n) :
    (prepend ho s).whiskerLeft (simplexFun (SimplexCategory.σ i.succ)) =
      prepend ho (s.whiskerLeft (simplexFun (SimplexCategory.σ i))) := by
  apply prepend_whisker
  · change (i.succ).predAbove 0 = 0
    simp [Fin.predAbove_of_le_castSucc]
  · intro j
    exact Fin.succ_predAbove_succ i j

private abbrev vertex : A ⟶ (nerveModule (C := C) A) _⦋0⦌ :=
  Sigma.ι (fun _ : ComposableArrows C 0 => A) (ComposableArrows.mk₀ o)

private abbrev rowPrepend (n : ℕ) :
    (nerveModule (C := C) A) _⦋n⦌ ⟶ (nerveModule (C := C) A) _⦋n + 1⦌ :=
  Sigma.desc (fun s : ComposableArrows C n =>
    Sigma.ι (fun _ : ComposableArrows C (n + 1) => A) (prepend ho s))

private theorem nerveAugmentation_zero :
    (nerveAugmented (C := C) A).hom.app (op ⦋0⦌) =
      Sigma.desc (fun _ : ComposableArrows C 0 => 𝟙 A) := by
  unfold nerveAugmented
  exact SimplicialObject.augment_hom_zero _ _ _ _

set_option backward.isDefEq.respectTransparency false in
def initialNerveExtraDegeneracy : (nerveAugmented (C := C) A).ExtraDegeneracy where
  s' := vertex (o := o) A
  s := rowPrepend ho A
  s'_comp_ε := by rw [nerveAugmentation_zero]; simp [nerveAugmented, SimplicialObject.augment]
  s₀_comp_δ₁ := by
    rw [nerveAugmentation_zero]
    apply Sigma.hom_ext
    intro s
    simp [rowPrepend, vertex, SimplicialObject.δ, nerveAugmented, SimplicialObject.augment,
      nerveModule, sigmaConst, nerve_map]
    rw [Sigma.ι_comp_desc_assoc, Category.id_comp]
    exact congrArg (Sigma.ι (fun _ => A)) (prepend_δ₁ ho s)
  s_comp_δ₀ n := by
    apply Sigma.hom_ext
    intro s
    simp [rowPrepend, SimplicialObject.δ, nerveAugmented, SimplicialObject.augment, nerveModule, sigmaConst, nerve_map]
    exact congrArg (Sigma.ι (fun _ => A)) (prepend_δ₀ ho s)
  s_comp_δ n i := by
    apply Sigma.hom_ext
    intro s
    simp [rowPrepend, SimplicialObject.δ, nerveAugmented, SimplicialObject.augment, nerveModule, sigmaConst, nerve_map]
    exact congrArg (Sigma.ι (fun _ => A)) (prepend_δ ho i s)
  s_comp_σ n i := by
    apply Sigma.hom_ext
    intro s
    simp [rowPrepend, SimplicialObject.σ, nerveAugmented, SimplicialObject.augment, nerveModule, sigmaConst, nerve_map]
    exact congrArg (Sigma.ι (fun _ => A)) (prepend_σ ho i s)

/-- The isomorphism in degree zero induced by the inclusion of the initial vertex. -/
def initialVertexHomologyIso : A ≅ (nerveRow (C := C) A).homology 0 :=
  (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 A).symm ≪≫
    ((initialNerveExtraDegeneracy ho A).homotopyEquiv.toHomologyIso 0).symm

@[simp]
theorem initialVertexHomologyIso_hom :
    (initialVertexHomologyIso ho A).hom =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 A).inv ≫
        HomologicalComplex.homologyMap (initialVertexMap (o := o) A) 0 := rfl

theorem initialNerveContraction : InitialNerveContraction.{u,v} := by
  intro C _ R _ A o ho
  let ed := initialNerveExtraDegeneracy ho A
  let eqv := ed.homotopyEquiv
  refine ⟨ed, rfl, ?_, ?_, ?_⟩
  · intro n s
    exact Sigma.ι_comp_desc _ _
  · exact (eqv.toHomologyIso 0).isIso_inv
  · intro n hn
    exact (HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) 0 A n
      (Nat.ne_of_gt hn)).of_iso (eqv.toHomologyIso n)
end Nerve

section ExactFunctor

variable {C D B : Type*} [Category* C] [Category* D] [Category* B]
  [Abelian C] [Abelian D] [Abelian B]

def isoOfPageIsos {E E' : FirstQuadrant C} (f : E ⟶ E')
    (h : ∀ r hr, IsIso (f.hom r hr)) : E ≅ E' where
  hom := f
  inv :=
    { hom := fun r hr => have := h r hr; inv (f.hom r hr)
      comm := by
        intro r r' pq hrr' hr
        have := h r hr
        have hr' : 1 ≤ r' := by omega
        have := h r' hr'
        rw [← cancel_epi (HomologicalComplex.homologyMap (f.hom r hr) pq)]
        rw [← assoc, ← HomologicalComplex.homologyMap_comp, IsIso.hom_inv_id,
          HomologicalComplex.homologyMap_id, id_comp]
        rw [f.comm_assoc r r' pq hrr' hr]
        have he : ((f.hom r' hr').f pq) ≫ (inv (f.hom r' hr')).f pq = 𝟙 _ := by
          change ((f.hom r' hr' ≫ inv (f.hom r' hr')).f pq) = _
          rw [IsIso.hom_inv_id]
          rfl
        rw [he, comp_id] }
  hom_inv_id := by
    apply SpectralSequence.hom_ext
    intro r hr
    have := h r hr
    exact IsIso.hom_inv_id _
  inv_hom_id := by
    apply SpectralSequence.hom_ext
    intro r hr
    have := h r hr
    exact IsIso.inv_hom_id _

variable (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable (G : D ⥤ B) [G.PreservesZeroMorphisms] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

private theorem leftHomologyData_ext {S : ShortComplex C} (h h' : S.LeftHomologyData)
    (hk : h.K = h'.K) (hh : h.H = h'.H) (hi : HEq h.i h'.i) (hp : HEq h.π h'.π) :
    h = h' := by
  rcases h with ⟨K, H, i, π, wi, hil, wπ, hπ⟩
  rcases h' with ⟨K', H', i', π', wi', hil', wπ', hπ'⟩
  cases hk
  cases hh
  cases eq_of_heq hi
  cases eq_of_heq hp
  have e : hil = hil' := Subsingleton.elim _ _
  cases e
  congr
  apply Subsingleton.elim

theorem mapHomologyIso_comp (S : ShortComplex C) :
    ((S.map F).mapHomologyIso G).hom ≫ G.map (S.mapHomologyIso F).hom =
      (S.mapHomologyIso (F ⋙ G)).hom := by
  let H := S.homologyData.left
  erw [(H.map F).mapHomologyIso_eq G, H.mapHomologyIso_eq F,
    H.mapHomologyIso_eq (F ⋙ G)]
  have hmap : H.map (F ⋙ G) = (H.map F).map G :=
    leftHomologyData_ext _ _ rfl rfl HEq.rfl HEq.rfl
  have heq : HEq (H.map (F ⋙ G)).homologyIso.hom ((H.map F).map G).homologyIso.hom := by
    rw [hmap]
  let e : (S.map F).homology ≅ F.obj H.H := (H.map F).homologyIso
  let e' : ((S.map F).map G).homology ≅ G.obj (H.map F).H :=
    ((H.map F).map G).homologyIso
  change (e'.hom ≫ G.map e.inv) ≫ G.map (e.hom ≫ F.map H.homologyIso.inv) =
    (H.map (F ⋙ G)).homologyIso.hom ≫ G.map (F.map H.homologyIso.inv)
  erw [eq_of_heq heq]
  change (e'.hom ≫ G.map e.inv) ≫ G.map (e.hom ≫ F.map H.homologyIso.inv) =
    e'.hom ≫ G.map (F.map H.homologyIso.inv)
  let g : F.obj H.H ⟶ F.obj S.homology := F.map H.homologyIso.inv
  calc
    (e'.hom ≫ G.map e.inv) ≫ G.map (e.hom ≫ g) =
        e'.hom ≫ G.map e.inv ≫ G.map (e.hom ≫ g) := assoc _ _ _
    _ = e'.hom ≫ G.map (e.inv ≫ e.hom ≫ g) :=
      congrArg (fun a => e'.hom ≫ a) (G.map_comp e.inv (e.hom ≫ g)).symm
    _ = e'.hom ≫ G.map g :=
      congrArg (fun a => e'.hom ≫ G.map a) (e.inv_hom_id_assoc g)

/-- The sequence functor associated to an exact functor. -/
abbrev firstQuadrantFunctor (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology] :=
  mapSequenceFunctor F homologicalShape 1

/-- Mapping a sequence by two functors uses the composite homology comparison. -/
def firstQuadrantFunctorComp :
    firstQuadrantFunctor F ⋙ firstQuadrantFunctor G ≅ firstQuadrantFunctor (F ⋙ G) :=
  NatIso.ofComponents (fun E => isoOfPageIsos
    { hom := fun _ _ => 𝟙 _
      comm := by
        intro r r' pq hrr' hr
        erw [HomologicalComplex.homologyMap_id, id_comp]
        change _ = _ ≫ 𝟙 _
        erw [comp_id]
        symm
        change ((E.page r hr).sc pq |>.map F |>.mapHomologyIso G).hom ≫
          G.map ((((E.page r hr).sc pq).mapHomologyIso F).hom ≫
            F.map (E.iso r r' pq hrr' hr).hom) =
          (((E.page r hr).sc pq).mapHomologyIso (F ⋙ G)).hom ≫
            G.map (F.map (E.iso r r' pq hrr' hr).hom)
        erw [G.map_comp, ← assoc, mapHomologyIso_comp F G] }
    (fun r hr => by
      change IsIso (𝟙 (((firstQuadrantFunctor F ⋙ firstQuadrantFunctor G).obj E).page r hr))
      infer_instance)) (by
      intro E E' f
      apply SpectralSequence.hom_ext
      intro r hr
      let m := ((firstQuadrantFunctor F ⋙ firstQuadrantFunctor G).map f).hom r hr
      change m ≫ 𝟙 _ = 𝟙 _ ≫ m
      rw [comp_id, id_comp])

variable {F' : C ⥤ D} [F'.PreservesZeroMorphisms] [F'.PreservesHomology]

private def pageNatIso {c : ComplexShape (ℕ × ℕ)} {F F' : C ⥤ D}
    [F.PreservesZeroMorphisms] [F'.PreservesZeroMorphisms]
    (α : F ≅ F') (K : HomologicalComplex C c) :
    (F.mapHomologicalComplex c).obj K ≅ (F'.mapHomologicalComplex c).obj K :=
  HomologicalComplex.Hom.isoOfComponents (fun pq => α.app (K.X pq))
    (fun i j _ => (α.hom.naturality (K.d i j)).symm)

/-- Naturally isomorphic exact functors give naturally isomorphic mapped sequences. -/
def firstQuadrantFunctorIso (α : F ≅ F') :
    firstQuadrantFunctor F ≅ firstQuadrantFunctor F' :=
  NatIso.ofComponents (fun E => isoOfPageIsos
    { hom := fun r hr => (pageNatIso α (E.page r hr)).hom
      comm := by
        intro r r' pq hrr' hr
        let S := (E.page r hr).sc pq
        have h := ShortComplex.homologyMap_mapNatTrans S α.hom
        change ShortComplex.homologyMap (S.mapNatTrans α.hom) ≫
          (S.mapHomologyIso F').hom ≫ F'.map (E.iso r r' pq hrr' hr).hom =
          ((S.mapHomologyIso F).hom ≫ F.map (E.iso r r' pq hrr' hr).hom) ≫
            α.hom.app ((E.page r').X pq)
        let e := S.mapHomologyIso F
        let e' := S.mapHomologyIso F'
        let t := (E.iso r r' pq hrr' hr).hom
        change ShortComplex.homologyMap (S.mapNatTrans α.hom) =
          e.hom ≫ α.hom.app S.homology ≫ e'.inv at h
        change ShortComplex.homologyMap (S.mapNatTrans α.hom) ≫ e'.hom ≫ F'.map t =
          (e.hom ≫ F.map t) ≫ α.hom.app _
        simp only [h, assoc, Iso.inv_hom_id_assoc]
        exact congrArg (fun a => e.hom ≫ a) (α.hom.naturality t).symm }
    (fun r hr => (pageNatIso α (E.page r hr)).isIso_hom)) (by
      intro E E' f
      apply SpectralSequence.hom_ext
      intro r hr
      apply HomologicalComplex.hom_ext
      intro pq
      exact α.hom.naturality ((f.hom r hr).f pq))

end ExactFunctor

section GeneralAction

variable {C : Type*} [Category* C] [Abelian C] (M : Type*) [Monoid M]

/-- Evaluate a monoid action on a complex degreewise. -/
def actionComplex (c : ComplexShape (ℕ × ℕ)) :
    Action (HomologicalComplex C c) M ⥤ HomologicalComplex (Action C M) c where
  obj A :=
    { X := fun i => ((HomologicalComplex.eval C c i).mapAction M).obj A
      d := fun i j => ⟨A.V.d i j, fun m => ((A.ρ m).asHom).comm i j⟩
      shape := by
        intro i j hij
        apply Action.Hom.ext
        exact A.V.shape _ _ hij
      d_comp_d' := by
        intro i j k _ _
        apply Action.Hom.ext
        exact A.V.d_comp_d _ _ _ }
  map f :=
    { f := fun i => ((HomologicalComplex.eval C c i).mapAction M).map f
      comm' := by
        intro i j hij
        apply Action.Hom.ext
        exact f.hom.comm i j }
  map_id A := by
    apply HomologicalComplex.hom_ext
    intro i
    exact ((HomologicalComplex.eval C c i).mapAction M).map_id A
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro i
    exact ((HomologicalComplex.eval C c i).mapAction M).map_comp f g

abbrev actionPage (r : ℤ) (hr : 1 ≤ r) :=
  (SpectralSequence.pageFunctor C homologicalShape 1 r hr).mapAction M ⋙
    actionComplex M (homologicalShape r)

/-- Acting by a fixed monoid element is natural on the underlying objects of
equivariant morphisms. -/
def actionNatTrans (m : M) : Action.forget C M ⟶ Action.forget C M where
  app A := (A.ρ m).asHom
  naturality := by
    intro X Y f
    exact (f.comm m).symm

private abbrev actionHomologyComparison
    (A : Action (FirstQuadrant C) M) (r : ℤ) (hr : 1 ≤ r) (pq : ℕ × ℕ) :
    (Action.forget C M).obj (((actionPage M r hr).obj A).homology pq) ≅
      (A.V.page r hr).homology pq :=
  ((((actionPage M r hr).obj A).sc pq).mapHomologyIso (Action.forget C M)).symm

private theorem actionHomologyEquivariant
    (A : Action (FirstQuadrant C) M) (r : ℤ) (hr : 1 ≤ r) (pq : ℕ × ℕ) (m : M) :
    ((((actionPage M r hr).obj A).homology pq).ρ m).asHom ≫
        (actionHomologyComparison M A r hr pq).hom =
      (actionHomologyComparison M A r hr pq).hom ≫
        HomologicalComplex.homologyMap ((A.ρ m).asHom.hom r hr) pq := by
  let S := ((actionPage M r hr).obj A).sc pq
  have h := NatTrans.app_homology (actionNatTrans (C := C) M m) S
  let e := S.mapHomologyIso (Action.forget C M)
  let t := ShortComplex.homologyMap (S.mapNatTrans (actionNatTrans (C := C) M m))
  change (actionNatTrans M m).app S.homology = e.inv ≫ t ≫ e.hom at h
  have h' := congrArg (fun g => g ≫ e.inv) h
  simp only [assoc, Iso.hom_inv_id, comp_id] at h'
  exact h'

private def actionTransition
    (A : Action (FirstQuadrant C) M) (r r' : ℤ) (pq : ℕ × ℕ)
    (hrr' : r + 1 = r') (hr : 1 ≤ r) :
    ((actionPage M r hr).obj A).homology pq ≅ ((actionPage M r' (by omega)).obj A).X pq :=
  Action.mkIso (actionHomologyComparison M A r hr pq ≪≫ A.V.iso r r' pq hrr' hr) (by
    intro m
    change _ ≫ (actionHomologyComparison M A r hr pq).hom ≫ _ =
      ((actionHomologyComparison M A r hr pq).hom ≫ _) ≫ _
    erw [← assoc, actionHomologyEquivariant M A r hr pq m, assoc,
      (A.ρ m).asHom.comm r r' pq hrr' hr, ← assoc]
    rfl)

private theorem actionHomologyNatural
    {A B : Action (FirstQuadrant C) M} (f : A ⟶ B) (r : ℤ) (hr : 1 ≤ r) (pq : ℕ × ℕ) :
    (Action.forget C M).map
        (HomologicalComplex.homologyMap ((actionPage M r hr).map f) pq) ≫
      (actionHomologyComparison M B r hr pq).hom =
      (actionHomologyComparison M A r hr pq).hom ≫
        HomologicalComplex.homologyMap (f.hom.hom r hr) pq :=
  ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ pq).map ((actionPage M r hr).map f))
    (Action.forget C M)

/-- An action commuting with pages and transitions gives a spectral sequence in
the abelian category of actions. -/
def actionSequenceFunctor :
    Action (FirstQuadrant C) M ⥤ FirstQuadrant (Action C M) where
  obj A :=
    { page := fun r hr => (actionPage M r hr).obj A
      iso := actionTransition M A }
  map {A B} f :=
    { hom := fun r hr => (actionPage M r hr).map f
      comm := by
        intro r r' pq hrr' hr
        apply (Action.forget C M).map_injective
        change (Action.forget C M).map
            (HomologicalComplex.homologyMap ((actionPage M r hr).map f) pq) ≫
            (actionHomologyComparison M B r hr pq).hom ≫ (B.V.iso r r' pq hrr' hr).hom =
          ((actionHomologyComparison M A r hr pq).hom ≫ (A.V.iso r r' pq hrr' hr).hom) ≫
            (f.hom.hom r').f pq
        erw [← assoc, actionHomologyNatural M f r hr pq, assoc, f.hom.comm r r' pq hrr' hr, ← assoc] }
  map_id A := by
    apply SpectralSequence.hom_ext
    intro r hr
    exact (actionPage M r hr).map_id A
  map_comp f g := by
    apply SpectralSequence.hom_ext
    intro r hr
    exact (actionPage M r hr).map_comp f g

end GeneralAction

section MonoidRing

variable (k : Type u) (M : Type v) [CommRing k] [CommMonoid M]

abbrev actionToMonoidAlgebra : Action (ModuleCat.{max u v} k) M ⥤ ModuleCat.{max u v} k[M] :=
  Rep.ActionToRep k M ⋙ Rep.toModuleMonoidAlgebra

private abbrev actionRep (A : Action (ModuleCat.{max u v} k) M) :=
  (Rep.ActionToRep k M).obj A

/-- Restricting the monoid-ring module of an action recovers its original
module, by the identity on the represented vectors. -/
def actionModuleComparison :
    actionToMonoidAlgebra k M ⋙ restrictMonoidAlgebra k M ≅ Action.forget _ M :=
  NatIso.ofComponents (fun A => by
    let X := (actionToMonoidAlgebra k M ⋙ restrictMonoidAlgebra k M).obj A
    let ρ := (actionRep k M A).ρ
    let e : X ≃ₗ[k] A.V :=
      { toFun := ρ.asModuleEquiv
        invFun := ρ.asModuleEquiv.symm
        left_inv := ρ.asModuleEquiv.left_inv
        right_inv := ρ.asModuleEquiv.right_inv
        map_add' := ρ.asModuleEquiv.map_add
        map_smul' := by
          intro r x
          let z : ρ.asModule := x
          change ρ.asModuleEquiv (algebraMap k k[M] r • z) = r • ρ.asModuleEquiv z
          have h := ρ.asModuleEquiv_symm_map_smul r (ρ.asModuleEquiv z)
          have h' := congrArg ρ.asModuleEquiv h
          simpa only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] using h'.symm }
    exact e.toModuleIso) (by
      intro A B f
      ext x
      rfl)

theorem actionModuleComparison_smul (A : Action (ModuleCat.{max u v} k) M) (m : M)
    (x : (actionToMonoidAlgebra k M).obj A) :
    (actionModuleComparison k M).hom.app A (MonoidAlgebra.of k M m • x) =
      (A.ρ m).asHom ((actionModuleComparison k M).hom.app A x) := by
  let ρ := (actionRep k M A).ρ
  let z : ρ.asModule := x
  change ρ.asModuleEquiv (MonoidAlgebra.of k M m • z) = ρ m (ρ.asModuleEquiv z)
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
end MonoidRing

section ForgetAction

variable {C : Type*} [Category* C] [Abelian C] (M : Type*) [Monoid M]

/-- The spectral sequence in the category of actions recovers the given
sequence through the exact forgetful functor. -/
def actionSequenceForgetIso :
    actionSequenceFunctor (C := C) M ⋙ firstQuadrantFunctor (Action.forget C M) ≅
      Action.forget (FirstQuadrant C) M :=
  NatIso.ofComponents (fun A => isoOfPageIsos
    { hom := fun r hr => 𝟙 (A.V.page r hr)
      comm := by
        intro r r' pq hrr' hr
        erw [HomologicalComplex.homologyMap_id, id_comp]
        let e := (((actionPage M r hr).obj A).sc pq).mapHomologyIso (Action.forget C M)
        let t := (A.V.iso r r' pq hrr' hr).hom
        change t = (e.hom ≫ e.inv ≫ t) ≫ 𝟙 _
        erw [comp_id, Iso.hom_inv_id_assoc] }
    (fun r hr => by
      change IsIso (𝟙 (A.V.page r hr))
      infer_instance)) (by
        intro A B f
        apply SpectralSequence.hom_ext
        intro r hr
        change (f.hom.hom r hr) ≫ 𝟙 _ = 𝟙 _ ≫ (f.hom.hom r hr)
        rw [comp_id, id_comp])

end ForgetAction

section MonoidAlgebraSequence

variable (k : Type u) (M : Type v) [CommRing k] [CommMonoid M]

/-- The given commuting action makes every page an actual module complex over
the monoid ring. -/
def monoidAlgebraSequenceFunctor :
    Action (FirstQuadrant (ModuleCat.{max u v} k)) M ⥤
      FirstQuadrant (ModuleCat.{max u v} k[M]) :=
  actionSequenceFunctor M ⋙ firstQuadrantFunctor (actionToMonoidAlgebra k M)

/-- Localize the induced monoid-ring spectral sequence at its monomials. -/
def monomialLocalizationFunctor :
    Action (FirstQuadrant (ModuleCat.{max u v} k)) M ⥤
      FirstQuadrant (ModuleCat.{max u v} (Localization (monomials k M))) :=
  monoidAlgebraSequenceFunctor k M ⋙ firstQuadrantFunctor (localize (monomials k M))

/-- The comparison after restriction respects the original differential and
transition maps and is natural in equivariant maps of spectral sequences. -/
def restrictMonoidAlgebraSequenceIso :
    monoidAlgebraSequenceFunctor k M ⋙ firstQuadrantFunctor (restrictMonoidAlgebra k M) ≅
      Action.forget (FirstQuadrant (ModuleCat.{max u v} k)) M :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (firstQuadrantFunctorComp (actionToMonoidAlgebra k M)
      (restrictMonoidAlgebra k M)) ≪≫
    Functor.isoWhiskerLeft _ (firstQuadrantFunctorIso _ (actionModuleComparison k M)) ≪≫
    actionSequenceForgetIso M

theorem monoidAlgebraSequence : MonoidAlgebraSequence.{u,v} := by
  intro k M _ _
  refine ⟨monoidAlgebraSequenceFunctor k M, restrictMonoidAlgebraSequenceIso k M, ?_⟩
  intro E m r hr pq x
  let A := ((actionPage M r hr).obj E).X pq
  change (actionModuleComparison k M).hom.app A (MonoidAlgebra.of k M m • x) =
    (A.ρ m).asHom ((actionModuleComparison k M).hom.app A x)
  exact actionModuleComparison_smul k M A m x

end MonoidAlgebraSequence

end

end KTheoryFoundations.SpectralSequenceLocalization
