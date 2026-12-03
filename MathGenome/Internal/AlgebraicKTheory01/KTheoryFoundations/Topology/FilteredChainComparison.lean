import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.FilteredChainComparison

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex
open KTheoryFoundations.FilteredChainComparisonSpec
open P202Specs.ChainLES

universe u v

namespace KTheoryFoundations.FilteredChainComparison

variable {R : Type u} [Ring R] {K : ChainComplex (ModuleCat.{v} R) ℤ}

private abbrev Concentrated (A : Filtration K) :=
  ∀ (n : ℕ) (j : ℤ), j ≠ (n : ℤ) → IsZero ((A.layer n).homology j)

private theorem stage_negative (A : Filtration K) (n : ℕ) (i : ℤ) (hi : i < 0) :
    IsZero ((A.stage n).X i) := by
  rw [IsZero.iff_id_eq_zero]
  let := (ModuleCat.mono_iff_injective _).2 (A.incl_injective n i)
  rw [← cancel_mono ((A.incl n).f i), Category.id_comp, zero_comp]
  exact (A.negative i hi).eq_of_tgt _ _

private theorem stage_homology_zero (A : Filtration K) (h : Concentrated A) (n : ℕ) (j : ℤ)
    (hj : (n : ℤ) ≤ j) : IsZero ((A.stage n).homology j) := by
  induction n with
  | zero => exact (A.stage 0).sc j |>.isZero_homology_of_isZero_X₂ (A.zero_stage j)
  | succ n ih =>
    have hs := shortExact_of_degreewise_shortExact _ (A.sequence_exact n)
    exact (hs.exactAt_X₂ j ((exactAt_iff_isZero_homology _ _).mpr (ih (by omega)))
      ((exactAt_iff_isZero_homology _ _).mpr (h n j (by omega)))).isZero_homology

private theorem mono_top_projection (A : Filtration K) (h : Concentrated A) (n : ℕ) :
    Mono (homologyMap (A.sequence n).g (n : ℤ)) := by
  apply ((shortExact_of_degreewise_shortExact _ (A.sequence_exact n)).homology_exact₂ _).mono_g
  exact (stage_homology_zero A h n n (by simp)).eq_of_src _ _

private structure Lift (A : Filtration K) (n : ℕ) where
  map : A.cell n ⟶ (A.stage (n + 1)).X (n : ℤ)
  cycles : A.cell n ⟶ (A.layer n).cycles (n : ℤ)
  proj : cycles ≫ (A.layer n).iCycles (n : ℤ) = map ≫ (A.sequence n).g.f (n : ℤ)
  class_eq : cycles ≫ (A.layer n).homologyπ (n : ℤ) = 𝟙 _
  boundary_cycle :
    A.boundary n ≫ map ≫ (A.stage (n + 1)).d (n : ℤ) ((n : ℤ) - 1) = 0

private theorem initial_lift (A : Filtration K) (hp : Module.Projective R (A.cell 0)) :
    Nonempty (Lift A 0) := by
  have : Module.Projective R (A.cell 0) := hp
  let L := A.layer 0
  let z := Projective.factorThru (𝟙 (A.cell 0)) (L.homologyπ (0 : ℤ))
  let := (A.sequence_exact 0 (0 : ℤ)).epi_g
  let a := Projective.factorThru (z ≫ L.iCycles (0 : ℤ)) ((A.sequence 0).g.f (0 : ℤ))
  refine ⟨⟨a, z, (Projective.factorThru_comp _ _).symm, Projective.factorThru_comp _ _, ?_⟩⟩
  change A.boundary 0 ≫ a ≫ (A.stage 1).d (0 : ℤ) (0 - 1) = 0
  rw [(stage_negative A 1 (0 - 1) (by omega)).eq_of_tgt
    ((A.stage 1).d (0 : ℤ) ((0 : ℤ) - 1)) 0, comp_zero, comp_zero]

private theorem successor_lift (A : Filtration K) (h : Concentrated A) (n : ℕ)
    (p : Lift A n) (hp : Module.Projective R (A.cell (n + 1))) :
    ∃ q : Lift A (n + 1),
      q.map ≫ (A.stage (n + 2)).d ((n + 1 : ℕ) : ℤ) (n : ℤ) =
        A.boundary n ≫ p.map ≫ (A.step (n + 1)).f (n : ℤ) := by
  have : Module.Projective R (A.cell (n + 1)) := hp
  let S := A.sequence (n + 1)
  let i : ℤ := (n + 1 : ℕ)
  let j : ℤ := n
  let k : ℤ := j - 1
  have hij : (ComplexShape.down ℤ).Rel i j := by simp [i, j]
  have hjk : (ComplexShape.down ℤ).next j = k := by
    apply ComplexShape.next_eq'
    change k + 1 = j
    dsimp [k]
    omega
  let hs := shortExact_of_degreewise_shortExact S (A.sequence_exact (n + 1))
  let z := Projective.factorThru (𝟙 (A.cell (n + 1))) (S.X₃.homologyπ i)
  have hz : z ≫ S.X₃.homologyπ i = 𝟙 _ := Projective.factorThru_comp _ _
  let : Epi (S.g.f i) := (A.sequence_exact (n + 1) i).epi_g
  let a := Projective.factorThru (z ≫ S.X₃.iCycles i) (S.g.f i)
  have ha : a ≫ S.g.f i = z ≫ S.X₃.iCycles i := Projective.factorThru_comp _ _
  have hzcycle : (z ≫ S.X₃.iCycles i) ≫ S.X₃.d i j = 0 := by simp
  have haf : (a ≫ S.X₂.d i j) ≫ S.g.f j = 0 := by
    rw [Category.assoc, ← S.g.comm, ← Category.assoc, ha, hzcycle]
  -- Lift the boundary through the kernel of the new layer projection.
  let T := S.map (HomologicalComplex.eval _ _ j)
  let hT : T.ShortExact := A.sequence_exact (n + 1) j
  let : Mono T.f := hT.mono_f
  let b : A.cell (n + 1) ⟶ S.X₁.X j := hT.exact.lift (a ≫ S.X₂.d i j) haf
  have hb : b ≫ S.f.f j = a ≫ S.X₂.d i j := hT.exact.lift_f _ _
  have hbc : b ≫ S.X₁.d j k = 0 := by
    let : Mono (S.f.f k) := (A.sequence_exact (n + 1) k).mono_f
    rw [← cancel_mono (S.f.f k), Category.assoc, ← S.f.comm, ← Category.assoc, hb,
      Category.assoc, d_comp_d, comp_zero, zero_comp]
  let bz := S.X₁.liftCycles b k hjk hbc
  have hB : bz ≫ S.X₁.homologyπ j = A.delta n := by
    have hf := hs.δ_eq i j hij (z ≫ S.X₃.iCycles i) hzcycle a ha b hb k hjk
    have hrep : S.X₃.liftCycles (z ≫ S.X₃.iCycles i) j
        ((ComplexShape.down ℤ).next_eq' hij) hzcycle = z := by
      rw [← cancel_mono (S.X₃.iCycles i), liftCycles_i]
    rw [hrep, ← Category.assoc, hz, Category.id_comp] at hf
    exact hf.symm
  let t := A.boundary n ≫ p.map
  let tz := S.X₁.liftCycles t k hjk (by
    rw [Category.assoc]
    exact p.boundary_cycle)
  let g := (A.sequence n).g
  have htz : tz ≫ cyclesMap g j = A.boundary n ≫ p.cycles := by
    rw [← cancel_mono ((A.layer n).iCycles j), Category.assoc, cyclesMap_i,
      ← Category.assoc, liftCycles_i]
    change A.boundary n ≫ p.map ≫ (A.sequence n).g.f (n : ℤ) =
      (A.boundary n ≫ p.cycles) ≫ (A.layer n).iCycles (n : ℤ)
    rw [Category.assoc, p.proj]
  -- The boundary of the lift and the prescribed cellular boundary agree in homology.
  have hclasses : bz ≫ S.X₁.homologyπ j = tz ≫ S.X₁.homologyπ j := by
    let := mono_top_projection A h n
    rw [← cancel_mono (homologyMap g j), hB, Category.assoc, homologyπ_naturality,
      ← Category.assoc, htz, Category.assoc, p.class_eq, Category.comp_id]
    rfl
  -- Projectivity lifts their difference through the boundary map in the old stage.
  let U := ShortComplex.mk (S.X₁.toCycles i j) (S.X₁.homologyπ j)
    (S.X₁.toCycles_comp_homologyπ i j)
  have hU : U.Exact := by
    exact ShortComplex.exact_of_g_is_cokernel U
      (S.X₁.homologyIsCokernel i j ((ComplexShape.down ℤ).prev_eq' hij))
  have hd : (bz - tz) ≫ S.X₁.homologyπ j = 0 := by rw [sub_comp, hclasses, sub_self]
  let c := hU.liftFromProjective (bz - tz) hd
  have hc : c ≫ S.X₁.d i j = b - t := by
    have he := congrArg (fun m => m ≫ S.X₁.iCycles j)
      (hU.liftFromProjective_comp (bz - tz) hd)
    change (c ≫ S.X₁.toCycles i j) ≫ S.X₁.iCycles j = (bz - tz) ≫ S.X₁.iCycles j at he
    rw [Category.assoc, toCycles_i, sub_comp] at he
    have hbi : bz ≫ S.X₁.iCycles j = b := S.X₁.liftCycles_i _ _ _ _
    have hti : tz ≫ S.X₁.iCycles j = t := S.X₁.liftCycles_i _ _ _ _
    rwa [hbi, hti] at he
  let a' := a - c ≫ S.f.f i
  have hcomm : a' ≫ S.X₂.d i j = t ≫ S.f.f j := by
    dsimp only [a']
    rw [sub_comp, Category.assoc, S.f.comm, ← Category.assoc, hc, ← hb, sub_comp,
      sub_sub_cancel]
  refine ⟨⟨a', z, ?_, hz, ?_⟩, hcomm⟩
  · change z ≫ S.X₃.iCycles i = a' ≫ S.g.f i
    rw [show a' = a - c ≫ S.f.f i from rfl, sub_comp, Category.assoc,
      show S.f.f i ≫ S.g.f i = 0 from congrArg (fun f => f.f i) S.zero,
      comp_zero, sub_zero, ha]
  · have he : ((n + 1 : ℕ) : ℤ) - 1 = j := by simp [j]
    rw [he]
    change A.boundary (n + 1) ≫ a' ≫ S.X₂.d i j = 0
    rw [hcomm]
    dsimp only [t]
    rw [← Category.assoc, ← Category.assoc, A.boundary_sq, zero_comp, zero_comp]


private abbrev Compatible (A : Filtration K) (l : ∀ n, Lift A n) :=
  ∀ n, (l (n + 1)).map ≫ (A.stage (n + 2)).d ((n + 1 : ℕ) : ℤ) (n : ℤ) =
    A.boundary n ≫ (l n).map ≫ (A.step (n + 1)).f (n : ℤ)

private theorem compatible_lifts (A : Filtration K) (h : Concentrated A)
    (hp : ∀ n, Module.Projective R (A.cell n)) : ∃ l, Compatible A l := by
  classical
  let l : ∀ n, Lift A n := Nat.rec (Classical.choice (initial_lift A (hp 0)))
    (fun n p => (successor_lift A h n p (hp (n + 1))).choose)
  exact ⟨l, fun n => (successor_lift A h n (l n) (hp (n + 1))).choose_spec⟩

private noncomputable def component (A : Filtration K) (l : ∀ n, Lift A n) (i : ℤ) :
    A.cellularInt.X i ⟶ K.X i :=
  if hi : 0 ≤ i then
    eqToHom (congrArg A.cellularInt.X (Int.toNat_of_nonneg hi).symm) ≫
      (A.degreeIso i.toNat).hom ≫ (l i.toNat).map ≫ (A.incl (i.toNat + 1)).f _ ≫
        eqToHom (congrArg K.X (Int.toNat_of_nonneg hi))
  else 0

private theorem component_nat (A : Filtration K) (l : ∀ n, Lift A n) (n : ℕ) :
    component A l (n : ℤ) = (A.degreeIso n).hom ≫ (l n).map ≫ (A.incl (n + 1)).f _ := by
  simp [component]

private noncomputable def chainMap (A : Filtration K) (l : ∀ n, Lift A n)
    (hl : Compatible A l) : A.cellularInt ⟶ K where
  f := component A l
  comm' i j hij := by
    by_cases hj : 0 ≤ j
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = j := ⟨j.toNat, Int.toNat_of_nonneg hj⟩
      have hi : i = ((n + 1 : ℕ) : ℤ) := by
        change (n : ℤ) + 1 = i at hij
        simpa using hij.symm
      rw [hi]
      have he := congrArg (fun (f : A.stage (n + 1) ⟶ K) => f.f (n : ℤ)) (A.step_incl (n + 1))
      simp only [comp_f] at he
      simp only [component_nat, A.cellularInt_d, Category.assoc, Iso.inv_hom_id_assoc]
      rw [(A.incl (n + 2)).comm, ← Category.assoc ((l (n + 1)).map), hl n]
      simp only [Category.assoc, he]
    · exact (A.negative j (by omega)).eq_of_tgt _ _

private noncomputable def transition (A : Filtration K) {n m : ℕ} (h : n ≤ m) :
    A.stage n ⟶ A.stage m :=
  Nat.leRecOn (C := fun k => A.stage n ⟶ A.stage k) h
    (fun {k} f => f ≫ A.step k) (𝟙 _)

private theorem transition_self (A : Filtration K) (n : ℕ) :
    transition A (le_refl n) = 𝟙 _ := Nat.leRecOn_self _

private theorem transition_succ (A : Filtration K) {n m : ℕ} (h : n ≤ m) :
    transition A (Nat.le_succ_of_le h) = transition A h ≫ A.step m :=
  Nat.leRecOn_succ h _

private theorem transition_incl (A : Filtration K) {n m : ℕ} (h : n ≤ m) :
    transition A h ≫ A.incl m = A.incl n := by
  induction m, h using Nat.le_induction with
  | base => simp [transition_self]
  | succ m h ih => rw [transition_succ A h, Category.assoc, A.step_incl, ih]

private theorem exact_boundaries (D : ChainComplex (ModuleCat.{v} R) ℤ) (j : ℤ) :
    (ShortComplex.mk (D.toCycles (j + 1) j) (D.homologyπ j)
      (D.toCycles_comp_homologyπ _ _)).Exact := by
  apply ShortComplex.exact_of_g_is_cokernel
  exact D.homologyIsCokernel _ _ ((ComplexShape.down ℤ).prev_eq' (by simp))

private theorem homologyπ_surjective (D : ChainComplex (ModuleCat.{v} R) ℤ) (j : ℤ) :
    Function.Surjective (D.homologyπ j) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

private theorem cycles_injective (D : ChainComplex (ModuleCat.{v} R) ℤ) (j : ℤ) :
    Function.Injective (D.iCycles j) :=
  (ModuleCat.mono_iff_injective _).mp inferInstance

private theorem cycle_naturality {D E : ChainComplex (ModuleCat.{v} R) ℤ}
    (f : D ⟶ E) (j : ℤ) (z : D.cycles j) :
    E.iCycles j (cyclesMap f j z) = f.f j (D.iCycles j z) :=
  congrArg (fun (g : D.cycles j ⟶ E.X j) => g z) (cyclesMap_i f j)

private theorem class_naturality {D E : ChainComplex (ModuleCat.{v} R) ℤ}
    (f : D ⟶ E) (j : ℤ) (z : D.cycles j) :
    homologyMap f j (D.homologyπ j z) = E.homologyπ j (cyclesMap f j z) :=
  congrArg (fun (g : D.cycles j ⟶ E.homology j) => g z) (homologyπ_naturality f j)

private theorem component_comm {D E : ChainComplex (ModuleCat.{v} R) ℤ}
    (f : D ⟶ E) (i j : ℤ) (x : D.X i) :
    E.d i j (f.f i x) = f.f j (D.d i j x) :=
  congrArg (fun (g : D.X i ⟶ E.X j) => g x) (f.comm i j)

private theorem transition_apply (A : Filtration K) {n m : ℕ} (h : n ≤ m) (j : ℤ)
    (x : (A.stage n).X j) : (A.incl m).f j ((transition A h).f j x) = (A.incl n).f j x :=
  congrArg (fun (f : A.stage n ⟶ K) => f.f j x) (transition_incl A h)

private theorem transition_homology_apply (A : Filtration K) {n m : ℕ} (h : n ≤ m) (j : ℤ)
    (x : (A.stage n).homology j) :
    homologyMap (A.incl m) j (homologyMap (transition A h) j x) = homologyMap (A.incl n) j x := by
  have he := congrArg (fun (f : A.stage n ⟶ K) => homologyMap f j x) (transition_incl A h)
  rwa [homologyMap_comp] at he

private theorem homology_lifts (A : Filtration K) (j : ℤ) (m : ℕ) (x : K.homology j) :
    ∃ n ≥ m, ∃ y, homologyMap (A.incl n) j y = x := by
  obtain ⟨z, rfl⟩ := homologyπ_surjective K j x
  obtain ⟨n, w, hw⟩ := A.exhaustive j (K.iCycles j z)
  let N := max m n
  let W := (transition A (le_max_right m n)).f j w
  have hW : (A.incl N).f j W = K.iCycles j z :=
    (transition_apply A (le_max_right m n) j w).trans hw
  let k := (ComplexShape.down ℤ).next j
  have hcycle : (A.stage N).d j k W = 0 := by
    apply A.incl_injective N k
    rw [← component_comm, hW, map_zero]
    exact congrArg (fun (f : K.cycles j ⟶ K.X k) => f z) (K.iCycles_d j k)
  let Z := (A.stage N).cyclesMk W k rfl hcycle
  have hZ : (A.stage N).iCycles j Z = W := (A.stage N).i_cyclesMk W _ rfl hcycle
  refine ⟨N, le_max_left _ _, (A.stage N).homologyπ j Z, ?_⟩
  rw [class_naturality]
  congr 1
  apply cycles_injective K j
  rw [cycle_naturality, hZ, hW]

private theorem homology_dies_at_stage (A : Filtration K) (j : ℤ) (n : ℕ)
    (x : (A.stage n).homology j) (hx : homologyMap (A.incl n) j x = 0) :
    ∃ m, ∃ h : n ≤ m, homologyMap (transition A h) j x = 0 := by
  obtain ⟨z, rfl⟩ := homologyπ_surjective (A.stage n) j x
  rw [class_naturality] at hx
  obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp (exact_boundaries K j)
    (cyclesMap (A.incl n) j z) hx
  have hwd : K.d (j + 1) j w = (A.incl n).f j ((A.stage n).iCycles j z) := by
    have hh := congrArg (K.iCycles j) hw
    change K.iCycles j (K.toCycles (j + 1) j w) = _ at hh
    rw [cycle_naturality] at hh
    exact (congrArg (fun (f : K.X (j + 1) ⟶ K.X j) => f w) (K.toCycles_i (j + 1) j)).symm.trans hh
  obtain ⟨m, v, hv⟩ := A.exhaustive (j + 1) w
  let N := max n m
  let h₁ : n ≤ N := le_max_left _ _
  let h₂ : m ≤ N := le_max_right _ _
  let V := (transition A h₂).f (j + 1) v
  have hV : (A.incl N).f (j + 1) V = w := (transition_apply A h₂ _ v).trans hv
  have he : (A.stage N).toCycles (j + 1) j V = cyclesMap (transition A h₁) j z := by
    apply cycles_injective (A.stage N) j
    rw [cycle_naturality]
    have hd := congrArg (fun (f : (A.stage N).X (j + 1) ⟶ (A.stage N).X j) => f V)
      ((A.stage N).toCycles_i (j + 1) j)
    change (A.stage N).iCycles j ((A.stage N).toCycles (j + 1) j V) =
      (A.stage N).d (j + 1) j V at hd
    rw [hd]
    apply A.incl_injective N j
    rw [← component_comm, hV, hwd, transition_apply]
  refine ⟨N, h₁, ?_⟩
  rw [class_naturality, ← he]
  exact congrArg (fun (f : (A.stage N).X (j + 1) ⟶ (A.stage N).homology j) => f V)
    ((A.stage N).toCycles_comp_homologyπ (j + 1) j)


private theorem step_epi (A : Filtration K) (h : Concentrated A) (n m : ℕ) (hm : n < m) :
    Epi (homologyMap (A.step m) (n : ℤ)) :=
  ((shortExact_of_degreewise_shortExact _ (A.sequence_exact m)).homology_exact₂ _).epi_f
    ((h m n (by omega)).eq_of_tgt _ _)

private theorem step_mono (A : Filtration K) (h : Concentrated A) (n m : ℕ) (hm : n + 1 < m) :
    Mono (homologyMap (A.step m) (n : ℤ)) :=
  ((shortExact_of_degreewise_shortExact _ (A.sequence_exact m)).homology_exact₁
    ((n : ℤ) + 1) (n : ℤ) (by simp)).mono_g ((h m ((n : ℤ) + 1) (by omega)).eq_of_src _ _)

private theorem transition_epi (A : Filtration K) (h : Concentrated A) (n : ℕ) {m : ℕ}
    (hm : n + 1 ≤ m) : Epi (homologyMap (transition A hm) (n : ℤ)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [transition_self, homologyMap_id]
    infer_instance
  | succ m hm ih =>
    rw [transition_succ A hm, homologyMap_comp]
    have := step_epi A h n m (by omega)
    infer_instance

private theorem transition_mono (A : Filtration K) (h : Concentrated A) (n : ℕ) {m : ℕ}
    (hm : n + 2 ≤ m) : Mono (homologyMap (transition A hm) (n : ℤ)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [transition_self, homologyMap_id]
    infer_instance
  | succ m hm ih =>
    rw [transition_succ A hm, homologyMap_comp]
    have := step_mono A h n m (by omega)
    infer_instance

private theorem top_surjects (A : Filtration K) (h : Concentrated A) (n : ℕ) :
    Function.Surjective (homologyMap (A.incl (n + 1)) (n : ℤ)) := by
  intro x
  obtain ⟨m, hm, y, hy⟩ := homology_lifts A (n : ℤ) (n + 1) x
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective _).mp (transition_epi A h n hm) y
  exact ⟨z, (transition_homology_apply A hm (n : ℤ) z).symm.trans (by rw [hz, hy])⟩

private theorem next_stage_injective (A : Filtration K) (h : Concentrated A) (n : ℕ)
    (x : (A.stage (n + 2)).homology (n : ℤ))
    (hx : homologyMap (A.incl (n + 2)) (n : ℤ) x = 0) : x = 0 := by
  obtain ⟨m, hm, he⟩ := homology_dies_at_stage A (n : ℤ) (n + 2) x hx
  apply (ModuleCat.mono_iff_injective _).mp (transition_mono A h n hm)
  rwa [map_zero]

private noncomputable def coordinate (A : Filtration K) (n : ℕ) :
    A.cellularInt.cycles (n : ℤ) ⟶ A.cell n :=
  A.cellularInt.iCycles (n : ℤ) ≫ (A.degreeIso n).hom

private noncomputable def stageCycle (A : Filtration K) (l : ∀ n, Lift A n)
    (hl : Compatible A l) (n : ℕ) :
    A.cellularInt.cycles (n : ℤ) ⟶ (A.stage (n + 1)).cycles (n : ℤ) := by
  let j : ℤ := n
  let k := (ComplexShape.down ℤ).next j
  refine (A.stage (n + 1)).liftCycles (coordinate A n ≫ (l n).map) k rfl ?_
  have hmono := (ModuleCat.mono_iff_injective _).2 (A.incl_injective (n + 1) k)
  rw [← cancel_mono ((A.incl (n + 1)).f k), Category.assoc, ← (A.incl (n + 1)).comm,
    Category.assoc, zero_comp]
  change A.cellularInt.iCycles j ≫ (A.degreeIso n).hom ≫
    (l n).map ≫ (A.incl (n + 1)).f j ≫ K.d j k = 0
  rw [← reassoc_of% (component_nat A l n)]
  change A.cellularInt.iCycles j ≫ (chainMap A l hl).f j ≫ K.d j k = 0
  rw [(chainMap A l hl).comm, iCycles_d_assoc, zero_comp]

private theorem stageCycle_i (A : Filtration K) (l : ∀ n, Lift A n)
    (hl : Compatible A l) (n : ℕ) :
    stageCycle A l hl n ≫ (A.stage (n + 1)).iCycles (n : ℤ) = coordinate A n ≫ (l n).map := by
  unfold stageCycle
  apply liftCycles_i

private theorem stageCycle_class (A : Filtration K) (l : ∀ n, Lift A n)
    (hl : Compatible A l) (n : ℕ) :
    stageCycle A l hl n ≫ (A.stage (n + 1)).homologyπ (n : ℤ) ≫
      homologyMap (A.sequence n).g (n : ℤ) = coordinate A n := by
  rw [homologyπ_naturality, ← Category.assoc]
  have hh : stageCycle A l hl n ≫ cyclesMap (A.sequence n).g (n : ℤ) =
      coordinate A n ≫ (l n).cycles := by
    rw [← cancel_mono ((A.layer n).iCycles (n : ℤ)), Category.assoc, cyclesMap_i,
      ← Category.assoc, stageCycle_i, Category.assoc, Category.assoc, (l n).proj]
  rw [hh, Category.assoc, (l n).class_eq, Category.comp_id]

private theorem stageCycle_total (A : Filtration K) (l : ∀ n, Lift A n)
    (hl : Compatible A l) (n : ℕ) :
    stageCycle A l hl n ≫ (A.stage (n + 1)).homologyπ (n : ℤ) ≫
        homologyMap (A.incl (n + 1)) (n : ℤ) =
      A.cellularInt.homologyπ (n : ℤ) ≫ homologyMap (chainMap A l hl) (n : ℤ) := by
  rw [homologyπ_naturality, homologyπ_naturality, ← Category.assoc]
  congr 1
  rw [← cancel_mono (K.iCycles (n : ℤ)), Category.assoc, cyclesMap_i, ← Category.assoc,
    stageCycle_i, cyclesMap_i, Category.assoc]
  change coordinate A n ≫ (l n).map ≫ (A.incl (n + 1)).f (n : ℤ) =
    A.cellularInt.iCycles (n : ℤ) ≫ component A l (n : ℤ)
  rw [component_nat]
  exact Category.assoc _ _ _

private theorem projected_class_cycle (A : Filtration K) (n : ℕ)
    (x : (A.stage (n + 1)).homology (n : ℤ)) :
    ∃ z : A.cellularInt.cycles (n : ℤ),
      coordinate A n z = homologyMap (A.sequence n).g (n : ℤ) x := by
  let j : ℤ := n
  let k : ℤ := j - 1
  have hk : (ComplexShape.down ℤ).next j = k :=
    (ComplexShape.down ℤ).next_eq' (by change k + 1 = j; dsimp [k]; omega)
  let w := homologyMap (A.sequence n).g j x
  let y := (A.degreeIso n).inv w
  have hy : A.cellularInt.d j k y = 0 := by
    cases n with
    | zero =>
      have hneg : k < 0 := by dsimp [k, j]; omega
      rw [(A.cellularInt_negative k hneg).eq_of_tgt (A.cellularInt.d j k) 0]
      rfl
    | succ m =>
      have he : k = (m : ℤ) := by dsimp [k, j]; omega
      have hd := A.cellularInt_d m
      change A.cellularInt.d j (m : ℤ) = _ at hd
      -- The projected class lies in the kernel of the connecting morphism.
      have hzero : homologyMap (A.sequence (m + 1)).g j ≫ A.delta m = 0 :=
        (shortExact_of_degreewise_shortExact _ (A.sequence_exact (m + 1))).comp_δ _ _ _
      have hw : A.delta m w = 0 := by
        exact congrArg (fun (f : (A.stage (m + 2)).homology j ⟶
          (A.stage (m + 1)).homology (m : ℤ)) => f x) hzero
      dsimp only [y]
      rw [he, hd]
      change (A.degreeIso m).inv (A.boundary m
        ((A.degreeIso (m + 1)).hom ((A.degreeIso (m + 1)).inv w))) = 0
      rw [Iso.inv_hom_id_apply]
      change (A.degreeIso m).inv (homologyMap (A.sequence m).g (m : ℤ) (A.delta m w)) = 0
      rw [hw, map_zero, map_zero]
  let z := A.cellularInt.cyclesMk y k hk hy
  refine ⟨z, ?_⟩
  change (A.degreeIso n).hom (A.cellularInt.iCycles j z) = w
  have hz : A.cellularInt.iCycles j z = y := A.cellularInt.i_cyclesMk y k hk hy
  rw [hz]
  exact Iso.inv_hom_id_apply _ _


private theorem homology_surjective (A : Filtration K) (h : Concentrated A)
    (l : ∀ n, Lift A n) (hl : Compatible A l) (n : ℕ) :
    Function.Surjective (homologyMap (chainMap A l hl) (n : ℤ)) := by
  let j : ℤ := n
  intro x
  obtain ⟨y, hy⟩ := top_surjects A h n x
  obtain ⟨z, hz⟩ := projected_class_cycle A n y
  have he : (A.stage (n + 1)).homologyπ j (stageCycle A l hl n z) = y := by
    apply (ModuleCat.mono_iff_injective _).mp (mono_top_projection A h n)
    exact (congrArg (fun (f : A.cellularInt.cycles j ⟶ A.cell n) => f z)
      (stageCycle_class A l hl n)).trans hz
  refine ⟨A.cellularInt.homologyπ j z, ?_⟩
  calc
    _ = homologyMap (A.incl (n + 1)) j ((A.stage (n + 1)).homologyπ j (stageCycle A l hl n z)) :=
      (congrArg (fun (f : A.cellularInt.cycles j ⟶ K.homology j) => f z)
        (stageCycle_total A l hl n)).symm
    _ = x := by rw [he, hy]

private theorem homology_injective (A : Filtration K) (h : Concentrated A)
    (l : ∀ n, Lift A n) (hl : Compatible A l) (n : ℕ) :
    Function.Injective (homologyMap (chainMap A l hl) (n : ℤ)) := by
  let j : ℤ := n
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z, rfl⟩ := homologyπ_surjective A.cellularInt j x
  let y := (A.stage (n + 1)).homologyπ j (stageCycle A l hl n z)
  have hy : homologyMap (A.incl (n + 1)) j y = 0 :=
    (congrArg (fun (f : A.cellularInt.cycles j ⟶ K.homology j) => f z)
      (stageCycle_total A l hl n)).trans hx
  have he : homologyMap (A.step (n + 1)) j y = 0 := by
    apply next_stage_injective A h n
    have hw := congrArg (fun (f : A.stage (n + 1) ⟶ K) => homologyMap f j y)
      (A.step_incl (n + 1))
    rw [homologyMap_comp] at hw
    exact hw.trans hy
  have hLES := (shortExact_of_degreewise_shortExact _ (A.sequence_exact (n + 1))).homology_exact₁
    ((n + 1 : ℕ) : ℤ) j (by simp [j])
  obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp hLES y he
  change A.delta n w = y at hw
  have hcoord : A.boundary n w = coordinate A n z := by
    change homologyMap (A.sequence n).g j (A.delta n w) = _
    rw [hw]
    exact congrArg (fun (f : A.cellularInt.cycles j ⟶ A.cell n) => f z)
      (stageCycle_class A l hl n)
  let i : ℤ := (n + 1 : ℕ)
  let v := (A.degreeIso (n + 1)).inv w
  have hz : A.cellularInt.toCycles i j v = z := by
    apply cycles_injective A.cellularInt j
    apply (ModuleCat.mono_iff_injective _).mp (show Mono (A.degreeIso n).hom from inferInstance)
    have hd := congrArg (fun (f : A.cellularInt.X i ⟶ A.cellularInt.X j) => f v)
      (A.cellularInt.toCycles_i i j)
    change A.cellularInt.iCycles j (A.cellularInt.toCycles i j v) = A.cellularInt.d i j v at hd
    rw [hd, A.cellularInt_d n]
    change (A.degreeIso n).hom ((A.degreeIso n).inv
      (A.boundary n ((A.degreeIso (n + 1)).hom ((A.degreeIso (n + 1)).inv w)))) =
      coordinate A n z
    rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply, hcoord]
  rw [← hz]
  exact congrArg (fun (f : A.cellularInt.X i ⟶ A.cellularInt.homology j) => f v)
    (A.cellularInt.toCycles_comp_homologyπ i j)

private theorem comparison_quasiIso (A : Filtration K) (h : Concentrated A)
    (l : ∀ n, Lift A n) (hl : Compatible A l) : QuasiIso (chainMap A l hl) := by
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  by_cases hj : 0 ≤ j
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = j := ⟨j.toNat, Int.toNat_of_nonneg hj⟩
    have := (ModuleCat.epi_iff_surjective _).mpr (homology_surjective A h l hl n)
    have := (ModuleCat.mono_iff_injective _).mpr (homology_injective A h l hl n)
    exact isIso_of_mono_of_epi _
  · have hD := (A.cellularInt.sc j).isZero_homology_of_isZero_X₂
      (A.cellularInt_negative j (by omega))
    have hK := (K.sc j).isZero_homology_of_isZero_X₂ (A.negative j (by omega))
    exact isIso_of_source_target_iso_zero _ hD.isoZero hK.isoZero

/-- The positive cellular complex of an exhaustive filtration with projective homology
in each layer's cellular degree maps by a filtered quasi-isomorphism to the total complex. -/
theorem comparison : Comparison.{u,v} := by
  intro R _ K A h hp
  obtain ⟨l, hl⟩ := compatible_lifts A h hp
  refine ⟨chainMap A l hl, ?_, comparison_quasiIso A h l hl⟩
  intro n
  exact ⟨(l n).map, component_nat A l n, (l n).cycles, (l n).proj, (l n).class_eq⟩

end KTheoryFoundations.FilteredChainComparison
