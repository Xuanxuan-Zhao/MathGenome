import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvMulti
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RationalOps
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fin.Tuple.Sort

open scoped BigOperators

namespace LocalUniformity.InvMulti

open InvMultidegreeDataSpec InvMultiSpec InvPolySpec

noncomputable section

universe u v

private theorem totalDegree_add {r : ℕ} (α β : Fin r → ℕ) :
    totalDegree (α + β) = totalDegree α + totalDegree β :=
  Finset.sum_add_distrib

private theorem totalDegree_mono {r : ℕ} {α β : Fin r → ℕ} (h : α ≤ β) :
    totalDegree α ≤ totalDegree β :=
  Finset.sum_le_sum fun i _ => h i

private theorem totalDegree_zero {r : ℕ} : totalDegree (0 : Fin r → ℕ) = 0 := by
  simp [totalDegree]

private theorem zero_of_totalDegree_zero {r : ℕ} {α : Fin r → ℕ}
    (h : totalDegree α = 0) : α = 0 := by
  funext i
  have hle : α i ≤ totalDegree α :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)
  exact Nat.eq_zero_of_le_zero (hle.trans_eq h)

private theorem bracket_iSup {N : NilpotentLieGroup.{u,v}} {I J : Sort*}
    (P : I → Submodule ℝ N.Algebra) (Q : J → Submodule ℝ N.Algebra)
    (R : Submodule ℝ N.Algebra)
    (h : ∀ i j x y, x ∈ P i → y ∈ Q j → ⁅x,y⁆ ∈ R)
    {x y : N.Algebra} (hx : x ∈ ⨆ i, P i) (hy : y ∈ ⨆ j, Q j) :
    ⁅x,y⁆ ∈ R := by
  let l : N.Algebra →ₗ[ℝ] N.Algebra :=
    { toFun := fun a => ⁅a,y⁆
      map_add' := fun a b => add_lie a b y
      map_smul' := fun c a => smul_lie c a y }
  have hl : (⨆ i, P i) ≤ R.comap l := by
    apply iSup_le
    intro i a ha
    let m : N.Algebra →ₗ[ℝ] N.Algebra :=
      { toFun := fun b => ⁅a,b⁆
        map_add' := fun b c => lie_add a b c
        map_smul' := fun c b => lie_smul c a b }
    have hm : (⨆ j, Q j) ≤ R.comap m :=
      iSup_le fun j b hb => h i j a b ha hb
    exact hm hy
  exact hl hx

private theorem iSup_subtype_eq {I : Type*} {N : NilpotentLieGroup.{u,v}}
    (V : I → Submodule ℝ N.Algebra) (p : I → Prop) :
    (⨆ i : {i // p i}, V i.val) = ⨆ (i : I) (_ : p i), V i := by
  refine le_antisymm (iSup_le fun i => ?_) (iSup_le fun i => iSup_le fun hi => ?_)
  · exact (le_iSup (fun _ : p i.val => V i.val) i.property).trans
      (le_iSup (fun j => ⨆ _ : p j, V j) i.val)
  · exact le_iSup (fun i : {i // p i} => V i.val) ⟨i,hi⟩

private theorem totalLayer_eq {N : NilpotentLieGroup.{u,v}} {r : ℕ} {D : DegreeSet r}
    (L : Filtration N D) (i : ℕ) :
    totalLayer L i =
      ⨆ α : {α // α ∈ D.indices ∧ max 1 i ≤ totalDegree α}, L.layer α.val := by
  rw [iSup_subtype_eq]
  refine le_antisymm (iSup_le fun α => iSup_le fun hD => iSup_le fun hi => ?_)
    (iSup_le fun α => iSup_le fun h => ?_)
  · exact le_iSup_of_le α (le_iSup (fun _ : α ∈ D.indices ∧ _ => L.layer α) ⟨hD,hi⟩)
  · exact le_iSup_of_le α
      (le_iSup_of_le h.1 (le_iSup (fun _ : max 1 i ≤ totalDegree α => L.layer α) h.2))

theorem totalLayers.{a,b} : totalLayersStatement.{a,b} := by
  intro N r D L
  have hincl (i : ℕ) (α : Fin r → ℕ) (h : max 1 i ≤ totalDegree α) :
      L.layer α ≤ totalLayer L i := by
    by_cases hα : α ∈ D.indices
    · rw [totalLayer_eq]
      exact le_iSup (fun α : {α // α ∈ D.indices ∧ max 1 i ≤ totalDegree α} =>
        L.layer α.val) ⟨α,hα,h⟩
    · rw [L.trivial _ hα]
      exact bot_le
  have hanti : Antitone (totalLayer L) := by
    intro i j hij
    rw [totalLayer_eq L j]
    exact iSup_le fun α => hincl i α ((max_le_max_left 1 hij).trans α.property.2)
  refine ⟨rfl, hanti, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [totalLayer_eq]
    refine le_antisymm (iSup_le fun α => ?_) bot_le
    exact False.elim (hi.not_ge
      ((le_max_right 1 i).trans (α.property.2.trans (D.totalDegree_le _ α.property.1))))
  · intro i j X Y hX hY
    rw [totalLayer_eq] at hX hY
    refine bracket_iSup _ _ _ (fun α β x y hx hy => ?_) hX hY
    refine hincl (i + j) (α.val + β.val) ?_ (L.bracket_mem hx hy)
    rw [totalDegree_add]
    have hα := α.property.2
    have hβ := β.property.2
    exact max_le (by omega)
      (Nat.add_le_add ((le_max_right 1 i).trans hα) ((le_max_right 1 j).trans hβ))
  · intro α hα hp
    exact hincl _ _ (max_le hp le_rfl)
  · intro α hα hm X hX Y hY
    rw [totalLayer_eq] at hY
    have hXs : X ∈ (⨆ (_ : Unit), L.layer α) :=
      Submodule.mem_iSup_of_mem () hX
    have hz : ⁅X,Y⁆ ∈ (⊥ : Submodule ℝ N.Algebra) := by
      refine bracket_iSup _ _ _ (fun _ β x y hx hy => ?_) hXs hY
      have hnot : α + β.val ∉ D.indices := by
        intro h
        have he := hm (α + β.val) h (fun i => Nat.le_add_right _ _)
        have hzβ : totalDegree β.val = 0 := by
          have hh := congrArg totalDegree he
          rw [totalDegree_add] at hh
          omega
        exact (Nat.not_succ_le_zero 0) (by simpa [hzβ] using β.property.2)
      have hb := L.bracket_mem hx hy
      rwa [L.trivial _ hnot] at hb
    simpa using hz

private theorem controlled_iSup {I : Type*} {d C : ℕ} {A : ℝ}
    (V : I → Submodule ℝ (Fin d → ℝ)) (hd : InvSizeSpec.ControlledCount A C d)
    (hV : ∀ i, InvSizeSpec.ControlledSubspace A C (V i)) :
    InvSizeSpec.ControlledSubspace A C (⨆ i, V i) := by
  classical
  let S : Set (Fin d → ℝ) :=
    {x | ∃ q : Fin d → ℚ, (∀ j, (InvSizeSpec.rationalHeight (q j) : ℝ) ≤ InvSizeSpec.Q A C) ∧
      (fun j => (q j : ℝ)) = x ∧ ∃ i, x ∈ V i}
  have hs : Submodule.span ℝ S = ⨆ i, V i := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun i => ?_)
    · rintro x ⟨q, hq, rfl, i, hi⟩
      exact Submodule.mem_iSup_of_mem i hi
    · rcases hV i with ⟨m, B, _, _, hB, _, hspan⟩
      rw [← hspan]
      refine Submodule.span_mono ?_
      rintro x ⟨j, rfl⟩
      exact ⟨fun l => B l j, fun l => hB l j, rfl, i,
        hspan ▸ Submodule.subset_span ⟨j, rfl⟩⟩
  obtain ⟨f, hf, hspan, hind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  choose q hq heq _ using hf
  let m := Module.finrank ℝ (Submodule.span ℝ S)
  let B : Matrix (Fin d) (Fin m) ℚ := fun j i => q i j
  have hm : m ≤ d := by
    simpa [m] using (Submodule.finrank_le (Submodule.span ℝ S))
  have hB : (fun i j => (B j i : ℝ)) = f := funext heq
  refine ⟨m, B, hd, ?_, fun j i => hq i j, ?_, ?_⟩
  · exact (Nat.cast_le.mpr hm).trans hd
  · rw [hB]
    exact hind
  · rw [hB, hspan, hs]

private theorem projectedIndex_add {r t : ℕ} (ρ : Fin r → Option (Fin t))
    (α β : Fin r → ℕ) :
    projectedIndex ρ (α + β) = projectedIndex ρ α + projectedIndex ρ β := by
  funext j
  simp only [projectedIndex, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp_all

/-- Fixing variables can only lower total degree, and identification preserves
it when every variable is retained. -/
theorem totalDegree_projectedIndex {r t : ℕ} (ρ : Fin r → Option (Fin t))
    (α : Fin r → ℕ) :
    totalDegree (projectedIndex ρ α) =
      ∑ i : Fin r, if ρ i = none then 0 else α i := by
  unfold totalDegree projectedIndex
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases ρ i with
  | none => simp
  | some j =>
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      simp [hj'.symm]
    · simp

theorem totalDegree_projectedIndex_le {r t : ℕ} (ρ : Fin r → Option (Fin t))
    (α : Fin r → ℕ) : totalDegree (projectedIndex ρ α) ≤ totalDegree α := by
  rw [totalDegree_projectedIndex]
  exact Finset.sum_le_sum fun i _ => by split <;> simp

private theorem projectedLayer_eq {N : NilpotentLieGroup.{u,v}} {r t : ℕ}
    {D : DegreeSet r} (L : Filtration N D) (ρ : Fin r → Option (Fin t)) (β : Fin t → ℕ) :
    projectedLayer L ρ β =
      ⨆ α : {α // α ∈ D.indices ∧ β ≤ projectedIndex ρ α}, L.layer α.val := by
  rw [projectedLayer, iSup_subtype_eq]
  refine le_antisymm (iSup_le fun α => iSup_le fun h => ?_)
    (iSup_le fun α => iSup_le fun h => ?_)
  · by_cases hα : α ∈ D.indices
    · exact le_iSup_of_le α (le_iSup (fun _ : α ∈ D.indices ∧ _ => L.layer α) ⟨hα,h⟩)
    · rw [L.trivial _ hα]
      exact bot_le
  · exact le_iSup_of_le α (le_iSup (fun _ : β ≤ projectedIndex ρ α => L.layer α) h.2)

/-- At an output variable with one preimage, the corresponding old exponent
can be held equal to the new exponent. This gives the source's exact-layer
formula for specialization and for the variables unaffected by an identification. -/
theorem projectedLayer_eq_of_singleton_fibers
    {N : NilpotentLieGroup.{u,v}} {r t : ℕ} {D : DegreeSet r} (L : Filtration N D)
    (ρ : Fin r → Option (Fin t)) (β : Fin t → ℕ)
    (keep : Set (Fin t)) (ι : Fin t → Fin r)
    (hι : ∀ j ∈ keep, ∀ i, ρ i = some j ↔ i = ι j) :
    projectedLayer L ρ β =
      ⨆ (α : Fin r → ℕ) (_ : β ≤ projectedIndex ρ α)
        (_ : ∀ j ∈ keep, α (ι j) = β j), L.layer α := by
  classical
  have hsum (α : Fin r → ℕ) (j : Fin t) (hj : j ∈ keep) :
      projectedIndex ρ α j = α (ι j) := by
    unfold projectedIndex
    rw [Finset.sum_eq_single (ι j)]
    · simp [(hι j hj (ι j)).2 rfl]
    · intro i _ hi
      simp [show ρ i ≠ some j from fun h => hi ((hι j hj i).mp h)]
    · simp
  refine le_antisymm ?_ (iSup_le fun α => iSup_le fun h => iSup_le fun _ =>
    le_iSup_of_le α (le_iSup (fun _ : β ≤ projectedIndex ρ α => L.layer α) h))
  refine iSup_le fun α => iSup_le fun hα => ?_
  let α' (i : Fin r) : ℕ := (ρ i).elim (α i) (fun j => if j ∈ keep then β j else α i)
  have hle : α' ≤ α := by
    intro i
    cases h : ρ i with
    | none => simp [α', h]
    | some j =>
      by_cases hj : j ∈ keep
      · have hji := (hι j hj i).mp h
        have h₀ := hα j
        rw [hsum α j hj, ← hji] at h₀
        simpa [α', h, hj] using h₀
      · simp [α', h, hj]
  have heq : ∀ j ∈ keep, α' (ι j) = β j := by
    intro j hj
    simp [α', (hι j hj (ι j)).2 rfl, hj]
  have hnew : β ≤ projectedIndex ρ α' := by
    intro j
    by_cases hj : j ∈ keep
    · rw [hsum α' j hj, heq j hj]
    · refine (hα j).trans_eq ?_
      unfold projectedIndex
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : ρ i = some j <;> simp [h, α', hj]
  exact (L.decreasing hle).trans (le_iSup_of_le α' (le_iSup_of_le hnew
    (le_iSup (fun _ : ∀ j ∈ keep, α' (ι j) = β j => L.layer α') heq)))

private def fixedFactor {r t : ℕ} (ρ : Fin r → Option (Fin t))
    (c : Fin r → ℝ) (α : Fin r → ℕ) : ℝ :=
  ∏ i, if ρ i = none then c i ^ α i else 1

private theorem monomial_substitute {r t : ℕ} (ρ : Fin r → Option (Fin t))
    (c : Fin r → ℝ) (α : Fin r → ℕ) (x : Fin t → ℝ) :
    monomial α (substitute ρ c x) =
      monomial (projectedIndex ρ α) x * fixedFactor ρ c α := by
  unfold monomial projectedIndex fixedFactor
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases h : ρ i with
  | none => simp [substitute, h]
  | some j =>
    simp only [substitute, h, Option.elim_some, reduceCtorEq, ite_false, mul_one]
    rw [Finset.prod_eq_single j]
    · simp
    · intro k hk hkj
      simp [hkj.symm]
    · simp

theorem reindex.{a,b} : reindexStatement.{a,b} := by
  classical
  intro r t K J C
  refine ⟨C, ?_⟩
  intro N k d D M B L A ρ hK hA hL hJ
  let D' : DegreeSet t :=
    { indices := {β | ∃ α ∈ D.indices, β ≤ projectedIndex ρ α}
      downwardClosed := by
        rintro β β' hle ⟨α, hα, hh⟩
        exact ⟨α, hα, hle.trans hh⟩
      bound := J
      totalDegree_le := by
        rintro β ⟨α, hα, hh⟩
        exact (totalDegree_mono hh).trans (hJ α hα) }
  have hincl (α : Fin r → ℕ) (β : Fin t → ℕ) (h : β ≤ projectedIndex ρ α) :
      L.layer α ≤ projectedLayer L ρ β :=
    le_iSup_of_le α (le_iSup (fun _ : β ≤ projectedIndex ρ α => L.layer α) h)
  let L' : Filtration N D' :=
    { layer := projectedLayer L ρ
      layer_zero := top_unique (L.layer_zero ▸ hincl 0 0 (fun _ => Nat.zero_le _))
      decreasing := by
        intro β β' h
        rw [projectedLayer_eq L ρ β']
        exact iSup_le fun α => hincl _ _ (h.trans α.property.2)
      trivial := by
        intro β h
        rw [projectedLayer_eq]
        exact le_antisymm (iSup_le fun α => False.elim (h ⟨α, α.property.1, α.property.2⟩)) bot_le
      bracket_mem := by
        intro β β' X Y hx hy
        rw [projectedLayer_eq] at hx hy
        refine bracket_iSup _ _ _ (fun α α' x y hx' hy' => ?_) hx hy
        apply hincl _ _ _ (L.bracket_mem hx' hy')
        rw [projectedIndex_add]
        exact add_le_add α.property.2 α'.property.2 }
  refine ⟨D', L', rfl, rfl, fun _ => rfl, ⟨hL.1, hL.2.1, ?_⟩, le_rfl, ?_⟩
  · intro β _
    change InvSizeSpec.ControlledSubspace A C
      ((projectedLayer L ρ β).map B.basis.equivFun.toLinearMap)
    rw [projectedLayer_eq, Submodule.map_iSup]
    exact controlled_iSup _ hL.1 fun α => hL.2.2 α α.property.1
  · intro p c
    let coeff (β : MultiIndex t J) : N.Algebra :=
      ∑ α : MultiIndex r D.bound,
        if α.val ∈ D.indices ∧ β.val = projectedIndex ρ α.val then
          fixedFactor ρ c α.val • p.coefficient α else 0
    let p' : Trajectory L' :=
      { coefficient := coeff
        mem_layer := by
          intro β
          apply Submodule.sum_mem
          intro α _
          split
          next h =>
            exact (L'.layer β.val).smul_mem _ (hincl _ _ h.2.le (p.mem_layer α))
          next => exact (L'.layer β.val).zero_mem }
    refine ⟨p', fun x => ?_⟩
    change (∑ β : MultiIndex t J, monomial β.val x • coeff β) =
      ∑ α : MultiIndex r D.bound, monomial α.val (substitute ρ c x) • p.coefficient α
    simp only [coeff, Finset.smul_sum, smul_ite, smul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases hα : α.val ∈ D.indices
    · let β : MultiIndex t J := ⟨projectedIndex ρ α.val, hJ α.val hα⟩
      rw [Finset.sum_eq_single β]
      · simp only [hα, true_and, show β.val = projectedIndex ρ α.val from rfl,
          ite_true, smul_smul, monomial_substitute]
      · intro j _ hj
        have hne : j.val ≠ projectedIndex ρ α.val :=
          fun h => hj (Subtype.ext h)
        simp [hne]
      · simp
    · have hz := p.mem_layer α
      rw [L.trivial _ hα, Submodule.mem_bot] at hz
      simp [hα, hz]

section Normalization

open LieAlgebrasAndRepresentations
open scoped LocalUniformity.BchPolynomialSpec

variable {N : NilpotentLieGroup.{u,v}} {r : ℕ} {D : DegreeSet r} {L : Filtration N D}

private theorem monomial_add (α β : Fin r → ℕ) (x : Fin r → ℝ) :
    monomial (α + β) x = monomial α x * monomial β x := by
  simp only [monomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

private def logFunctions (L : Filtration N D) : Submodule ℝ ((Fin r → ℝ) → N.Algebra) where
  carrier := Set.range (Trajectory.logPolynomial (L := L))
  zero_mem' := ⟨⟨fun _ => 0, fun α => (L.layer α.val).zero_mem⟩, by
    funext x
    simp [Trajectory.logPolynomial]⟩
  add_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    refine ⟨⟨fun α => p.coefficient α + q.coefficient α,
      fun α => (L.layer α.val).add_mem (p.mem_layer α) (q.mem_layer α)⟩, ?_⟩
    funext x
    simp [Trajectory.logPolynomial, smul_add, Finset.sum_add_distrib]
  smul_mem' := by
    rintro c _ ⟨p, rfl⟩
    refine ⟨⟨fun α => c • p.coefficient α,
      fun α => (L.layer α.val).smul_mem _ (p.mem_layer α)⟩, ?_⟩
    funext x
    simp [Trajectory.logPolynomial, Finset.smul_sum, smul_comm _ c]

private theorem logFunctions_const (z : N.Algebra) :
    (fun _ => z) ∈ logFunctions L := by
  classical
  let c : Trajectory L :=
    { coefficient := fun α => if α.val = 0 then z else 0
      mem_layer := fun α => by
        by_cases h : α.val = 0
        · rw [ite_eq_left h, h, L.layer_zero]
          exact Submodule.mem_top
        · rw [ite_eq_right h]
          exact (L.layer α.val).zero_mem }
  refine ⟨c, ?_⟩
  funext x
  unfold Trajectory.logPolynomial
  let o : MultiIndex r D.bound := ⟨0, totalDegree_zero.trans_le (Nat.zero_le _)⟩
  rw [Finset.sum_eq_single o]
  · simp [c, o, monomial]
  · intro α _ hα
    have hn : α.val ≠ 0 := fun h => hα (Subtype.ext h)
    simp [c, hn]
  · simp

private theorem logFunctions_lie {f g : (Fin r → ℝ) → N.Algebra}
    (hf : f ∈ logFunctions L) (hg : g ∈ logFunctions L) :
    (fun x => ⁅f x,g x⁆) ∈ logFunctions L := by
  classical
  obtain ⟨p, rfl⟩ := hf
  obtain ⟨q, rfl⟩ := hg
  let coeff (γ : MultiIndex r D.bound) : N.Algebra :=
    ∑ α : MultiIndex r D.bound, ∑ β : MultiIndex r D.bound,
      if γ.val = α.val + β.val then ⁅p.coefficient α,q.coefficient β⁆ else 0
  let u : Trajectory L :=
    { coefficient := coeff
      mem_layer := by
        intro γ
        apply Submodule.sum_mem
        intro α _
        apply Submodule.sum_mem
        intro β _
        split
        next h => simpa only [h] using L.bracket_mem (p.mem_layer α) (q.mem_layer β)
        next => exact (L.layer γ.val).zero_mem }
  refine ⟨u, ?_⟩
  funext x
  change (∑ γ : MultiIndex r D.bound, monomial γ.val x • coeff γ) =
    ⁅p.logPolynomial x,q.logPolynomial x⁆
  simp only [coeff, Trajectory.logPolynomial, Finset.smul_sum, smul_ite, smul_zero]
  rw [sum_lie]
  simp only [lie_sum, smul_lie, lie_smul, smul_smul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases h : totalDegree (α.val + β.val) ≤ D.bound
  · let γ : MultiIndex r D.bound := ⟨α.val + β.val, h⟩
    rw [Finset.sum_eq_single γ]
    · simp [γ, monomial_add, mul_comm]
    · intro j _ hj
      have hn : j.val ≠ α.val + β.val := fun h => hj (Subtype.ext h)
      simp [hn]
    · simp
  · have hz := L.bracket_mem (p.mem_layer α) (q.mem_layer β)
    rw [L.trivial _ (fun hD => h (D.totalDegree_le _ hD)), Submodule.mem_bot] at hz
    simp [hz]

private theorem logFunctions_bch (s : ℕ) {f g : (Fin r → ℝ) → N.Algebra}
    (hf : f ∈ logFunctions L) (hg : g ∈ logFunctions L) :
    (fun x => BchPolynomialSpec.lawValue s (f x) (g x)) ∈ logFunctions L := by
  have hw (w : NilpotentBCH.Word (FormalBCH.Two ℚ)) :
      (fun x => w.eval (k := ℚ) (NilpotentBCH.inputMap (f x) (g x))) ∈ logFunctions L := by
    induction w with
    | letter a =>
      change (a 0 : ℝ) • f + (a 1 : ℝ) • g ∈ logFunctions L
      exact (logFunctions L).add_mem ((logFunctions L).smul_mem _ hf)
        ((logFunctions L).smul_mem _ hg)
    | bracket a b ha hb => exact logFunctions_lie ha hb
  change (fun x => (NilpotentBCH.truncatedPolynomial ℚ s).eval
    (NilpotentBCH.inputMap (f x) (g x))) ∈ logFunctions L
  generalize NilpotentBCH.truncatedPolynomial ℚ s = P
  induction P with
  | nil => exact (logFunctions L).zero_mem
  | cons a P ih => exact (logFunctions L).add_mem ((logFunctions L).smul_mem (a.1 : ℝ) (hw a.2)) ih

private theorem logPolynomial_at_zero (p : Trajectory L) :
    p.logPolynomial 0 =
      p.coefficient ⟨0, totalDegree_zero.trans_le (Nat.zero_le _)⟩ := by
  classical
  unfold Trajectory.logPolynomial
  let o : MultiIndex r D.bound := ⟨0, totalDegree_zero.trans_le (Nat.zero_le _)⟩
  rw [Finset.sum_eq_single o]
  · simp [o, monomial]
  · intro α _ hα
    have hn : α.val ≠ 0 := fun h => hα (Subtype.ext h)
    have hex : ∃ i, α.val i ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    obtain ⟨i,hi⟩ := hex
    have hm : monomial α.val 0 = 0 := by
      unfold monomial
      exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
    rw [hm, zero_smul]
  · simp

/-- Boundedness of the constants is immaterial for preservation of adaptation
under the two constant translates. -/
theorem normalizeTrajectory (p : Trajectory L) (s : ℕ)
    (hs : N.lowerCentral (s + 1) = ⊥) (a γ : N.G) (h0 : p.eval 0 = a * γ) :
    ∃ q : Trajectory L, q.logPolynomial 0 = 0 ∧
      ∀ x, q.eval x = a⁻¹ * p.eval x * γ⁻¹ := by
  have hleft : (fun _ : Fin r → ℝ => N.log a⁻¹) ∈ logFunctions L := logFunctions_const _
  have hright : (fun _ : Fin r → ℝ => N.log γ⁻¹) ∈ logFunctions L := logFunctions_const _
  have hp : p.logPolynomial ∈ logFunctions L := ⟨p,rfl⟩
  obtain ⟨q, hq⟩ := logFunctions_bch s (logFunctions_bch s hleft hp) hright
  have heval x : q.eval x = a⁻¹ * p.eval x * γ⁻¹ := by
    unfold Trajectory.eval
    rw [congrFun hq x, BchPolynomial.exponential N s hs, BchPolynomial.exponential N s hs,
      (Bch.diffeomorphism N).2.1, (Bch.diffeomorphism N).2.1]
  refine ⟨q, (Bch.diffeomorphism N).1.injective ?_, heval⟩
  change q.eval 0 = N.exp 0
  rw [heval, h0, ← mul_assoc, inv_mul_cancel, one_mul, mul_inv_cancel]
  have hz := Bch.integerPower N (1 : N.G) 0
  simpa [NilpotentLieGroup.realPower] using hz.symm

/-- A normalized trajectory has every log coefficient in its ordinary layer,
including its constant coefficient. -/
theorem normalizedCoefficients (p : Trajectory L) (h0 : p.logPolynomial 0 = 0)
    (α : MultiIndex r D.bound) :
    p.coefficient α ∈ totalLayer L (totalDegree α.val) := by
  by_cases hα : α.val = 0
  · obtain rfl : α = ⟨0, totalDegree_zero.trans_le (Nat.zero_le _)⟩ := Subtype.ext hα
    rw [logPolynomial_at_zero] at h0
    rw [h0]
    exact Submodule.zero_mem _
  by_cases hD : α.val ∈ D.indices
  · exact (totalLayers (L := L)).2.2.2.2.1 α.val hD
      (Nat.pos_of_ne_zero fun h => hα (zero_of_totalDegree_zero h)) (p.mem_layer α)
  · have hz := p.mem_layer α
    rw [L.trivial _ hD, Submodule.mem_bot] at hz
    rw [hz]
    exact Submodule.zero_mem _

end Normalization

section Restriction

open private law_of_lie_eq_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch

variable {N P : NilpotentLieGroup.{u,v}} {r k d : ℕ} {D : DegreeSet r} {L : Filtration N D}

/-- Every ordinary layer is controlled in the original coordinates. -/
theorem controlledTotalLayers {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    {A : ℝ} {C : ℕ} (h : ControlledFiltration B A C L) (i : ℕ) :
    InvSizeSpec.ControlledSubspace A C ((totalLayer L i).map B.basis.equivFun.toLinearMap) := by
  rw [totalLayer_eq, Submodule.map_iSup]
  exact controlled_iSup _ h.1 fun α => h.2.2 _ α.property.1

/-- The first ordinary layer as a Lie subalgebra of the original algebra. -/
def firstLayer (L : Filtration N D) : LieSubalgebra ℝ N.Algebra :=
  { totalLayer L 1 with
    lie_mem' := fun hx hy => (totalLayers (L := L)).2.1
      (show 1 ≤ 1 + 1 by decide) ((totalLayers (L := L)).2.2.2.1 1 1 _ _ hx hy) }

/-- Pull back the total-degree filtration to a realization of the first layer. -/
def ordinaryLieFiltration (l : P.Algebra ≃ₗ⁅ℝ⁆ firstLayer L) :
    BchSpec.LieFiltration P D.bound := by
  let incl : P.Algebra →ₗ[ℝ] N.Algebra :=
    (firstLayer L).toSubmodule.subtype.comp l.toLinearEquiv.toLinearMap
  let V (i : ℕ) : LieSubalgebra ℝ P.Algebra :=
    { (totalLayer L i).comap incl with
      lie_mem' := by
        intro x y hx hy
        change (l ⁅x,y⁆ : N.Algebra) ∈ totalLayer L i
        rw [show l ⁅x,y⁆ = ⁅l x,l y⁆ from l.toLieHom.map_lie x y]
        exact (totalLayers (L := L)).2.1
          (Nat.le_add_right i i) ((totalLayers (L := L)).2.2.2.1 i i _ _ hx hy) }
  have hV : ∀ i z, z ∈ V i ↔ (l z : N.Algebra) ∈ totalLayer L i := fun _ _ => Iff.rfl
  refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
  · apply top_unique
    intro z _
    rw [hV, (totalLayers (L := L)).1]
    exact (l z).property
  · exact top_unique fun z _ => (hV 1 z).mpr (l z).property
  · intro i j hij z hz
    exact (hV i z).mpr ((totalLayers (L := L)).2.1 hij ((hV j z).mp hz))
  · intro i hi
    refine le_antisymm (fun z hz => ?_) bot_le
    rw [LieSubalgebra.mem_bot]
    apply l.injective
    apply Subtype.ext
    have hh := (hV i z).mp hz
    rw [(totalLayers (L := L)).2.2.1 i hi, Submodule.mem_bot] at hh
    simpa using hh
  · intro i j x y hx hy
    rw [hV, show l ⁅x,y⁆ = ⁅l x,l y⁆ from l.toLieHom.map_lie x y]
    exact (totalLayers (L := L)).2.2.2.1 i j _ _ ((hV i x).mp hx) ((hV j y).mp hy)

/-- A normalized multidegree polynomial can be read in the native algebra of
the first layer, with the same coefficients under the embedding. -/
theorem ordinaryPolynomial (l : P.Algebra ≃ₗ⁅ℝ⁆ firstLayer L)
    (Y : FilteredLieGroup P D.bound)
    (hY : ∀ i z, z ∈ Y.lieLayer i ↔ (l z : N.Algebra) ∈ totalLayer L i)
    (q : Trajectory L) (hq : q.logPolynomial 0 = 0) :
    ∃ p : AdaptedPolynomial Y r, (∀ α, (l (p.coefficient α) : N.Algebra) = q.coefficient α) ∧
      ∀ x, (l (p.logPolynomial x) : N.Algebra) = q.logPolynomial x := by
  let coeff (α : MultiIndex r D.bound) : firstLayer L :=
    ⟨q.coefficient α, by
      have h := normalizedCoefficients q hq α
      by_cases hi : 1 ≤ totalDegree α.val
      · exact (totalLayers (L := L)).2.1 hi h
      · have he : totalDegree α.val = 0 := by omega
        rwa [he, (totalLayers (L := L)).1] at h⟩
  let p : AdaptedPolynomial Y r :=
    { coefficient := fun α => l.symm (coeff α)
      mem_layer := fun α => by
        rw [hY, l.apply_symm_apply]
        exact normalizedCoefficients q hq α }
  refine ⟨p, fun α => ?_, fun x => ?_⟩
  · change (l (l.symm (coeff α)) : N.Algebra) = q.coefficient α
    rw [l.apply_symm_apply]
  · let incl : P.Algebra →ₗ[ℝ] N.Algebra :=
      (firstLayer L).toSubmodule.subtype.comp l.toLinearEquiv.toLinearMap
    change incl (∑ α, monomial α.val x • l.symm (coeff α)) = ∑ α, monomial α.val x • q.coefficient α
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro α _
    rw [map_smul]
    change _ • (l (l.symm (coeff α)) : N.Algebra) = _
    rw [l.apply_symm_apply]

private theorem fundamentalRepresentative (hbox : GridsSpec.fundamentalBoxStatement.{u,v})
    (s k : ℕ) : ∃ C : ℕ,
      ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ) (X : FilteredNilmanifold N k)
        (B : AdaptedIntegralBasis X d),
        N.lowerCentral (s + 1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
        ∀ g : N.G, ∃ a γ : N.G, γ ∈ X.lattice ∧ g = a * γ ∧
          ‖ChartSpec.logCoords B.basis a‖ ≤ (GridsSpec.budget d M C : ℝ) ∧
          B.chainDistance 1 a ≤ (GridsSpec.budget d M C : ℝ) := by
  obtain ⟨C, hC⟩ := hbox s k
  refine ⟨C, fun N d M X B hs hM hB g => ?_⟩
  obtain ⟨laws, bounds, _⟩ := hC N d M X B hs hM hB
  obtain ⟨a, ha, _⟩ := laws.2.2.2.1 (QuotientGroup.mk g)
  have hγ := QuotientGroup.eq.mp ha.2
  exact ⟨a, a⁻¹ * g, hγ, (mul_inv_cancel_left a g).symm, bounds a ha.1⟩

variable {M : FilteredNilmanifold N k} {j : ℕ} {Y : FilteredNilmanifold P j}
variable {H : Subgroup N.G}

private def translatedQuotientMap (f : P.G ≃* H) (a : N.G)
    (hf : (Y.lattice.map f.toMonoidHom) ≤ M.lattice.subgroupOf H) : Y.Quotient → M.Quotient :=
  fun q => Quotient.liftOn' q (fun g : P.G => QuotientGroup.mk (a * f g)) (by
    intro g h hgh
    have hh : g⁻¹ * h ∈ Y.lattice := QuotientGroup.leftRel_apply.mp hgh
    apply QuotientGroup.eq.mpr
    have hx := hf (Subgroup.mem_map.mpr ⟨_, hh, rfl⟩)
    change ((f (g⁻¹ * h) : H) : N.G) ∈ M.lattice at hx
    simpa using hx)

private theorem centralExpCommutes {s : ℕ} (hs : N.lowerCentral (s + 1) = ⊥)
    {Z : N.Algebra} (hZ : ∀ W : N.Algebra, ⁅Z,W⁆ = 0) (a : N.G) :
    Commute (N.exp Z) a := by
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  have hflip : ⁅N.log a,Z⁆ = 0 := by rw [← lie_skew, hZ, neg_zero]
  have hl := law_of_lie_eq_zero BchPolynomial.firstTerms BchPolynomial.naturality hs' (hZ (N.log a))
  have hr := law_of_lie_eq_zero BchPolynomial.firstTerms BchPolynomial.naturality hs' hflip
  have h₁ := BchPolynomial.exponential N s hs Z (N.log a)
  have h₂ := BchPolynomial.exponential N s hs (N.log a) Z
  rw [hl, (Bch.diffeomorphism N).2.1] at h₁
  rw [hr, (Bch.diffeomorphism N).2.1] at h₂
  show N.exp Z * a = a * N.exp Z
  rw [← h₁, ← h₂, add_comm]

/-- An originally central direction in the realized subgroup has the same
lattice periods and induces the same action after translation. -/
theorem survivingCentralDirection {s : ℕ} (hs : N.lowerCentral (s + 1) = ⊥)
    (f : P.G ≃* H) (l : P.Algebra ≃ₗ⁅ℝ⁆ firstLayer L) (a : N.G)
    (hf : Y.lattice.map f.toMonoidHom = M.lattice.subgroupOf H)
    (he : ∀ z, (f (P.exp z) : N.G) = N.exp (l z : N.Algebra))
    (Z : N.Algebra) (hZ : ∀ X : N.Algebra, ⁅Z,X⁆ = 0)
    (z : P.Algebra) (hz : (l z : N.Algebra) = Z) :
    (∀ x : P.Algebra, ⁅z,x⁆ = 0) ∧
    (P.exp z ∈ Y.lattice ↔ N.exp Z ∈ M.lattice) ∧
    ∀ g : P.G, (QuotientGroup.mk (a * f (P.exp z * g)) : M.Quotient) =
      N.exp Z • (QuotientGroup.mk (a * f g) : M.Quotient) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    apply l.injective
    apply Subtype.ext
    change (l ⁅z,x⁆ : N.Algebra) = (l 0 : N.Algebra)
    rw [show l ⁅z,x⁆ = ⁅l z,l x⁆ from l.toLieHom.map_lie z x, map_zero]
    change ⁅(l z : N.Algebra), (l x : N.Algebra)⁆ = 0
    rw [hz, hZ]
  · have hh : (f (P.exp z) : N.G) = N.exp Z := by rw [he, hz]
    rw [← hh]
    constructor
    · intro hg
      have hh' : f (P.exp z) ∈ Y.lattice.map f.toMonoidHom :=
        Subgroup.mem_map.mpr ⟨_, hg, rfl⟩
      rwa [hf] at hh'
    · intro hg
      have hh' : f (P.exp z) ∈ Y.lattice.map f.toMonoidHom := by rwa [hf]
      obtain ⟨x, hx, heq⟩ := Subgroup.mem_map.mp hh'
      exact f.injective heq ▸ hx
  · intro g
    change (QuotientGroup.mk (a * f (P.exp z * g)) : M.Quotient) =
      QuotientGroup.mk (N.exp Z * (a * f g))
    rw [map_mul, Subgroup.coe_mul, he, hz, ← mul_assoc, ← mul_assoc,
      (centralExpCommutes hs hZ a).eq]

/-- A frequency pulls back along the surviving central subspace, with its
original real linear functional and its original lattice periods. -/
theorem pullbackVerticalFrequency {T : Submodule ℝ N.Algebra} (η : T →ₗ[ℝ] ℝ)
    (F : M.Quotient → ℂ) (F' : Y.Quotient → ℂ)
    (hF : HasVerticalFrequency M η F) (h : P.Algebra →ₗ⁅ℝ⁆ N.Algebra)
    (Zlift : ∀ z : P.Algebra, (∀ X : N.Algebra, ⁅h z,X⁆ = 0) →
      (∀ x : P.Algebra, ⁅z,x⁆ = 0) ∧
      (P.exp z ∈ Y.lattice ↔ N.exp (h z) ∈ M.lattice))
    (i : Y.Quotient → M.Quotient)
    (hF' : ∀ x, F' x = F (i x))
    (hact : ∀ z : P.Algebra, (∀ X : N.Algebra, ⁅h z,X⁆ = 0) → ∀ x : Y.Quotient,
      F' (P.exp z • x) = F (N.exp (h z) • i x)) :
    HasVerticalFrequency Y
      (η.comp ((h.toLinearMap.domRestrict (T.comap h.toLinearMap)).codRestrict T
        (fun z => z.property))) F' := by
  refine ⟨?_, ?_, ?_⟩
  · intro z x
    exact (Zlift z (hF.1 ⟨h z,z.property⟩)).1 x
  · intro z hz
    have hin := (Zlift z (hF.1 ⟨h z,z.property⟩)).2.mp hz
    exact hF.2.1 ⟨h z,z.property⟩ hin
  · intro z x
    rw [hact z (hF.1 ⟨h z,z.property⟩), hF' x]
    exact hF.2.2 ⟨h z,z.property⟩ (i x)

end Restriction

section Flag

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

private theorem extendFlagBasis (s : ℕ → Set V) (p : V → Prop)
    (hmono : Monotone (fun i => Submodule.span ℝ (s i))) (k : ℕ)
    (hp : ∀ i ≤ k, ∀ z ∈ s i, p z) :
    ∃ t : ℕ → Set V, Monotone t ∧ ∀ i ≤ k,
      (∀ z ∈ t i, p z) ∧ Submodule.span ℝ (t i) = Submodule.span ℝ (s i) ∧
        LinearIndepOn ℝ id (t i) := by
  classical
  induction k with
  | zero =>
    obtain ⟨t, ht, he, hi⟩ := exists_linearIndependent ℝ (s 0)
    exact ⟨fun _ => t, fun _ _ _ => le_rfl, fun i hi' => by
      obtain rfl : i = 0 := Nat.le_zero.mp hi'
      exact ⟨fun z hz => hp _ le_rfl z (ht hz), he, hi⟩⟩
  | succ k ih =>
    obtain ⟨t, ht, htk⟩ := ih (fun i hi => hp i (hi.trans (Nat.le_succ _)))
    obtain ⟨e, he, hte, hspan, hind⟩ := exists_linearIndepOn_id_extension
      (htk k le_rfl).2.2 (Set.subset_union_left : t k ⊆ t k ∪ s (k + 1))
    have hmem : e ⊆ Submodule.span ℝ (s (k + 1)) :=
      he.trans (Set.union_subset
        (fun z hz => hmono (Nat.le_succ k) (show z ∈ Submodule.span ℝ (s k) by
          rw [← (htk k le_rfl).2.1]
          exact Submodule.subset_span hz))
        Submodule.subset_span)
    have heq : Submodule.span ℝ e = Submodule.span ℝ (s (k + 1)) :=
      le_antisymm (Submodule.span_le.mpr hmem)
        (Submodule.span_le.mpr (Set.subset_union_right.trans hspan))
    refine ⟨fun i => if i ≤ k then t i else e, ?_, ?_⟩
    · intro i j hij
      by_cases hj : j ≤ k
      · simp [hj, hij.trans hj, ht hij]
      · by_cases hi : i ≤ k
        · simp [hi, hj, (ht hi).trans hte]
        · simp [hi, hj]
    · intro i hi
      by_cases hi' : i ≤ k
      · simpa [hi'] using htk i hi'
      · have heq' : i = k + 1 := by omega
        subst i
        simp only [Nat.not_succ_le_self, ite_false]
        refine ⟨fun z hz => ?_, heq, hind⟩
        rcases he hz with hz | hz
        · exact (htk k le_rfl).1 z hz
        · exact hp _ le_rfl z hz

private theorem sortedFlagBasis [FiniteDimensional ℝ V] (W : ℕ → Submodule ℝ V)
    (k : ℕ) (hdec : Antitone W) (h0 : W 0 = ⊤) (hbot : ∀ i, k < i → W i = ⊥)
    (p : V → Prop) (hspan : ∀ i, Submodule.span ℝ {z | z ∈ W i ∧ p z} = W i) :
    ∃ (e : ℕ) (b : Module.Basis (Fin e) ℝ V) (weight : Fin e → ℕ),
      (∀ i, p (b i)) ∧ Monotone weight ∧
      (∀ i, W i = Submodule.span ℝ (b '' {j | i ≤ weight j})) ∧
      (∀ i, b i ∈ W (weight i)) := by
  classical
  let s (i : ℕ) : Set V := {z | z ∈ W (k - i) ∧ p z}
  have hs i : Submodule.span ℝ (s i) = W (k - i) := hspan (k - i)
  obtain ⟨t, ht, htk⟩ := extendFlagBasis s p (by
    intro i j hij
    change Submodule.span ℝ (s i) ≤ Submodule.span ℝ (s j)
    rw [hs, hs]
    exact hdec (Nat.sub_le_sub_left hij k)) k (fun i _ z hz => hz.2)
  have htspan : Submodule.span ℝ (t k) = ⊤ := by
    rw [(htk k le_rfl).2.1, hs, Nat.sub_self, h0]
  let b₀ : Module.Basis (t k) ℝ V := Module.Basis.mk (htk k le_rfl).2.2 (by
    change ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : t k → V))
    rw [Subtype.range_coe, htspan])
  let : Finite (t k) := Module.Finite.finite_basis b₀
  let : Fintype (t k) := Fintype.ofFinite _
  let e := Fintype.card (t k)
  let π₀ : Fin e ≃ t k := (Fintype.equivFin _).symm
  let b₁ := b₀.reindex π₀.symm
  have hb₁ (j : Fin e) : b₁ j = (π₀ j).val := by simp [b₁, b₀]
  have hsp (i : ℕ) (hi : i ≤ k) :
      W i = Submodule.span ℝ (b₁ '' {j | b₁ j ∈ W i}) := by
    have hki : k - (k - i) = i := by omega
    rw [← hki, ← hs, ← (htk (k - i) (Nat.sub_le _ _)).2.1]
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · intro z hz
      obtain ⟨j, hj⟩ := π₀.surjective ⟨z, ht (Nat.sub_le _ _) hz⟩
      have he : b₁ j = z := (hb₁ j).trans (congrArg Subtype.val hj)
      refine ⟨j, ?_, he⟩
      change b₁ j ∈ Submodule.span ℝ (t (k - i))
      rw [he]
      exact Submodule.subset_span hz
    · rintro z ⟨j,hj,rfl⟩
      exact hj
  let weights (j : Fin e) : Finset ℕ :=
    (Finset.range (k + 1)).filter (fun i => b₁ j ∈ W i)
  let w (j : Fin e) := (weights j).sup id
  have hm (j : Fin e) : w j ∈ weights j := by
    have hmem : (0 : ℕ) ∈ weights j := by simp [weights, h0]
    simpa only [w, Set.image_id, Finset.mem_coe] using
      (Finset.sup_mem_of_nonempty (f := id) ⟨0, hmem⟩)
  have hweight (i : ℕ) (j : Fin e) : i ≤ w j ↔ b₁ j ∈ W i := by
    constructor
    · intro h
      exact hdec h (Finset.mem_filter.mp (hm j)).2
    · intro h
      by_cases hi : i ≤ k
      · exact Finset.le_sup (f := id)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
      · rw [hbot i (by omega), Submodule.mem_bot] at h
        exact (b₁.ne_zero j h).elim
  let π := Tuple.sort w
  let b := b₁.reindex π.symm
  have hb (j : Fin e) : b j = b₁ (π j) := by simp [b]
  let weight := w ∘ π
  refine ⟨e, b, weight, ?_, Tuple.monotone_sort w, ?_, ?_⟩
  · intro j
    rw [hb, hb₁]
    exact (htk k le_rfl).1 _ (π₀ (π j)).property
  · intro i
    by_cases hi : i ≤ k
    · rw [hsp i hi]
      congr 1
      ext z
      constructor
      · rintro ⟨j, hj, rfl⟩
        refine ⟨π.symm j, ?_, by simp [hb]⟩
        change i ≤ w (π (π.symm j))
        rw [π.apply_symm_apply]
        exact (hweight _ _).mpr hj
      · rintro ⟨j,hj,rfl⟩
        exact ⟨π j, (hweight i (π j)).mp hj, (hb j).symm⟩
    · rw [hbot i (by omega), eq_comm, Submodule.span_eq_bot]
      rintro z ⟨j,hj,rfl⟩
      change i ≤ w (π j) at hj
      have hm' := (Finset.mem_range.mp (Finset.mem_filter.mp (hm (π j))).1)
      change w (π j) < k + 1 at hm'
      omega
  · intro j
    rw [hb]
    exact (hweight _ _).mp le_rfl

end Flag

section RationalFlag

variable {N P : NilpotentLieGroup.{u,v}} {r k d : ℕ} {D : DegreeSet r} {L : Filtration N D}

/-- A single height bound suffices for a basis of the first layer whose
ordered vector weights span all total-degree layers. -/
theorem rationalFlagBasis {X : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis X d) {A : ℝ} {C : ℕ}
    (h : ControlledFiltration B A C L) :
    ∃ (e : ℕ) (a : Module.Basis (Fin e) ℝ (firstLayer L)) (w : Fin e → ℕ),
      e ≤ d ∧
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j)
        (InvSizeSpec.Q A C)) ∧ Monotone w ∧
      (∀ n, (totalLayer L n).comap (firstLayer L).toSubmodule.subtype =
        Submodule.span ℝ (a '' {j | n ≤ w j})) ∧
      (∀ i, (a i : N.Algebra) ∈ totalLayer L (w i)) := by
  let S := firstLayer L
  let inc : S →ₗ[ℝ] N.Algebra := S.toSubmodule.subtype
  let W (i : ℕ) := (totalLayer L i).comap inc
  let p (z : S) : Prop := ∀ j, RationalEntryHeightAtMost (B.basis.repr (z : N.Algebra) j)
    (InvSizeSpec.Q A C)
  have htop : W 0 = ⊤ := by
    apply top_unique
    intro z _
    change (z : N.Algebra) ∈ totalLayer L 0
    rw [(totalLayers (L := L)).1]
    exact z.property
  have hbot : ∀ i, D.bound < i → W i = ⊥ := by
    intro i hi
    change (totalLayer L i).comap inc = ⊥
    rw [(totalLayers (L := L)).2.2.1 i hi]
    exact LinearMap.ker_eq_bot.mpr Subtype.val_injective
  have hspan (n : ℕ) : Submodule.span ℝ {z | z ∈ W n ∧ p z} = W n := by
    let F := B.basis.equivFun.toLinearMap
    let G := F.comp inc
    have hi : Function.Injective G := B.basis.equivFun.injective.comp Subtype.val_injective
    have hn : totalLayer L n ≤ totalLayer L 1 := by
      by_cases hn : 1 ≤ n
      · exact (totalLayers (L := L)).2.1 hn
      · have hz : n = 0 := by omega
        rw [hz, (totalLayers (L := L)).1]
    have hmap : (W n).map G = (totalLayer L n).map F := by
      ext z
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨inc y,hy,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨⟨y,hn hy⟩,hy,rfl⟩
    apply Submodule.map_injective_of_injective hi
    rw [hmap, Submodule.map_span]
    obtain ⟨m, q, _, _, hq, _, hqspan⟩ := controlledTotalLayers B h n
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro z ⟨y,hy,rfl⟩
      exact ⟨inc y,hy.1,rfl⟩
    · rw [← hqspan]
      refine Submodule.span_mono ?_
      rintro z ⟨j,rfl⟩
      have hx : (fun i => (q i j : ℝ)) ∈ (W n).map G := by
        rw [hmap, ← hqspan]
        exact Submodule.subset_span ⟨j,rfl⟩
      obtain ⟨y,hy,he⟩ := hx
      refine ⟨y, ⟨hy, fun i => ⟨q i j, ?_, hq i j⟩⟩, he⟩
      exact (congrFun he i).symm
  obtain ⟨e,a,w,ha,hw,hs,hm⟩ :=
    sortedFlagBasis W D.bound
      (fun i j hij => Submodule.comap_mono ((totalLayers (L := L)).2.1 hij))
      htop hbot p hspan
  refine ⟨e,a,w,?_,ha,hw,hs,hm⟩
  have hle : Module.finrank ℝ S ≤ Module.finrank ℝ N.Algebra := Submodule.finrank_le S.toSubmodule
  simpa only [Module.finrank_eq_card_basis a, Module.finrank_eq_card_basis B.basis,
    Fintype.card_fin] using hle

private theorem tailByWeight {e : ℕ} (w : Fin e → ℕ) (hw : Monotone w) (n : ℕ) :
    ∃ j ≤ e, {i : Fin e | n ≤ w i} = {i : Fin e | j ≤ (i : ℕ)} := by
  classical
  let j := ((Finset.univ : Finset (Fin e)).filter fun i => w i < n).card
  refine ⟨j, (Finset.card_filter_le ..).trans_eq (Fintype.card_fin e), ?_⟩
  ext i
  have h := Tuple.lt_card_lt_iff_apply_lt_of_monotone (j := i) (a := n) hw
  change n ≤ w i ↔ j ≤ (i : ℕ)
  change (i : ℕ) < j ↔ w i < n at h
  omega

/-- The sorted flag becomes an adapted flag on the realized first layer.
The positive bracket inclusion gives the strict drop at every basis tail. -/
theorem ordinaryFlag {e : ℕ} (a : Module.Basis (Fin e) ℝ (firstLayer L))
    (w : Fin e → ℕ) (hw : Monotone w)
    (ha : ∀ n, (totalLayer L n).comap (firstLayer L).toSubmodule.subtype =
      Submodule.span ℝ (a '' {j | n ≤ w j}))
    (l : P.Algebra ≃ₗ⁅ℝ⁆ firstLayer L)
    (F : FilteredLieGroup P D.bound)
    (hF : ∀ i z, z ∈ F.lieLayer i ↔ (l z : N.Algebra) ∈ totalLayer L i) :
    GridsSpec.IsAdaptedFlag F (a.map l.symm.toLinearEquiv) := by
  let b := a.map l.symm.toLinearEquiv
  let W (n : ℕ) := (ordinaryLieFiltration l).layer n |>.toSubmodule
  have hW (n : ℕ) : W n = Submodule.span ℝ (b '' {j | n ≤ w j}) := by
    have heq : W n = ((totalLayer L n).comap (firstLayer L).toSubmodule.subtype).map
      l.symm.toLinearEquiv.toLinearMap := by
      ext z
      change (l z : N.Algebra) ∈ totalLayer L n ↔
        z ∈ ((totalLayer L n).comap (firstLayer L).toSubmodule.subtype).map
          l.symm.toLinearEquiv.toLinearMap
      constructor
      · intro hz
        exact ⟨l z,hz,l.symm_apply_apply z⟩
      · rintro ⟨y,hy,rfl⟩
        change (l (l.symm y) : N.Algebra) ∈ totalLayer L n
        rwa [l.apply_symm_apply]
    rw [heq, ha, Submodule.map_span, Set.image_image]
    rfl
  refine ⟨?_, ?_⟩
  · intro j x y hy
    by_cases hj : j < e
    · let i : Fin e := ⟨j,hj⟩
      have hy' : y ∈ W (w i) := by
        rw [hW]
        exact Submodule.span_mono (Set.image_mono fun n hn => hw (show i ≤ n from hn)) hy
      have hx' : x ∈ (ordinaryLieFiltration l).layer 1 := by
        rw [(ordinaryLieFiltration l).layer_one]
        simp
      have hbr : ⁅x,y⁆ ∈ W (1 + w i) :=
        (ordinaryLieFiltration l).bracket_mem 1 (w i) hx' hy'
      rw [hW] at hbr
      exact Submodule.span_mono (Set.image_mono fun n hn => by
        change j + 1 ≤ (n : ℕ)
        by_contra! hh
        have hle := hw (show n ≤ i from Nat.le_of_lt_succ hh)
        change 1 + w i ≤ w n at hn
        omega) hbr
    · have htail : basisTail (fun i => b i) j = ⊥ := by
        unfold basisTail
        rw [Submodule.span_eq_bot]
        rintro z ⟨i,hi,rfl⟩
        have := i.isLt
        change j ≤ (i : ℕ) at hi
        omega
      rw [htail, Submodule.mem_bot] at hy
      rw [hy, lie_zero]
      exact Submodule.zero_mem _
  · intro n
    obtain ⟨j,hj,hw'⟩ := tailByWeight w hw n
    refine ⟨j,hj,?_⟩
    ext z
    rw [hF]
    change z ∈ W n ↔ z ∈ basisTail (fun i => b i) j
    rw [hW, hw']
    rfl

end RationalFlag

section Observable

variable {E : Type*} [NormedAddCommGroup E]
variable {P : NilpotentLieGroup.{u,v}} {k d : ℕ} {Y : FilteredNilmanifold P k}

private theorem nonneg_chainCost (B : AdaptedIntegralBasis Y d) (x y : P.G)
    (v : List P.G) : 0 ≤ B.chainCost x v y := by
  induction v generalizing x with
  | nil => exact le_min (norm_nonneg _) (norm_nonneg _)
  | cons z v ih => exact add_nonneg (le_min (norm_nonneg _) (norm_nonneg _)) (ih z)

private theorem chainDistance_le_step (B : AdaptedIntegralBasis Y d) (x y : P.G) :
    B.chainDistance x y ≤ B.stepCost x y :=
  ciInf_le (by
    refine ⟨0, ?_⟩
    rintro _ ⟨v,rfl⟩
    exact nonneg_chainCost B x y v) []

private theorem quotientDistance_le_chain (B : AdaptedIntegralBasis Y d) (x y : P.G) :
    B.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y) ≤ B.chainDistance x y := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨g,h,_,_,rfl⟩
    exact le_ciInf (nonneg_chainCost B g h)
  · exact ⟨x,y,rfl,rfl,rfl⟩

private theorem norm_sub_triangle (x y z : E) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  rw [← sub_add_sub_cancel x y z]
  exact norm_add_le _ _

/-- Small radial moves suffice for the intrinsic Lipschitz bound. Arbitrary
ordered coordinate steps can be subdivided along each of their generators. -/
theorem observableLipschitzFromRadial (B : AdaptedIntegralBasis Y d) (F : Y.Quotient → E)
    (ε K : ℝ) (hε : 0 < ε) (hK : 0 ≤ K)
    (h : ∀ (i : Fin d) (t : ℝ), |t| ≤ ε → ∀ x : P.G,
      ‖F (QuotientGroup.mk (P.exp (t • B.basis i) * x)) - F (QuotientGroup.mk x)‖ ≤ K * |t|) :
    ∀ x y, ‖F x - F y‖ ≤ (d : ℝ) * K * B.quotientDistance x y := by
  let O (x : P.G) := F (QuotientGroup.mk x)
  have hlarge (i : Fin d) (t : ℝ) (x : P.G) :
      ‖O (P.exp (t • B.basis i) * x) - O x‖ ≤ K * |t| := by
    obtain ⟨n, hn⟩ := exists_nat_gt (|t| / ε)
    have hn' : 0 < (n : ℝ) := (div_nonneg (abs_nonneg _) hε.le).trans_lt hn
    let a := P.exp ((t / n) • B.basis i)
    have ht : |t / (n : ℝ)| ≤ ε := by
      rw [abs_div, abs_of_pos hn']
      exact (div_le_iff₀ hn').mpr (by nlinarith [(div_lt_iff₀ hε).mp hn])
    have hpow (m : ℕ) : ‖O (a ^ m * x) - O x‖ ≤ (m : ℝ) * (K * |t / (n : ℝ)|) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_assoc, Nat.cast_succ, add_mul, one_mul]
        exact (norm_sub_triangle _ (O (a ^ m * x)) _).trans
          ((add_le_add (h i _ ht _) ih).trans_eq (add_comm _ _))
    have he := Bch.integerPower P a (n : ℤ)
    unfold NilpotentLieGroup.realPower at he
    change P.exp (((n : ℤ) : ℝ) • P.log (P.exp ((t / n) • B.basis i))) = _
      at he
    rw [(Bch.diffeomorphism P).1, Int.cast_natCast, zpow_natCast, smul_smul,
      show (n : ℝ) * (t / n) = t by field_simp] at he
    rw [he]
    convert hpow n using 1
    rw [abs_div, abs_of_pos hn']
    field_simp
  have hprod (q : Fin d → ℝ) (l : List (Fin d)) (x : P.G) :
      ‖O ((l.map (fun i => P.exp (q i • B.basis i))).prod * x) - O x‖ ≤
        (l.length : ℝ) * K * ‖q‖ := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, mul_assoc, List.length_cons, Nat.cast_succ]
      have hi := mul_le_mul_of_nonneg_left
        (show |q i| ≤ ‖q‖ from Real.norm_eq_abs (q i) ▸ norm_le_pi_norm q i) hK
      exact (norm_sub_triangle _ _ _).trans
        ((add_le_add ((hlarge i (q i) _).trans hi) ih).trans_eq (by ring))
  have hun (x y : P.G) :
      ‖O x - O y‖ ≤ (d : ℝ) * K * ‖B.orderedChart (x * y⁻¹)‖ := by
    let q := B.orderedChart (x * y⁻¹)
    have hp : orderedExponential (fun i => B.basis i) q = x * y⁻¹ :=
      B.orderedChart.symm_apply_apply _
    have h := hprod q (List.ofFn id) y
    rw [List.map_ofFn, List.length_ofFn] at h
    change ‖O (orderedExponential (fun i => B.basis i) q * y) - O y‖ ≤ _ at h
    simpa only [hp, inv_mul_cancel_right] using h
  let K' := (d : ℝ) * K
  have hk' : 0 ≤ K' := mul_nonneg (Nat.cast_nonneg _) hK
  have hstep (x y : P.G) : ‖O x - O y‖ ≤ K' * B.stepCost x y := by
    unfold AdaptedIntegralBasis.stepCost
    rw [mul_min_of_nonneg _ _ hk']
    refine le_min (hun x y) ?_
    rw [norm_sub_rev]
    exact hun y x
  have hcost (x y : P.G) (v : List P.G) : ‖O x - O y‖ ≤ K' * B.chainCost x v y := by
    induction v generalizing x with
    | nil => exact hstep x y
    | cons z v ih =>
      rw [AdaptedIntegralBasis.chainCost, mul_add]
      exact (norm_sub_triangle _ (O z) _).trans (add_le_add (hstep x z) (ih z))
  have hchain (x y : P.G) : ‖O x - O y‖ ≤ K' * B.chainDistance x y := by
    rcases hk'.eq_or_lt with hzero | hpos
    · rw [← hzero]
      simpa [← hzero] using hstep x y
    · rw [mul_comm K', ← div_le_iff₀ hpos]
      exact le_ciInf fun v => (div_le_iff₀ hpos).mpr (by
        rw [mul_comm]
        exact hcost x y v)
  intro x y
  rcases hk'.eq_or_lt with hzero | hpos
  · obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective y
    simpa [K', ← hzero] using hchain g h
  · change ‖F x - F y‖ ≤ K' * B.quotientDistance x y
    rw [mul_comm, ← div_le_iff₀ hpos]
    apply le_csInf
    · obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨_,g,h,rfl,rfl,rfl⟩
    · rintro _ ⟨g,h,rfl,rfl,rfl⟩
      exact (div_le_iff₀ hpos).mpr (by rw [mul_comm]; exact hchain g h)

end Observable

section Lattice

open RationalOpsSpec

variable {N P : NilpotentLieGroup.{u,v}} {r d e : ℕ} {D : DegreeSet r} {L : Filtration N D}

private theorem rationalLeftInverse (b : Module.Basis (Fin d) ℝ N.Algebra)
    (c : Module.Basis (Fin e) ℝ P.Algebra) (j : P.Algebra →ₗ[ℝ] N.Algebra)
    (hj : Function.Injective j) (M : ℕ) (hM : 1 ≤ M)
    (h : ∀ i l, RationalEntryHeightAtMost (b.repr (j (c i)) l) M) :
    ∃ p : N.Algebra →ₗ[ℝ] P.Algebra, Function.LeftInverse p j ∧
      ∀ i l, RationalEntryHeightAtMost (c.repr (p (b i)) l) (inverseBound e M) := by
  classical
  choose q hq hh using h
  let A : Matrix (Fin d) (Fin e) ℚ := fun l i => q i l
  have hA : MatrixBounded M A := fun l i => by exact_mod_cast hh i l
  obtain ⟨S,hS,hAS,_⟩ := RationalOps.section A M hM hA
  let cast := Rat.castHom ℝ
  let RA := A.map cast
  let RS := S.map cast
  have hRAS : RA * RS * RA = RA := by
    simpa only [Matrix.map_mul] using congrArg (fun a : Matrix (Fin d) (Fin e) ℚ => a.map cast) hAS
  have hRA : RA = LinearMap.toMatrix c b j := by
    ext l i
    rw [LinearMap.toMatrix_apply]
    exact hq i l
  let p := Matrix.toLin b c RS
  refine ⟨p, ?_, ?_⟩
  · have he : j.comp (p.comp j) = j := by
      apply (LinearMap.toMatrix c b).injective
      rw [LinearMap.toMatrix_comp c c b, LinearMap.toMatrix_comp c b c, ← hRA]
      change RA * (LinearMap.toMatrix b c (Matrix.toLin b c RS) * RA) = RA
      rw [LinearMap.toMatrix_toLin, ← Matrix.mul_assoc, hRAS]
    intro z
    exact hj (LinearMap.congr_fun he z)
  · intro i l
    refine ⟨S l i, ?_, ?_⟩
    · have he := congrArg (fun A : Matrix (Fin e) (Fin d) ℝ => A l i)
        (LinearMap.toMatrix_toLin b c RS)
      rw [LinearMap.toMatrix_apply] at he
      exact he.symm
    · have h := hS l i
      rw [Fintype.card_fin] at h
      exact_mod_cast h

private theorem rationalComposedCoordinates {I : Type} [Fintype I]
    {N' : NilpotentLieGroup.{u,v}} {d' : ℕ}
    (a : Module.Basis I ℝ P.Algebra)
    (b : Module.Basis (Fin d') ℝ N'.Algebra)
    (j : P.Algebra →ₗ[ℝ] N'.Algebra) (z : P.Algebra) (M H : ℕ)
    (hM : 1 ≤ M) (hH : 1 ≤ H)
    (hj : ∀ i l, RationalEntryHeightAtMost (b.repr (j (a i)) l) M)
    (hz : ∀ i, RationalEntryHeightAtMost (a.repr z i) H) :
    ∀ l, RationalEntryHeightAtMost (b.repr (j z) l) (sumBound (Fintype.card I) (M * H)) := by
  classical
  choose q hq hqB using hj
  choose qz hqz hqzB using hz
  intro l
  refine ⟨∑ i, q i l * qz i, ?_, ?_⟩
  · have he := congrArg (fun z : Fin d' →₀ ℝ => z l)
      (show (b.repr.toLinearMap.comp j) (∑ i, a.repr z i • a i) =
        b.repr (j z) by rw [a.sum_repr]; rfl)
    simp only [LinearMap.comp_apply, map_sum, map_smul, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul] at he
    change (∑ i, a.repr z i * b.repr (j (a i)) l) = _ at he
    push_cast
    simpa only [hq, hqz, mul_comm] using he
  · have hh (i : I) : height (q i l * qz i) ≤ M * H :=
      (RationalOps.arithmetic _ _).1.trans (Nat.mul_le_mul
        (by exact_mod_cast hqB i l) (by exact_mod_cast hqzB i))
    exact_mod_cast ((RationalOps.sumProduct (fun i => q i l * qz i) _ (Nat.mul_pos hM hH) hh).1)

private theorem budget_ge_height (d M C : ℕ) (_hM : 1 ≤ M) :
    M ≤ iteratedBudget d M C := by
  unfold iteratedBudget
  calc
    M ≤ (d + 2) * M := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ ((d + 2) * M) ^ ((d + 2) ^ (3 * C)) :=
      Nat.le_self_pow (by positivity) _

private theorem embedding_mem_lattice {k j : ℕ} {X : FilteredNilmanifold N k}
    {Y : FilteredNilmanifold P j} {H : Subgroup N.G} (f : P.G ≃* H)
    (hf : Y.lattice.map f.toMonoidHom = X.lattice.subgroupOf H) (g : P.G) :
    g ∈ Y.lattice ↔ (f g : N.G) ∈ X.lattice := by
  change g ∈ Y.lattice ↔ f g ∈ X.lattice.subgroupOf H
  rw [← hf]
  exact ⟨fun h => Subgroup.mem_map.mpr ⟨_,h,rfl⟩, fun h => by
    obtain ⟨x,hx,he⟩ := Subgroup.mem_map.mp h
    exact f.injective he ▸ hx⟩

private def subgroupInputHeight (d e M C : ℕ) : ℕ :=
  max (GridsSpec.budget d M C)
    (iteratedBudget d (max M (inverseBound e M)) 11)

private theorem realizeTotalFiltration
    (hsub : GridsSpec.subgroupGridsStatement.{u,v})
    (hbase : GridsSpec.adaptedBasisFromGridsStatement.{u,v})
    (s k K : ℕ) : ∃ C₁ C₂ : ℕ,
    ∀ {N : NilpotentLieGroup.{u,v}} {r d e : ℕ} {D : DegreeSet r}
      (X : FilteredNilmanifold N k) (B : AdaptedIntegralBasis X d)
      (L : Filtration N D) (M : ℕ) (a : Module.Basis (Fin e) ℝ (firstLayer L)) (w : Fin e → ℕ),
      D.bound ≤ K → N.lowerCentral (s + 1) = ⊥ → 1 ≤ M →
      ChartSpec.RationalBasis B.basis M →
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) M) →
      Monotone w →
      (∀ n, (totalLayer L n).comap (firstLayer L).toSubmodule.subtype =
        Submodule.span ℝ (a '' {j | n ≤ w j})) →
      let J := GridsSpec.budget e (subgroupInputHeight d e M C₁) C₂
      ∃ (H : Subgroup N.G) (P : NilpotentLieGroup.{u,v})
        (Y : FilteredNilmanifold P D.bound) (B' : AdaptedIntegralBasis Y e)
        (f : P.G ≃* H) (l : P.Algebra ≃ₗ⁅ℝ⁆ firstLayer L),
        (H : Set N.G) = N.exp '' (firstLayer L : Set N.Algebra) ∧
        Continuous f ∧ Continuous f.symm ∧ P.lowerCentral (s + 1) = ⊥ ∧
        (∀ z, (f (P.exp z) : N.G) = N.exp (l z : N.Algebra)) ∧
        Y.lattice.map f.toMonoidHom = X.lattice.subgroupOf H ∧
        (∀ i z, z ∈ Y.lieLayer i ↔ (l z : N.Algebra) ∈ totalLayer L i) ∧
        ChartSpec.RationalBasis B'.basis J ∧
        ∀ i j, RationalEntryHeightAtMost (B.basis.repr (l (B'.basis i) : N.Algebra) j)
          (sumBound e (M * J)) := by
  classical
  obtain ⟨C₁,hC₁⟩ := hsub s k
  choose C hC using fun i => hbase s i
  let C₂ := (Finset.range (K + 1)).sup C
  refine ⟨C₁,C₂,?_⟩
  intro N r d e D X B L M a w hK hs hM hB ha hw hflag
  dsimp only
  obtain ⟨H,hH,_,_,hgrid,P,Y₀,f,l,_,hf,hf',hs',hex,hΓ,_,_,_⟩ :=
    hC₁ N d M X B (firstLayer L) e a hs hM hB ha
  obtain ⟨inner,outer,hip,hop,hi,ho,hinner,houter⟩ := hgrid
  let b := a.map l.symm.toLinearEquiv
  let inc : P.Algebra →ₗ[ℝ] N.Algebra :=
    (firstLayer L).toSubmodule.subtype.comp l.toLinearEquiv.toLinearMap
  have hinc : Function.Injective inc := Subtype.val_injective.comp l.injective
  have hib i j : RationalEntryHeightAtMost (B.basis.repr (inc (b i)) j) M := by
    change RationalEntryHeightAtMost
      (B.basis.repr (l (l.symm (a i)) : N.Algebra) j) M
    rw [l.apply_symm_apply]
    exact ha i j
  obtain ⟨p,hp,hpb⟩ := rationalLeftInverse B.basis b inc hinc M hM hib
  let R₀ := max M (inverseBound e M)
  have hR₀ : 1 ≤ R₀ := hM.trans (le_max_left ..)
  let R := subgroupInputHeight d e M C₁
  have hR : 1 ≤ R := hR₀.trans
    ((budget_ge_height d R₀ 11 hR₀).trans (le_max_right ..))
  have hb : ChartSpec.RationalBasis b R := by
    have hb' := Chart.transport N P d e R₀ B.basis b inc p hR₀
      (fun i j t => ⟨_, (hB i j t).choose_spec.1, (hB i j t).choose_spec.2.trans
        (Nat.cast_le.mpr (le_max_left ..))⟩)
      (fun i j => ⟨_, (hib i j).choose_spec.1, (hib i j).choose_spec.2.trans
        (Nat.cast_le.mpr (le_max_left ..))⟩)
      (fun i j => ⟨_, (hpb i j).choose_spec.1, (hpb i j).choose_spec.2.trans
        (Nat.cast_le.mpr (le_max_right ..))⟩) (by
        intro x y
        rw [← hp ⁅x,y⁆]
        congr 1
        exact ((firstLayer L).incl.comp l.toLieHom).map_lie x y |>.symm)
    intro i j t
    obtain ⟨v,hv,hv'⟩ := hb' i j t
    exact ⟨v,hv,hv'.trans (Nat.cast_le.mpr (le_max_right ..))⟩
  have hgrid_eq (x : Fin e → ℝ) :
      GridsSpec.expCoords b x ∈ Y₀.lattice ↔
        N.exp (a.equivFun.symm x : N.Algebra) ∈ X.lattice := by
    rw [embedding_mem_lattice f hΓ]
    unfold GridsSpec.expCoords
    rw [hex]
    have he : l (b.equivFun.symm x) = a.equivFun.symm x := by
      rw [a.equivFun_symm_apply, b.equivFun_symm_apply, ← LieEquiv.coe_toLinearEquiv, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
      change x i • l (l.symm (a i)) = x i • a i
      rw [l.apply_symm_apply]
    rw [he]
  have hgr : GridsSpec.HasLogarithmicGrids b Y₀.lattice outer inner := by
    refine ⟨hop, hip, ?_, ?_⟩
    · intro z
      let x : Fin e → ℝ := fun i => (inner : ℝ) * (z i : ℝ)
      change P.exp (ChartSpec.fromCoords b x) ∈ Y₀.lattice
      rw [ChartSpec.fromCoords, ← b.equivFun_symm_apply]
      exact (hgrid_eq x).mpr (hinner x ⟨z, rfl⟩)
    · intro g hg
      let x := ChartSpec.logCoords b g
      have hx : GridsSpec.expCoords b x = g := by
        unfold GridsSpec.expCoords
        change P.exp (b.equivFun.symm (b.equivFun (P.log g))) = g
        rw [LinearEquiv.symm_apply_apply]
        exact (Bch.diffeomorphism P).2.1 g
      have hden := houter x ((hgrid_eq x).mp (hx.symm ▸ hg))
      choose z hz using hden
      refine ⟨z, fun i => (eq_div_iff ?_).mpr ?_⟩
      · exact_mod_cast hop.ne'
      · rw [mul_comm]
        exact hz i
  obtain ⟨F,hF⟩ := Bch.exponentiateFiltration P D.bound (ordinaryLieFiltration l)
  have hlie (i : ℕ) (z : P.Algebra) :
      z ∈ F.lieLayer i ↔ (l z : N.Algebra) ∈ totalLayer L i := by
    rw [(hF i).2]
    rfl
  have hbflag := ordinaryFlag a w hw hflag l F hlie
  obtain ⟨Y,B',hY,hYlayer,_,hchange,hBr⟩ :=
    hC D.bound P e R F Y₀.lattice b hs' hR hb hbflag
      inner outer (hi.trans (le_max_left ..)) (ho.trans (le_max_left ..)) hgr
  have hCC : C D.bound ≤ C₂ :=
    Finset.le_sup (f := C) (Finset.mem_range.mpr (by omega))
  have hJJ : GridsSpec.budget e R (C D.bound) ≤ GridsSpec.budget e R C₂ := by
    unfold GridsSpec.budget iteratedBudget
    gcongr
  let J := GridsSpec.budget e R C₂
  have hJ : 1 ≤ J := hR.trans (budget_ge_height e R C₂ hR)
  refine ⟨H,P,Y,B',f,l,hH,hf,hf',hs',hex,hY ▸ hΓ,?_,?_,?_⟩
  · intro i z
    change P.exp z ∈ Y.layer i ↔ _
    rw [hYlayer]
    exact hlie i z
  · intro i j t
    obtain ⟨v,hv,hv'⟩ := hBr i j t
    exact ⟨v,hv,hv'.trans (Nat.cast_le.mpr hJJ)⟩
  · intro i j
    have hh := rationalComposedCoordinates b B.basis inc (B'.basis i) M J hM hJ hib (by
      intro t
      obtain ⟨q,hq,hq'⟩ := hchange.1 i t
      exact ⟨q,hq,hq'.trans (Nat.cast_le.mpr hJJ)⟩) j
    change RationalEntryHeightAtMost (B.basis.repr (inc (B'.basis i)) j) (sumBound e (M * J))
    simpa only [Fintype.card_fin] using hh

end Lattice

section ChartEstimates

open RationalOpsSpec
open private log_exp_inverse from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart

private theorem boundedMap_bounds {I : Type} [Fintype I] {d M D C : ℕ}
    {F : (I → ℝ) → Fin d → ℝ} (h : ChartSpec.BoundedMap d M D C F) :
    (∀ x, ‖x‖ ≤ (M : ℝ) → ‖F x‖ ≤ (iteratedBudget d M C : ℝ)) ∧
    ∀ x y, ‖x‖ ≤ (M : ℝ) → ‖y‖ ≤ (M : ℝ) →
      ‖F x - F y‖ ≤ (iteratedBudget d M C : ℝ) * ‖x - y‖ := by
  obtain ⟨_,_,_,_,_,hD⟩ := h
  refine ⟨fun x hx => (hD x hx).1, ?_⟩
  intro x y hx hy
  let S : Set (I → ℝ) := Metric.closedBall 0 (M : ℝ)
  have hmem (z : I → ℝ) : z ∈ S ↔ ‖z‖ ≤ (M : ℝ) := by
    change dist z 0 ≤ (M : ℝ) ↔ _
    rw [dist_zero_right]
  have hl (z : I → ℝ) (hz : z ∈ S) :
      DifferentiableAt ℝ F z ∧ ‖fderiv ℝ F z‖ ≤ (iteratedBudget d M C : ℝ) := by
    obtain ⟨L, hd, hn⟩ := (hD z ((hmem z).mp hz)).2
    exact ⟨hd.differentiableAt, hd.fderiv ▸ hn⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz => (hl z hz).1) (fun z hz => (hl z hz).2)
    (convex_closedBall _ _) ((hmem y).mpr hy) ((hmem x).mpr hx)

private def coordPair {d : ℕ} (x y : Fin d → ℝ) : Fin 2 × Fin d → ℝ :=
  fun p => if p.1 = 0 then x p.2 else y p.2

private theorem coordPair_norm {d : ℕ} (x y : Fin d → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) : ‖coordPair x y‖ ≤ M := by
  rw [pi_norm_le_iff_of_nonneg hM]
  intro ⟨i,j⟩
  unfold coordPair
  split
  · exact (norm_le_pi_norm x j).trans hx
  · exact (norm_le_pi_norm y j).trans hy

private theorem coordPair_sub_first {d : ℕ} (x x' y : Fin d → ℝ) :
    ‖coordPair x y - coordPair x' y‖ ≤ ‖x - x'‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro ⟨i,j⟩
  change ‖(if i = 0 then x j else y j) - (if i = 0 then x' j else y j)‖ ≤ _
  by_cases h : i = 0
  · simpa only [h, ite_true, Pi.sub_apply] using norm_le_pi_norm (x-x') j
  · simpa only [h, ite_false, sub_self, norm_zero] using norm_nonneg (x-x')

private theorem coordPair_sub_second {d : ℕ} (x y y' : Fin d → ℝ) :
    ‖coordPair x y - coordPair x y'‖ ≤ ‖y - y'‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro ⟨i,j⟩
  change ‖(if i = 0 then x j else y j) - (if i = 0 then x j else y' j)‖ ≤ _
  by_cases h : i = 0
  · simpa only [h, ite_true, sub_self, norm_zero] using norm_nonneg (y-y')
  · simpa only [h, ite_false, Pi.sub_apply] using norm_le_pi_norm (y-y') j

private theorem logCoords_one {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) : ChartSpec.logCoords b 1 = 0 := by
  have h := (Bch.diffeomorphism N).1 (0 : N.Algebra)
  rw [(ExpDerivative.exponential N).1.1] at h
  change (fun i => b.repr (N.log 1) i) = 0
  rw [h]
  funext i
  simp

private theorem logCoords_inverse {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (a : N.G) :
    ChartSpec.logCoords b a⁻¹ = -ChartSpec.logCoords b a := by
  have hl := log_exp_inverse Bch.diffeomorphism Bch.integerPower a
  ext i
  simp [ChartSpec.logCoords, hl]

private theorem exp_fromLogCoords {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (a : N.G) :
    N.exp (ChartSpec.fromCoords b (ChartSpec.logCoords b a)) = a := by
  unfold ChartSpec.fromCoords ChartSpec.logCoords
  rw [b.sum_repr, (Bch.diffeomorphism N).2.1]

private theorem controlledConjugationStep (s k : ℕ) : ∃ C₁ C₂ : ℕ,
    ∀ {N : NilpotentLieGroup.{u,v}} {d : ℕ} {X : FilteredNilmanifold N k}
      (B : AdaptedIntegralBasis X d) (M : ℕ) (a g : N.G),
      N.lowerCentral (s + 1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
      ‖ChartSpec.logCoords B.basis a‖ ≤ (M : ℝ) →
      ‖ChartSpec.logCoords B.basis g‖ ≤ 1 →
      let H₁ := iteratedBudget d M C₁
      let H₂ := iteratedBudget d H₁ C₁
      let H₃ := iteratedBudget d H₂ C₂
      ‖B.orderedChart (a * g * a⁻¹)‖ ≤ (H₁ : ℝ) * H₂ * H₃ * ‖ChartSpec.logCoords B.basis g‖ := by
  obtain ⟨D₁,C₁,h₁⟩ := Chart.multiplication.{u,v} s
  obtain ⟨D₂,C₂,h₂⟩ := Chart.coordinateChanges.{u,v} s k
  refine ⟨C₁,C₂,?_⟩
  intro N d X B M a g hs hM hB ha hg
  let H₁ := iteratedBudget d M C₁
  let H₂ := iteratedBudget d H₁ C₁
  let H₃ := iteratedBudget d H₂ C₂
  have hMH : M ≤ H₁ := budget_ge_height _ _ _ hM
  have hH₁ : 1 ≤ H₁ := hM.trans hMH
  have hH12 : H₁ ≤ H₂ := budget_ge_height _ _ _ hH₁
  have hH₂ : 1 ≤ H₂ := hH₁.trans hH12
  let log := ChartSpec.logCoords B.basis
  let mul (p : Fin 2 × Fin d → ℝ) :=
    log (N.exp (ChartSpec.fromCoords B.basis (fun i => p (0,i))) *
      N.exp (ChartSpec.fromCoords B.basis (fun i => p (1,i))))
  have hmul (x y : N.G) : mul (coordPair (log x) (log y)) = log (x * y) := by
    unfold mul
    simp only [coordPair, ite_eq_left, show (1 : Fin 2) ≠ 0 by decide, ite_eq_right, not_false_eq_true]
    rw [exp_fromLogCoords, exp_fromLogCoords]
  have hMono (Q : ℕ) (hQ : M ≤ Q) : ChartSpec.RationalBasis B.basis Q := by
    intro i j t
    obtain ⟨q,hq,hq'⟩ := hB i j t
    exact ⟨q,hq,hq'.trans (Nat.cast_le.mpr hQ)⟩
  have hpair₁ (y : N.G) (hy : ‖log y‖ ≤ (M : ℝ)) :
      ‖coordPair (log a) (log y)‖ ≤ (M : ℝ) :=
    coordPair_norm _ _ _ (Nat.cast_nonneg _) ha hy
  have hzero : log 1 = 0 := logCoords_one B.basis
  have hpair_g := hpair₁ g (hg.trans (by exact_mod_cast hM))
  have hpair_one := hpair₁ 1 (by rw [hzero,norm_zero]; positivity)
  have hMul₁ : ChartSpec.BoundedMap d M D₁ C₁ mul := (h₁ N d M B.basis hs hM hB).1
  have hMul₂ : ChartSpec.BoundedMap d H₁ D₁ C₁ mul := (h₁ N d H₁ B.basis hs hH₁ (hMono _ hMH)).1
  obtain ⟨hb₁,hl₁⟩ := boundedMap_bounds hMul₁
  obtain ⟨hb₂,hl₂⟩ := boundedMap_bounds hMul₂
  have hag : ‖log (a * g)‖ ≤ (H₁ : ℝ) := hmul a g ▸ hb₁ _ hpair_g
  have hainv : ‖log a⁻¹‖ ≤ (H₁ : ℝ) := by
    rw [show log a⁻¹ = -log a from logCoords_inverse _ _, norm_neg]
    exact ha.trans (Nat.cast_le.mpr hMH)
  have hstep : ‖log (a * g) - log a‖ ≤ (H₁ : ℝ) * ‖log g‖ := by
    have h := hl₁ _ _ hpair_g hpair_one
    rw [hmul, hmul, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by
      simpa only [hzero, sub_zero] using coordPair_sub_second (log a) (log g) (log 1))
      (Nat.cast_nonneg _))
  have hpair_ag := coordPair_norm _ _ _ (Nat.cast_nonneg H₁) hag hainv
  have hpair_a := coordPair_norm _ _ _ (Nat.cast_nonneg H₁) (ha.trans (Nat.cast_le.mpr hMH)) hainv
  have hconj : ‖log (a * g * a⁻¹)‖ ≤ (H₂ : ℝ) := hmul (a*g) a⁻¹ ▸ hb₂ _ hpair_ag
  have hconj_lip : ‖log (a * g * a⁻¹)‖ ≤ (H₂ : ℝ) * ((H₁ : ℝ) * ‖log g‖) := by
    have h := hl₂ _ _ hpair_ag hpair_a
    rw [hmul, hmul, mul_inv_cancel, hzero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((coordPair_sub_first (log (a*g)) (log a) (log a⁻¹)).trans hstep) (Nat.cast_nonneg _))
  have htail : ChartSpec.RespectsFiltration B.basis X.toFilteredLieGroup :=
    fun i => ⟨_, (B.adapted_tail i).choose_spec.2⟩
  obtain ⟨ord, hleft, _, _, hord, _, hz⟩ :=
    h₂ N d H₂ X.toFilteredLieGroup B.basis hs hH₂ (hMono _ (hMH.trans hH12)) htail
  have hident (u : N.G) : ord (log u) = B.orderedChart u := by
    conv_lhs => rw [← B.orderedChart.symm_apply_apply u]
    exact hleft _
  have hr := (boundedMap_bounds hord).2 (log (a * g * a⁻¹)) 0 hconj (by simp)
  simp only [hz, hident, sub_zero] at hr
  change ‖B.orderedChart (a * g * a⁻¹)‖ ≤ (H₁ : ℝ) * H₂ * H₃ * ‖log g‖
  exact hr.trans ((mul_le_mul_of_nonneg_left hconj_lip (Nat.cast_nonneg H₃)).trans_eq (by ring))

end ChartEstimates

open private rational_norm_le_height from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart

private theorem controlledTranslatedObservable.{a,b,c}
    (s k : ℕ) : ∃ C₁ C₂ : ℕ,
    ∀ {N P : NilpotentLieGroup.{a,b}} {j d e : ℕ}
      {X : FilteredNilmanifold N k} {Y : FilteredNilmanifold P j}
      {H : Subgroup N.G} (B : AdaptedIntegralBasis X d) (B' : AdaptedIntegralBasis Y e)
      (f : P.G ≃* H) (fLie : P.Algebra →ₗ[ℝ] N.Algebra)
      (a₀ : N.G) (M T : ℕ)
      (hf : Y.lattice.map f.toMonoidHom ≤ X.lattice.subgroupOf H)
      {E : Type c} [NormedAddCommGroup E] (F : X.Quotient → E) (l : ℝ),
      0 ≤ l → (∀ x y, ‖F x - F y‖ ≤ l * B.quotientDistance x y) →
      N.lowerCentral (s + 1) = ⊥ → 1 ≤ M → 1 ≤ T → ChartSpec.RationalBasis B.basis M →
      ‖ChartSpec.logCoords B.basis a₀‖ ≤ (M : ℝ) →
      (∀ z, (f (P.exp z) : N.G) = N.exp (fLie z)) →
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (fLie (B'.basis i)) j) T) →
      let Q₁ := RationalOpsSpec.iteratedBudget d M C₁
      let Q₂ := RationalOpsSpec.iteratedBudget d Q₁ C₁
      let Q₃ := RationalOpsSpec.iteratedBudget d Q₂ C₂
      let l' := (e : ℝ) * (l * ((Q₁ : ℝ) * Q₂ * Q₃ * T))
      ∀ x y, ‖F (translatedQuotientMap f a₀ hf x) -
        F (translatedQuotientMap f a₀ hf y)‖ ≤ l' * B'.quotientDistance x y := by
  obtain ⟨C₁,C₂,hC⟩ := controlledConjugationStep.{a,b} s k
  refine ⟨C₁,C₂,?_⟩
  intro N P j d e X Y H B B' f fLie a₀ M T hf E _ F l hl hF hs hM hT hB ha hex hb
  let Q₁ := RationalOpsSpec.iteratedBudget d M C₁
  let Q₂ := RationalOpsSpec.iteratedBudget d Q₁ C₁
  let Q₃ := RationalOpsSpec.iteratedBudget d Q₂ C₂
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (Nat.zero_lt_of_lt hT)
  let K := l * ((Q₁ : ℝ) * Q₂ * Q₃ * T)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let G (x : Y.Quotient) := F (translatedQuotientMap f a₀ hf x)
  refine observableLipschitzFromRadial B' G (1 / T) K (by positivity) hK ?_
  intro i t ht x
  let g := (f (P.exp (t • B'.basis i)) : N.G)
  have hi : ‖ChartSpec.logCoords B.basis g‖ ≤ |t| * (T : ℝ) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    obtain ⟨q,hq,hq'⟩ := hb i j
    have he : ChartSpec.logCoords B.basis g j = t * (q : ℝ) := by
      change B.basis.repr (N.log g) j = _
      dsimp only [g]
      rw [hex, (Bch.diffeomorphism N).1, map_smul, map_smul, Finsupp.smul_apply, ← hq, smul_eq_mul]
    rw [he, norm_mul, Real.norm_eq_abs t]
    exact mul_le_mul_of_nonneg_left ((rational_norm_le_height q).trans hq') (abs_nonneg _)
  have hg : ‖ChartSpec.logCoords B.basis g‖ ≤ 1 :=
    hi.trans ((le_div_iff₀ hTpos).mp ht)
  let u := a₀ * f (P.exp (t • B'.basis i) * x)
  let v := a₀ * f x
  have huv : u * v⁻¹ = a₀ * g * a₀⁻¹ := by
    dsimp only [u,v,g]
    rw [map_mul, Subgroup.coe_mul, mul_inv_rev]
    group
  change ‖F (QuotientGroup.mk u) - F (QuotientGroup.mk v)‖ ≤ K * |t|
  have hstep : B.quotientDistance (QuotientGroup.mk u) (QuotientGroup.mk v) ≤
      ‖B.orderedChart (a₀ * g * a₀⁻¹)‖ := by
    refine (quotientDistance_le_chain B u v).trans ((chainDistance_le_step B u v).trans ?_)
    unfold AdaptedIntegralBasis.stepCost
    rw [huv]
    exact min_le_left _ _
  apply (hF _ _).trans
  calc
    l * B.quotientDistance (QuotientGroup.mk u) (QuotientGroup.mk v) ≤
        l * ‖B.orderedChart (a₀ * g * a₀⁻¹)‖ := mul_le_mul_of_nonneg_left hstep hl
    _ ≤ l * ((Q₁ : ℝ) * Q₂ * Q₃ * ‖ChartSpec.logCoords B.basis g‖) :=
      mul_le_mul_of_nonneg_left (hC B M a₀ g hs hM hB ha hg) hl
    _ ≤ l * ((Q₁ : ℝ) * Q₂ * Q₃ * (|t| * (T : ℝ))) := by gcongr
    _ = K * |t| := by dsimp [K]; ring

section Growth

open RationalOpsSpec InvSizeSpec

private theorem q_le_q {A : ℝ} {i j : ℕ} (hA : 2 ≤ A) (hij : i ≤ j) :
    Q A i ≤ Q A j :=
  Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith) hij)

private theorem two_le_q {A : ℝ} (hA : 2 ≤ A) (i : ℕ) : 2 ≤ Q A i := by
  have hp : 1 ≤ A ^ i := one_le_pow₀ (by linarith)
  have := Real.add_one_le_exp (1 : ℝ)
  have he := Real.exp_le_exp.mpr hp
  unfold Q power
  linarith

private theorem two_mul_q {A : ℝ} (hA : 2 ≤ A) (i : ℕ) :
    2 * Q A i ≤ Q A (i + 1) := by
  have hp : Q A i * Q A i ≤ Q A (i + 1) := by
    unfold Q power
    rw [← Real.exp_add, pow_succ]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hA (show 0 ≤ A ^ i by positivity)
    linarith
  exact (mul_le_mul_of_nonneg_right (two_le_q hA i) (Real.exp_pos _).le).trans hp

private theorem q_mul_q {A : ℝ} (hA : 2 ≤ A) (i j : ℕ) :
    Q A i * Q A j ≤ Q A (max i j + 1) := by
  have h₁ := q_le_q hA (le_max_left i j)
  have h₂ := q_le_q hA (le_max_right i j)
  refine (mul_le_mul h₁ h₂ (Real.exp_pos _).le (Real.exp_pos _).le).trans ?_
  unfold Q power
  rw [← Real.exp_add, pow_succ]
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left hA (show 0 ≤ A ^ max i j by positivity)
  linarith

private theorem ceil_q {A : ℝ} (hA : 2 ≤ A) (C : ℕ) :
    1 ≤ ⌈Q A C⌉₊ ∧ (⌈Q A C⌉₊ : ℝ) ≤ Q A (C + 1) := by
  have hq := two_le_q hA C
  have hceil := Nat.le_ceil (Q A C)
  refine ⟨by exact_mod_cast (show (1 : ℝ) ≤ (⌈Q A C⌉₊ : ℝ) by linarith), ?_⟩
  exact (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans
    ((show Q A C + 1 ≤ 2 * Q A C by linarith).trans (two_mul_q hA C))

private theorem invBound_le_budget (d e M : ℕ) (he : e ≤ d) (hM : 1 ≤ M) :
    inverseBound e M ≤ iteratedBudget d M 1 := by
  have h₀ := budget_ge_height d M 0 hM
  have h₁ := (RationalOps.iteratedGrowth d M 0 e hM he).1.2.2.2.2.1
  refine le_trans ?_ h₁
  unfold inverseBound detBound
  gcongr

private theorem sumBound_le_budget (d e M J : ℕ) (he : e ≤ d) (hM : 1 ≤ M) :
    sumBound e (M * J) ≤ iteratedBudget d (max M J) 1 := by
  have hR := hM.trans (le_max_left M J)
  have h₀ := budget_ge_height d (max M J) 0 hR
  have h₁ := (RationalOps.iteratedGrowth d (max M J) 0 e hR he).1.2.2.1
  refine le_trans ?_ h₁
  unfold sumBound
  gcongr
  · exact (le_max_left M J).trans h₀
  · exact (le_max_right M J).trans h₀

end Growth

theorem restrictTotal.{a,b,c} : restrictTotalStatement.{a,b,c} := by
  have grow (C i j : ℕ) : ∃ q : ℕ, ∀ (A : ℝ) (d M : ℕ),
      2 ≤ A → 1 ≤ M → (d : ℝ) ≤ A ^ i → (M : ℝ) ≤ InvSizeSpec.Q A j →
        (RationalOpsSpec.iteratedBudget d M C : ℝ) ≤ InvSizeSpec.Q A q := Grids.budget.2.2 C i j
  intro r K s k C
  obtain ⟨CS,CB,hSB⟩ := realizeTotalFiltration Grids.subgroupGrids.{a,b} Grids.adaptedBasisFromGrids.{a,b} s k K
  obtain ⟨CF,hF⟩ := fundamentalRepresentative Grids.fundamentalBox.{a,b} s k
  obtain ⟨CM,CO,hO⟩ := controlledTranslatedObservable.{a,b,c} s k
  obtain ⟨cI,hI⟩ := grow 1 C (C+1)
  let cR₀ := max (C+1) cI
  obtain ⟨cT₀,hT₀⟩ := grow 11 C cR₀
  obtain ⟨cG,hG⟩ := grow CS C (C+1)
  let cR := max cT₀ cG
  obtain ⟨cJ,hJ⟩ := grow CB C cR
  obtain ⟨cT,hT⟩ := grow 1 C (max (C+1) cJ)
  obtain ⟨cF,hFgrow⟩ := grow CF C (C+1)
  obtain ⟨c₁,hgrow₁⟩ := grow CM C cF
  obtain ⟨c₂,hgrow₂⟩ := grow CM C c₁
  obtain ⟨c₃,hgrow₃⟩ := grow CO C c₂
  let cMax := max C (max cJ (max cT (max cF (max c₁ (max c₂ c₃)))))
  refine ⟨cMax + 7, ?_⟩
  intro N D d X B L A E _ F hK hs hA hFctrl
  have hL := hFctrl.1
  have hd : (d : ℝ) ≤ A ^ C := hL.1
  let M := ⌈InvSizeSpec.Q A C⌉₊
  have hM := (ceil_q hA C).1
  have hMq := (ceil_q hA C).2
  have hMge := Nat.le_ceil (InvSizeSpec.Q A C)
  have hB : ChartSpec.RationalBasis B.basis M := by
    intro i j t
    obtain ⟨q,hq,hq'⟩ := hL.2.1 i j t
    exact ⟨q,hq,hq'.trans hMge⟩
  obtain ⟨e,a₁,w,he,ha,hw,hflag,_⟩ := rationalFlagBasis B hL
  have haM i j : RationalEntryHeightAtMost (B.basis.repr (a₁ i : N.Algebra) j) M := by
    obtain ⟨q,hq,hq'⟩ := ha i j
    exact ⟨q,hq,hq'.trans hMge⟩
  have heA : (e : ℝ) ≤ A ^ C := (Nat.cast_le.mpr he).trans hd
  let R₀ := max M (RationalOpsSpec.inverseBound e M)
  have hR₀ : 1 ≤ R₀ := hM.trans (le_max_left ..)
  have hR₀q : (R₀ : ℝ) ≤ InvSizeSpec.Q A cR₀ := by
    rw [Nat.cast_max]
    exact max_le (hMq.trans (q_le_q hA (le_max_left ..)))
      (((Nat.cast_le.mpr (invBound_le_budget d e M he hM)).trans (hI A d M hA hM hd hMq)).trans
        (q_le_q hA (le_max_right ..)))
  let R := subgroupInputHeight d e M CS
  have hR : 1 ≤ R :=
    hR₀.trans ((budget_ge_height _ _ _ hR₀).trans (le_max_right ..))
  have hRq : (R : ℝ) ≤ InvSizeSpec.Q A cR := by
    change ((max (GridsSpec.budget d M CS) (RationalOpsSpec.iteratedBudget d R₀ 11) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_max]
    exact max_le ((hG A d M hA hM hd hMq).trans (q_le_q hA (le_max_right ..)))
      ((hT₀ A d R₀ hA hR₀ hd hR₀q).trans (q_le_q hA (le_max_left ..)))
  let J := GridsSpec.budget e R CB
  have hJpos : 1 ≤ J := hR.trans (budget_ge_height _ _ _ hR)
  have hJq := hJ A e R hA hR heA hRq
  let T := RationalOpsSpec.sumBound e (M * J)
  have hTpos : 1 ≤ T := by
    unfold T RationalOpsSpec.sumBound
    exact Nat.mul_pos (by omega) (Nat.pow_pos (Nat.mul_pos hM hJpos))
  have hTq : (T : ℝ) ≤ InvSizeSpec.Q A cT :=
    (Nat.cast_le.mpr (sumBound_le_budget d e M J he hM)).trans
      (hT A d (max M J) hA (hM.trans (le_max_left ..)) hd (by
        rw [Nat.cast_max]
        exact max_le (hMq.trans (q_le_q hA (le_max_left ..)))
          (hJq.trans (q_le_q hA (le_max_right ..)))))
  obtain ⟨H,P,Y,B',f,l,hH,hf,hfi,hs',hex,hΓ,hY,hB',hBinc⟩ :=
    hSB X B L M a₁ w hK hs hM hB haM hw hflag
  obtain ⟨a₀,γ,hγ,hinit,halog,hachain⟩ := hF N d M X B hs hM hB (F.trajectory.eval 0)
  let U := GridsSpec.budget d M CF
  have hU : 1 ≤ U := hM.trans (budget_ge_height _ _ _ hM)
  have hUq := hFgrow A d M hA hM hd hMq
  have hBU : ChartSpec.RationalBasis B.basis U := by
    intro i j t
    obtain ⟨q,hq,hq'⟩ := hB i j t
    exact ⟨q,hq,hq'.trans (Nat.cast_le.mpr (budget_ge_height _ _ _ hM))⟩
  let Q₁ := RationalOpsSpec.iteratedBudget d U CM
  let Q₂ := RationalOpsSpec.iteratedBudget d Q₁ CM
  let Q₃ := RationalOpsSpec.iteratedBudget d Q₂ CO
  have hQ₁ : 1 ≤ Q₁ := hU.trans (budget_ge_height _ _ _ hU)
  have hQ₂ : 1 ≤ Q₂ := hQ₁.trans (budget_ge_height _ _ _ hQ₁)
  have hQ₁q := hgrow₁ A d U hA hU hd hUq
  have hQ₂q := hgrow₂ A d Q₁ hA hQ₁ hd hQ₁q
  have hQ₃q := hgrow₃ A d Q₂ hA hQ₂ hd hQ₂q
  obtain ⟨q,hq,hqeval⟩ := normalizeTrajectory F.trajectory s hs a₀ γ hinit
  obtain ⟨p,hp,hplog⟩ := ordinaryPolynomial l Y.toFilteredLieGroup hY q hq
  let F' (x : Y.Quotient) := F.observable (translatedQuotientMap f a₀ hΓ.le x)
  have hF'mk g : F' (QuotientGroup.mk g) =
      F.observable (QuotientGroup.mk (a₀ * f g)) := rfl
  obtain ⟨Rsup,Lip,hRsup,hLip,hQL,hSup,hLipF⟩ := hFctrl.2
  let Lip' := (e : ℝ) * (Lip * ((Q₁ : ℝ) * Q₂ * Q₃ * T))
  let inc : P.Algebra →ₗ[ℝ] N.Algebra :=
    (firstLayer L).toSubmodule.subtype.comp l.toLinearEquiv.toLinearMap
  have hLip' : ∀ x y, ‖F' x - F' y‖ ≤ Lip' * B'.quotientDistance x y :=
    hO B B' f inc a₀ U T hΓ.le F.observable Lip hLip hLipF hs hU hTpos hBU halog hex hBinc
  have hCa : ∀ i ≤ cMax, InvSizeSpec.Q A i ≤ InvSizeSpec.Q A cMax :=
    fun _ hi => q_le_q hA hi
  have heQ : (e : ℝ) ≤ InvSizeSpec.Q A cMax :=
    (heA.trans (by exact (Real.add_one_le_exp (A ^ C)).trans' (by linarith))).trans
      (hCa C (by dsimp [cMax]; omega))
  have hLipSmall : Lip ≤ InvSizeSpec.Q A cMax :=
    (show Lip ≤ InvSizeSpec.Q A C by linarith).trans (hCa C (by dsimp [cMax]; omega))
  have hRsupSmall : Rsup ≤ InvSizeSpec.Q A cMax :=
    (show Rsup ≤ InvSizeSpec.Q A C by linarith).trans (hCa C (by dsimp [cMax]; omega))
  have hTsmall := hTq.trans (hCa cT (by dsimp [cMax]; omega))
  have hQ₁small := hQ₁q.trans (hCa c₁ (by dsimp [cMax]; omega))
  have hQ₂small := hQ₂q.trans (hCa c₂ (by dsimp [cMax]; omega))
  have hQ₃small := hQ₃q.trans (hCa c₃ (by dsimp [cMax]; omega))
  have hLip'Q : Lip' ≤ InvSizeSpec.Q A (cMax + 6) := by
    have mulStep (x y : ℝ) {i : ℕ} (hi : cMax ≤ i)
        (hy : 0 ≤ y) (h₁ : x ≤ InvSizeSpec.Q A i) (h₂ : y ≤ InvSizeSpec.Q A cMax) :
        x * y ≤ InvSizeSpec.Q A (i + 1) := by
      refine (mul_le_mul h₁ h₂ hy (Real.exp_pos _).le).trans ?_
      simpa only [max_eq_left hi] using q_mul_q hA i cMax
    rw [show Lip' = (e : ℝ) * Lip * Q₁ * Q₂ * Q₃ * T by dsimp [Lip']; ring]
    exact (mulStep _ _ (show cMax ≤ cMax + 5 by omega) (Nat.cast_nonneg _)
      (mulStep _ _ (show cMax ≤ cMax + 4 by omega) (Nat.cast_nonneg _)
        (mulStep _ _ (show cMax ≤ cMax + 3 by omega) (Nat.cast_nonneg _)
          (mulStep _ _ (show cMax ≤ cMax + 2 by omega) (Nat.cast_nonneg _)
            (mulStep _ _ (show cMax ≤ cMax + 1 by omega) hLip
              (heQ.trans (q_le_q hA (by omega))) hLipSmall) hQ₁small) hQ₂small) hQ₃small) hTsmall)
  have hF'ctrl : ControlledObservable B' A (cMax + 7) F' := by
    refine ⟨Rsup,Lip',hRsup,by dsimp [Lip']; positivity,?_,fun x => hSup _,hLip'⟩
    have hR' := hRsupSmall.trans (q_le_q hA (show cMax ≤ cMax + 6 by omega))
    exact (show Rsup + Lip' ≤ 2 * InvSizeSpec.Q A (cMax + 6) by linarith).trans
      (two_mul_q hA (cMax + 6))
  have hJL : (J : ℝ) ≤ InvSizeSpec.Q A (cMax + 7) :=
    hJq.trans (q_le_q hA (by dsimp [cMax]; omega))
  have hTL : (T : ℝ) ≤ InvSizeSpec.Q A (cMax + 7) :=
    hTq.trans (q_le_q hA (by dsimp [cMax]; omega))
  have hUL : (U : ℝ) ≤ InvSizeSpec.Q A (cMax + 7) :=
    hUq.trans (q_le_q hA (by dsimp [cMax]; omega))
  refine ⟨H,P,Y,e,B',f,firstLayer L,l,a₀,γ,q,p,F',rfl,hH,hf,hfi,hs',hex,
    ?_,hY,he,?_,?_,?_,hγ,hinit,halog.trans hUL,hachain.trans hUL,
    hq,hqeval,hp,hF'mk,hF'ctrl,?_,?_⟩
  · exact congrArg (fun S : Subgroup H => (S : Set H)) hΓ
  · exact heA.trans (pow_le_pow_right₀ (by linarith) (by dsimp [cMax]; omega))
  · intro i j t
    obtain ⟨q,hq,hq'⟩ := hB' i j t
    exact ⟨q,hq,hq'.trans hJL⟩
  · intro i j
    obtain ⟨q,hq,hq'⟩ := hBinc i j
    exact ⟨q,hq,hq'.trans hTL⟩
  · intro x
    rw [hF'mk]
    have he : (f (p.eval x) : N.G) = q.eval x := by
      unfold AdaptedPolynomial.eval Trajectory.eval
      rw [hex, hplog]
    rw [he, hqeval]
    simp only [← mul_assoc, mul_inv_cancel, one_mul]
    exact congrArg F.observable (QuotientGroup.mk_mul_of_mem _ (X.lattice.inv_mem hγ))
  · intro Z hZ z hz
    obtain ⟨hc,hi,heq⟩ := survivingCentralDirection hs f l a₀ hΓ hex Z hZ z hz
    exact ⟨hc,hi,fun g => (hF'mk _).trans (congrArg F.observable (heq g))⟩

/-- Fix or identify variables, then normalize and pass to ordinary degree.
The same control exponent works for all values of the fixed variables. -/
theorem reindexRestrictTotal.{a,b,c} (r t K J s k C : ℕ) :
    ∃ C' : ℕ,
    ∀ {N : NilpotentLieGroup.{a,b}} {D : DegreeSet r} {d : ℕ}
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
      (L : Filtration N D) (A : ℝ) {E : Type c} [NormedAddCommGroup E]
      (F : Test L M E) (ρ : Fin r → Option (Fin t)),
      D.bound ≤ K → N.lowerCentral (s + 1) = ⊥ → 2 ≤ A → F.IsControlled B A C →
      (∀ α ∈ D.indices, totalDegree (projectedIndex ρ α) ≤ J) →
      ∀ c : Fin r → ℝ,
        ∃ (P : NilpotentLieGroup.{a,b}) (Y : FilteredNilmanifold P J)
          (e : ℕ) (B' : AdaptedIntegralBasis Y e)
          (p : AdaptedPolynomial Y.toFilteredLieGroup t) (F' : Y.Quotient → E),
          P.lowerCentral (s + 1) = ⊥ ∧ e ≤ d ∧ InvSizeSpec.ControlledCount A C' e ∧
          B'.structureConstantsHeightAtMost (InvSizeSpec.Q A C') ∧
          ControlledObservable B' A C' F' ∧ p.logPolynomial 0 = 0 ∧
          ∀ x, F' (QuotientGroup.mk (p.eval x)) = F.eval (substitute ρ c x) := by
  obtain ⟨C₁, hReindex⟩ := reindex.{a,b} r t K J C
  obtain ⟨C', hRestrict⟩ := restrictTotal.{a,b,c} t J s k C₁
  refine ⟨C', ?_⟩
  intro N D d M B L A E _ F ρ hK hs hA hF hJ c
  obtain ⟨D', L', hDegree, _, _, hL', hQ, hTrajectory⟩ :=
    hReindex M B L A ρ hK hA hF.1 hJ
  obtain ⟨q, hq⟩ := hTrajectory F.trajectory c
  let G : Test L' M E := ⟨q, F.observable⟩
  obtain ⟨R, Lip, hR, hLip, hSize, hSup, hLipschitz⟩ := hF.2
  have hG : G.IsControlled B A C₁ :=
    ⟨hL', R, Lip, hR, hLip, hSize.trans hQ, hSup, hLipschitz⟩
  obtain ⟨H, P, Y, e, B', f, S, l, a, γ, q', p, F',
    _, _, _, _, hsP, _, _, _, he, heC, hBasis, _, _, _, _, _, hq', _, hp, _, hF', hEval, _⟩ :=
    hRestrict M B L' A G hDegree.le hs hA hG
  have hZero : p.logPolynomial 0 = 0 := by
    let inc : P.Algebra →ₗ[ℝ] N.Algebra :=
      S.toSubmodule.subtype.comp l.toLinearEquiv.toLinearMap
    have hinc : Function.Injective inc := Subtype.val_injective.comp l.injective
    apply hinc
    rw [map_zero, AdaptedPolynomial.logPolynomial, map_sum, ← hq',
      Trajectory.logPolynomial]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul]
    exact congrArg (monomial α.val (0 : Fin t → ℝ) • ·) (hp α)
  have hAgree x : F' (QuotientGroup.mk (p.eval x)) = F.eval (substitute ρ c x) := by
    rw [hEval]
    change F.observable (QuotientGroup.mk (N.exp (q.logPolynomial x))) =
      F.observable (QuotientGroup.mk (N.exp (F.trajectory.logPolynomial (substitute ρ c x))))
    rw [hq]
  subst J
  exact ⟨P, Y, e, B', p, F', hsP, he, heC, hBasis, hF', hZero, hAgree⟩

end

end LocalUniformity.InvMulti
