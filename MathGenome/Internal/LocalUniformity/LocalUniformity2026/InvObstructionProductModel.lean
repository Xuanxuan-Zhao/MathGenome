import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvObstructionProductModel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CircleModel
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace LocalUniformity.InvObstructionProductModel

open InvObstructionSpec InvObstructionProductModelSpec InvSizeSpec PolarSpec InvPolarizeSpec
  InvMultidegreeDataSpec

universe a b

noncomputable section

private theorem Q_mono {A : ℝ} (hA : 2 ≤ A) {c d : ℕ} (h : c ≤ d) :
    Q A c ≤ Q A d :=
  Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith) h)

open private mem_supported from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

private theorem coordForm_eval {r : ℕ} (i : Fin r) (x : Fin r → ℝ) :
    (coordForm i).eval x = x i := by
  simp [coordForm, AffineForm.eval, apply_ite (fun q : ℚ => (q : ℝ)), ite_mul]

private theorem squareFree_mem_ordinary {G : NilpotentLieGroup.{a,b}} {t k : ℕ}
    {L : Filtration G (inputDegree t)} {M : FilteredNilmanifold G k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {c : ℕ}
    (P : PolarizedTests φ η A c) (α : Fin (t + 1) → ℕ) {v : P.grid.group.Algebra}
    (h : v ∈ P.filtration.layer α) :
    v ∈ P.grid.space.lieLayer (InvPolySpec.totalDegree α) := by
  rw [P.layers] at h
  let x := P.grid.coordinates.symm v
  have hx : P.grid.coordinates x = v := P.grid.coordinates.apply_symm_apply v
  rw [← hx, P.grid.layer_coordinates] at h
  rw [← hx, P.grid.ordinary_coordinates]
  by_cases hα : α ∈ (slotDegree t).indices
  · rw [ite_eq_left hα] at h
    apply mem_supported.mpr
    intro τ hτ
    apply mem_supported.mp h τ
    intro hle
    apply hτ
    exact max_le (Nat.pos_of_ne_zero (fun hz => τ.property.2 (by
      funext i
      have hi := Finset.single_le_sum (f := GradedSpec.index τ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      change GradedSpec.index τ i ≤ InvPolySpec.totalDegree (GradedSpec.index τ) at hi
      exact Nat.eq_zero_of_le_zero (hi.trans_eq hz))))
      (Finset.sum_le_sum (fun i _ => hle i))
  · rw [ite_eq_right hα] at h
    rw [h]
    exact Submodule.zero_mem _

/-- Both affine pullbacks are adapted to one fixed ordinary filtration on the tagged group. -/
private theorem polarizedPullbacks {G : NilpotentLieGroup.{a,b}} {j k : ℕ}
    {L : Filtration G (inputDegree (j + 1))} {M : FilteredNilmanifold G k}
    {φ : ScalarTest L M} {η : L.layer (inputTop (j + 1)) →ₗ[ℝ] ℝ} {A : ℝ} {c : ℕ}
    (P : PolarizedTests φ η A c) (hA : 2 ≤ A) :
    ∃ LP : Filtration P.grid.group (GradedSpec.totalDegreeSet (freeDim j) (j + 2)),
      ControlledFiltration P.grid.basis A c LP ∧
      (∀ α, (LP.layer α : Set _) = P.grid.space.lieLayer (InvPolySpec.totalDegree α)) ∧
      ∀ swap, ∃ p : Trajectory LP,
        ∀ x, p.eval x = P.trajectory.eval (fun i => (polarizedForms j swap i).eval x) := by
  classical
  let pOriginal : InvPolySpec.AdaptedPolynomial P.grid.space.toFilteredLieGroup (j + 1 + 1) :=
    ⟨P.trajectory.coefficient, fun α => squareFree_mem_ordinary P α.val (P.trajectory.mem_layer α)⟩
  obtain ⟨LI, hLI, hLIeq, liftI⟩ := Graded.ordinary.{0,0} P.grid.space P.grid.basis A c
    P.controlled_filtration.2.1 P.controlled_filtration.1 (r := j + 1 + 1)
  obtain ⟨pI, _, hpI⟩ := liftI pOriginal
  obtain ⟨LP, hLP, hLPeq, liftP⟩ := Graded.ordinary.{0,0} P.grid.space P.grid.basis A c
    P.controlled_filtration.2.1 P.controlled_filtration.1 (r := freeDim j)
  refine ⟨LP, hLP, hLPeq, ?_⟩
  intro swap
  let ix : Fin (j + 1 + 1) → Fin (freeDim j) :=
    Fin.cons (if swap then y'Index j else yIndex j)
      (Fin.cons (if swap then yIndex j else y'Index j) (direction j))
  let ρ := some ∘ ix
  obtain ⟨_, hreindex⟩ := InvMulti.reindex.{0,0} (j + 1 + 1) (freeDim j) (j + 2) (j + 2) c
  obtain ⟨D', L', hD', _, hL'eq, _, _, htraj⟩ := hreindex P.grid.space P.grid.basis LI A ρ
    le_rfl hA hLI (fun α hα => (InvMulti.totalDegree_projectedIndex_le ρ α).trans hα)
  obtain ⟨p', hp'⟩ := htraj pI 0
  have hincl (β : Fin (freeDim j) → ℕ) : L'.layer β ≤ LP.layer β := by
    rw [hL'eq]
    refine iSup_le fun α => iSup_le fun h => ?_
    intro v hv
    have hdegree := (Finset.sum_le_sum fun i _ => h i).trans (InvMulti.totalDegree_projectedIndex_le ρ α)
    have hle : LI.layer α ≤ LI.layer (fun i => if i = 0 then InvPolySpec.totalDegree β else 0) := by
      intro w hw
      change w ∈ (LI.layer α : Set _) at hw
      rw [hLIeq] at hw
      change w ∈ (LI.layer _ : Set _)
      rw [hLIeq]
      have hz : ∑ i : Fin (j + 1 + 1), (if i = 0 then InvPolySpec.totalDegree β else 0) =
          InvPolySpec.totalDegree β := by simp
      rw [InvPolySpec.totalDegree, hz]
      exact P.grid.space.decreasing hdegree hw
    specialize hle hv
    change v ∈ (LI.layer _ : Set _) at hle
    change v ∈ (LP.layer β : Set _)
    rw [hLIeq, hLPeq] at *
    simpa [InvPolySpec.totalDegree] using hle
  let transport : InvPolySpec.MultiIndex (freeDim j) (j + 2) ≃
      InvPolySpec.MultiIndex (freeDim j) D'.bound :=
    ⟨fun a => ⟨a.val, hD'.symm ▸ a.property⟩, fun a => ⟨a.val, hD' ▸ a.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  let p : Trajectory LP :=
    ⟨fun a => p'.coefficient (transport a), fun a => hincl a.val (p'.mem_layer (transport a))⟩
  refine ⟨p, fun x => ?_⟩
  have hlog : p.logPolynomial x = p'.logPolynomial x := by
    unfold Trajectory.logPolynomial
    exact transport.sum_comp (fun α => InvPolySpec.monomial α.val x • p'.coefficient α)
  have hsub : InvMultiSpec.substitute ρ 0 x = fun i => (polarizedForms j swap i).eval x := by
    funext i
    change x (ix i) = _
    rw [show polarizedForms j swap i = coordForm (ix i) by
      refine Fin.cases ?_ (fun l => ?_) i
      · rfl
      · exact Fin.cases rfl (fun _ => rfl) l, coordForm_eval]
  exact congrArg P.grid.group.exp (calc
    p.logPolynomial x = p'.logPolynomial x := hlog
    _ = pI.logPolynomial (InvMultiSpec.substitute ρ 0 x) := hp' x
    _ = pI.logPolynomial (fun i => (polarizedForms j swap i).eval x) := congrArg pI.logPolynomial hsub
    _ = _ := hpI _)

open private productGroup productManifold productBasis lieLayer_prod exp_product bracket_product
  product_height quotientDistance_le_of_chart orderedChart_product_norm
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CircleModel

private theorem lieLayer_zero_above {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    (M : FilteredNilmanifold G k) {i : ℕ} (hi : k < i) (X : G.Algebra) :
    X ∈ M.lieLayer i ↔ X = 0 := by
  change G.exp X ∈ M.layer i ↔ X = 0
  rw [M.trivial i hi, Subgroup.mem_bot, ← (ExpDerivative.exponential G).1.1]
  exact (Bch.diffeomorphism G).1.injective.eq_iff

private theorem productAdapted {G H : NilpotentLieGroup.{0,0}} {k l r : ℕ}
    {M : FilteredNilmanifold G k} {Y : FilteredNilmanifold H l}
    (p : InvPolySpec.AdaptedPolynomial M.toFilteredLieGroup r)
    (q : InvPolySpec.AdaptedPolynomial Y.toFilteredLieGroup r) :
    ∃ g : InvPolySpec.AdaptedPolynomial (productManifold G H M Y).toFilteredLieGroup r,
      ∀ x, g.eval x = (p.eval x, q.eval x) := by
  classical
  let extend {G : NilpotentLieGroup.{0,0}} {k K : ℕ} {M : FilteredNilmanifold G k}
      (p : InvPolySpec.AdaptedPolynomial M.toFilteredLieGroup r) (i : InvPolySpec.MultiIndex r K) :
      G.Algebra := if h : InvPolySpec.totalDegree i.val ≤ k then p.coefficient ⟨i.val, h⟩ else 0
  have mem {G : NilpotentLieGroup.{0,0}} {k K : ℕ} {M : FilteredNilmanifold G k}
      (p : InvPolySpec.AdaptedPolynomial M.toFilteredLieGroup r) (i : InvPolySpec.MultiIndex r K) :
      extend p i ∈ M.lieLayer (InvPolySpec.totalDegree i.val) := by
    unfold extend
    split_ifs with h
    · exact p.mem_layer ⟨i.val, h⟩
    · exact (lieLayer_zero_above M (Nat.lt_of_not_ge h) 0).mpr rfl
  have sum_extend {G : NilpotentLieGroup.{0,0}} {k K : ℕ} {M : FilteredNilmanifold G k}
      (p : InvPolySpec.AdaptedPolynomial M.toFilteredLieGroup r) (hk : k ≤ K) (x : Fin r → ℝ) :
      (∑ i : InvPolySpec.MultiIndex r K, InvPolySpec.monomial i.val x • extend p i) =
        p.logPolynomial x := by
    let e : InvPolySpec.MultiIndex r k → InvPolySpec.MultiIndex r K :=
      fun i => ⟨i.val, i.property.trans hk⟩
    refine (Finset.sum_bij_ne_zero (fun i _ hi => (⟨i.val, ?_⟩ : InvPolySpec.MultiIndex r k))
      ?_ ?_ ?_ ?_)
    · by_contra h
      exact hi (by simp [extend, h])
    · intros; exact Finset.mem_univ _
    · intro i _ _ j _ _ h
      exact Subtype.ext (congrArg (fun a : InvPolySpec.MultiIndex r k => a.val) h)
    · intro i _ hi
      refine ⟨e i, Finset.mem_univ _, ?_, rfl⟩
      change InvPolySpec.monomial i.val x • extend p (e i) ≠ 0
      have hd : InvPolySpec.totalDegree (e i).val ≤ k := i.property
      unfold extend
      rw [dite_eq_left hd]
      have he : (⟨(e i).val, hd⟩ : InvPolySpec.MultiIndex r k) = i := Subtype.ext rfl
      rwa [he]
    · intro i _ hi
      have h : InvPolySpec.totalDegree i.val ≤ k := by
        by_contra h
        exact hi (by simp [extend, h])
      simp [extend, h]
  let g : InvPolySpec.AdaptedPolynomial (productManifold G H M Y).toFilteredLieGroup r :=
    ⟨fun i => (extend p i, extend q i), fun i => (lieLayer_prod G H M Y _ _).2 ⟨mem p i, mem q i⟩⟩
  refine ⟨g, fun x => ?_⟩
  rw [InvPolySpec.AdaptedPolynomial.eval, exp_product]
  apply Prod.ext
  · have eq := map_sum (AddMonoidHom.fst G.Algebra H.Algebra)
        (fun i => InvPolySpec.monomial i.val x • g.coefficient i) Finset.univ
    change G.exp ((∑ i, InvPolySpec.monomial i.val x • g.coefficient i).1) = _
    rw [show (∑ i, InvPolySpec.monomial i.val x • g.coefficient i).1 =
      ∑ i : InvPolySpec.MultiIndex r (max k l), InvPolySpec.monomial i.val x • extend p i from eq,
      sum_extend p (le_max_left k l)]
    rfl
  · have eq := map_sum (AddMonoidHom.snd G.Algebra H.Algebra)
        (fun i => InvPolySpec.monomial i.val x • g.coefficient i) Finset.univ
    change H.exp ((∑ i, InvPolySpec.monomial i.val x • g.coefficient i).2) = _
    rw [show (∑ i, InvPolySpec.monomial i.val x • g.coefficient i).2 =
      ∑ i : InvPolySpec.MultiIndex r (max k l), InvPolySpec.monomial i.val x • extend q i from eq,
      sum_extend q (le_max_right k l)]
    rfl

set_option maxHeartbeats 1600000 in
private theorem productProjectionDistances {G H : NilpotentLieGroup.{0,0}} {k l d e : ℕ}
    {M : FilteredNilmanifold G k} {Y : FilteredNilmanifold H l}
    (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis Y e) :
    let W := productManifold G H M Y
    let D := productBasis G H B E
    let π := QuotientGroup.prodEquiv M.lattice Y.lattice
    ∀ x y : W.Quotient,
      B.quotientDistance (π x).1 (π y).1 ≤ D.quotientDistance x y ∧
      E.quotientDistance (π x).2 (π y).2 ≤ D.quotientDistance x y := by
  dsimp only
  let π := QuotientGroup.prodEquiv M.lattice Y.lattice
  let π₁ (x : (productManifold G H M Y).Quotient) := (π x).1
  let π₂ (x : (productManifold G H M Y).Quotient) := (π x).2
  intro x y
  exact ⟨quotientDistance_le_of_chart _ B (MonoidHom.fst _ _) π₁ (fun _ => rfl)
      (fun z => (orderedChart_product_norm G H B E z).1) x y,
    quotientDistance_le_of_chart _ E (MonoidHom.snd _ _) π₂ (fun _ => rfl)
      (fun z => (orderedChart_product_norm G H B E z).2) x y⟩


private theorem topLayerBasis {G : NilpotentLieGroup} {k d : ℕ}
    {M : FilteredNilmanifold G k} (B : AdaptedIntegralBasis M d) {T : Submodule ℝ G.Algebra}
    (hT : (T : Set G.Algebra) = M.lieLayer k) :
    ∃ (e : ℕ) (b : Module.Basis (Fin e) ℝ T), ∀ i, ∃ j, (b i : G.Algebra) = B.basis j := by
  classical
  obtain ⟨cut, -, hcut⟩ := B.adapted_tail k
  let I := {i : Fin d // cut ≤ i.val}
  have hrange : (fun j : Fin d => B.basis j) '' {j | cut ≤ j.val} =
      Set.range (fun i : I => B.basis i.val) := by
    ext x
    exact ⟨fun ⟨j, hj, hx⟩ => ⟨⟨j, hj⟩, hx⟩, fun ⟨j, hj⟩ => ⟨j.val, j.property, hj⟩⟩
  have hs : T = Submodule.span ℝ (Set.range (fun i : I => B.basis i.val)) := by
    apply SetLike.coe_injective
    rw [hT, hcut]
    unfold basisTail
    rw [hrange]
  have hi : LinearIndependent ℝ (fun i : I => B.basis i.val) :=
    B.basis.linearIndependent.comp Subtype.val Subtype.val_injective
  let b := (Module.Basis.span hi).reindex (Fintype.equivFin I)
  refine ⟨Fintype.card I, b.map (LinearEquiv.ofEq _ _ hs.symm), fun i => ?_⟩
  exact ⟨((Fintype.equivFin I).symm i).val, by simp [b]⟩

private def changeDegree {G : NilpotentLieGroup} {k ℓ : ℕ}
    (M : FilteredNilmanifold G k) (h : k = ℓ) : FilteredNilmanifold G ℓ where
  lattice := M.lattice
  isLattice := M.isLattice
  layer := M.layer
  layer_zero := M.layer_zero
  layer_one := M.layer_one
  decreasing := M.decreasing
  trivial i hi := M.trivial i (h.symm ▸ hi)
  commutator_le := M.commutator_le
  closed := M.closed
  connected := M.connected
  rational := M.rational

private def changeBasis {G : NilpotentLieGroup} {k ℓ d : ℕ}
    {M : FilteredNilmanifold G k} (h : k = ℓ) (B : AdaptedIntegralBasis M d) :
    AdaptedIntegralBasis (changeDegree M h) d :=
  ⟨B.basis, B.ideal_tail, B.adapted_tail, B.bijective, B.integral⟩

private theorem changeBasisDistance {G : NilpotentLieGroup} {k ℓ d : ℕ}
    {M : FilteredNilmanifold G k} (h : k = ℓ) (B : AdaptedIntegralBasis M d)
    (x y : M.Quotient) :
    (changeBasis h B).quotientDistance x y = B.quotientDistance x y := by
  subst ℓ
  cases M
  cases B
  rfl

private theorem changePolynomial {G : NilpotentLieGroup} {k ℓ r : ℕ}
    {M : FilteredNilmanifold G k} (h : k = ℓ)
    (p : InvPolySpec.AdaptedPolynomial M.toFilteredLieGroup r) :
    ∃ g : InvPolySpec.AdaptedPolynomial (changeDegree M h).toFilteredLieGroup r,
      ∀ x, g.eval x = p.eval x := by
  subst ℓ
  exact ⟨p, fun _ => rfl⟩

private theorem centralTopLayer {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    (M : FilteredNilmanifold G k) :
    ∃ T : Submodule ℝ G.Algebra, (T : Set G.Algebra) = M.lieLayer k ∧
      ∀ (z : T) (x : G.Algebra), ⁅(z : G.Algebra), x⁆ = 0 := by
  obtain ⟨flag, hflag⟩ := Bch.logarithmFiltration G k M.toFilteredLieGroup
  refine ⟨(flag.layer k).toSubmodule, (hflag k).1, ?_⟩
  intro z x
  have hx : x ∈ flag.layer 1 := by rw [flag.layer_one]; trivial
  have hz : z.val ∈ flag.layer k := z.property
  have hb := flag.bracket_mem k 1 hz hx
  rw [flag.trivial _ (Nat.lt_succ_self k)] at hb
  exact hb

private theorem bracketTriple (G H R : NilpotentLieGroup.{0,0})
    (x y : (productGroup G (productGroup H R)).Algebra) :
    ⁅x, y⁆ = (LieAlgebra.ad ℝ G.Algebra x.1 y.1,
      LieAlgebra.ad ℝ H.Algebra x.2.1 y.2.1,
      LieAlgebra.ad ℝ R.Algebra x.2.2 y.2.2) :=
  (bracket_product G (productGroup H R) x y).trans
    (Prod.ext rfl (bracket_product H R x.2 y.2))

set_option maxHeartbeats 2500000 in
/-- Model the obstruction on the two tagged groups and the lower group. -/
theorem assemble : assembleStatement.{a,b} := by
  intro G j k L M φ η A cp C cr e P R Y E q F i₁ i₂ hA he hE hC
  classical
  let U := P.grid.group
  let V := P.grid.space
  let B := P.grid.basis
  let UR := productGroup U R
  let VR := productManifold U R V Y
  let BR := productBasis U R B E
  let W := productGroup U UR
  let J₀ := productManifold U UR V VR
  have hdeg : max (j+2) (max (j+2) (j+1)) = j+2 := by omega
  let J := changeDegree J₀ hdeg
  let D := changeBasis hdeg (productBasis U UR B BR)
  let π := QuotientGroup.prodEquiv V.lattice VR.lattice
  let ρ := QuotientGroup.prodEquiv V.lattice Y.lattice
  obtain ⟨LP, _, hLP, pull⟩ := polarizedPullbacks P hA
  obtain ⟨p₁, hp₁⟩ := pull true
  obtain ⟨p₂, hp₂⟩ := pull false
  let adapt (p : Trajectory LP) : InvPolySpec.AdaptedPolynomial V.toFilteredLieGroup (freeDim j) :=
    ⟨p.coefficient, fun i => by
      have hi : p.coefficient i ∈ (LP.layer i.val : Set _) := p.mem_layer i
      rw [hLP] at hi
      exact hi⟩
  obtain ⟨pR, hpR⟩ := productAdapted (adapt p₂) q
  obtain ⟨p₀, hp₀⟩ := productAdapted (adapt p₁) pR
  obtain ⟨p, hp⟩ := changePolynomial hdeg p₀
  obtain ⟨T, hT, hcentral⟩ := centralTopLayer J
  have htop (X : W.Algebra) : X ∈ T ↔
      X.1 ∈ P.top ∧ X.2.1 ∈ P.top ∧ X.2.2 = 0 := by
    change X ∈ (T : Set W.Algebra) ↔ _
    rw [hT]
    change X ∈ J₀.lieLayer (j+2) ↔ _
    exact (lieLayer_prod U UR V VR _ X).trans
      (and_congr (P.top_eq X.1).symm ((lieLayer_prod U R V Y _ X.2).trans
        (and_congr (P.top_eq X.2.1).symm
          (lieLayer_zero_above Y (by omega : j + 1 < j + 2) X.2.2))))
  let l₁ : T →ₗ[ℝ] P.top :=
    ((LinearMap.fst ℝ U.Algebra UR.Algebra).comp T.subtype).codRestrict P.top
      (fun x => ((htop x.val).mp x.property).1)
  let l₂ : T →ₗ[ℝ] P.top :=
    ((LinearMap.fst ℝ U.Algebra R.Algebra).comp
      ((LinearMap.snd ℝ U.Algebra UR.Algebra).comp T.subtype)).codRestrict P.top
      (fun x => ((htop x.val).mp x.property).2.1)
  obtain ⟨eT,bT,hbT⟩ := topLayerBasis D hT
  have hQ : 1 ≤ Q A C := Real.one_le_exp (by unfold power; positivity)
  have hmax : max cp cr ≤ C := (Nat.le_add_right _ _).trans hC
  have hcp : cp ≤ C := (le_max_left cp cr).trans hmax
  have hcr : cr ≤ C := (le_max_right cp cr).trans hmax
  have hB : B.structureConstantsHeightAtMost (Q A C) :=
    fun i l m => let ⟨a, ha, hb⟩ := P.controlled_filtration.2.1 i l m
                 ⟨a, ha, hb.trans (Q_mono hA hcp)⟩
  have hE' : E.structureConstantsHeightAtMost (Q A C) :=
    fun i l m => let ⟨a, ha, hb⟩ := hE i l m
                 ⟨a, ha, hb.trans (Q_mono hA hcr)⟩
  have hCount : ControlledCount A C (P.grid.dim + (P.grid.dim + e)) := by
    let c := max cp cr
    have hp₁ : power A cp ≤ power A c := pow_le_pow_right₀ (by linarith) (le_max_left _ _)
    have hp₂ : power A cr ≤ power A c := pow_le_pow_right₀ (by linarith) (le_max_right _ _)
    have hp₃ : power A (c+2) ≤ power A C := pow_le_pow_right₀ (by linarith) hC
    have hb := P.controlled_filtration.1
    unfold ControlledCount at *
    push_cast
    calc
      _ ≤ 3 * power A c := by linarith
      _ ≤ power A (c + 2) := by
        change 3 * A ^ c ≤ A ^ (c + 2)
        rw [pow_add]
        calc
          3 * power A c = power A c * 3 := mul_comm _ _
          _ ≤ A ^ c * A ^ 2 :=
            mul_le_mul_of_nonneg_left
              ((by norm_num : (3 : ℝ) ≤ 2 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hA 2))
              (pow_nonneg (by linarith) c)
      _ ≤ _ := hp₃
  let X : ObstructionModel P C :=
    { lowerGroup := R, lowerSpace := Y, lowerPolynomial := q, lowerObservable := F
      group := W, space := J, dim := _, basis := D
      coordinates := MulEquiv.refl _
      lieCoordinates := LinearEquiv.refl ℝ _
      bracket_coordinates := bracketTriple U U R
      continuous_coordinates := continuous_id
      continuous_inverse := continuous_id
      exp_coordinates := fun x => by
        change W.exp x = (U.exp x.1, U.exp x.2.1, R.exp x.2.2)
        exact (exp_product U UR x).trans (Prod.ext rfl (exp_product U R x.2))
      lattice_coordinates := fun _ => Iff.rfl
      layer_coordinates := fun _ _ => Iff.rfl
      project₁ := fun x => (π x).1
      project₂ := fun x => (ρ (π x).2).1
      projectLower := fun x => (ρ (π x).2).2
      project₁_mk := fun _ => rfl
      project₂_mk := fun _ => rfl
      projectLower_mk := fun _ => rfl
      polynomial := p
      polynomial_coordinates := fun x => by
        change p.eval x = _
        exact (hp x).trans ((hp₀ x).trans
          (Prod.ext (hp₁ x) ((hpR x).trans (Prod.ext (hp₂ x) rfl))))
      top := T, top_eq := hT, top_coordinates := htop
      lieProject₁ := l₁, lieProject₂ := l₂
      lieProject₁_eq := fun _ => rfl, lieProject₂_eq := fun _ => rfl
      topDim := eT, topBasis := bT
      topRational := ⟨hcentral, J.layer (j+2), ⟨J.connected _, J.rational _⟩, hT⟩
      topBounds := ⟨hCount, product_height U UR B BR (Q A C) hQ hB
          (product_height U R B E (Q A C) hQ hB hE'), fun i l => by
        obtain ⟨axis, haxis⟩ := hbT i
        rw [haxis, Module.Basis.repr_self_apply]
        split_ifs
        · exact ⟨1, by simp, by simpa [rationalHeight] using hQ⟩
        · exact ⟨0, by simp, by simpa [rationalHeight] using hQ⟩⟩
      coord₁ := i₁, coord₂ := i₂ }
  have hd₁ (x y : J.Quotient) :
      B.quotientDistance (π x).1 (π y).1 ≤ D.quotientDistance x y ∧
      BR.quotientDistance (π x).2 (π y).2 ≤ D.quotientDistance x y := by
    change _ ≤ (changeBasis hdeg (productBasis U UR B BR)).quotientDistance x y ∧
      _ ≤ (changeBasis hdeg (productBasis U UR B BR)).quotientDistance x y
    rw [changeBasisDistance hdeg (productBasis U UR B BR) x y]
    exact productProjectionDistances B BR x y
  have hd₂ := productProjectionDistances (G := U) (H := R) B E
  refine ⟨X, rfl, rfl, hbT, fun _ => rfl, ?_, E, fun h => h, ?_⟩
  · intro x y
    change B.quotientDistance (π x).1 (π y).1 ≤ D.quotientDistance x y ∧
      B.quotientDistance (ρ (π x).2).1 (ρ (π y).2).1 ≤ D.quotientDistance x y
    exact ⟨(hd₁ x y).1, (hd₂ (π x).2 (π y).2).1.trans (hd₁ x y).2⟩
  · intro x y
    change E.quotientDistance (ρ (π x).2).2 (ρ (π y).2).2 ≤ D.quotientDistance x y
    exact (hd₂ (π x).2 (π y).2).2.trans (hd₁ x y).2

end
end LocalUniformity.InvObstructionProductModel
