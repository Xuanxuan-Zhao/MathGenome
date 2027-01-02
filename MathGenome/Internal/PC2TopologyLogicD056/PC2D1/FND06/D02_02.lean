import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D02_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.OpenImage

namespace PC2D1.FND06.Effros
open Set MulAction Topology TopologicalSpace Filter
universe u v
variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PolishSpace G] [TopologicalSpace X] [PolishSpace X] [MulAction G X]
    [ContinuousSMul G X]

omit [PolishSpace X] in
private theorem denseTrace {A : Set X} {D : Set (closure A)}
    (ho : IsOpen D) (hd : Dense D) :
    Dense (inclusion (subset_closure (s := A)) ⁻¹' D) := by
  apply dense_iff_inter_open.mpr
  intro U hU hu
  obtain ⟨W, hw, rfl⟩ := (IsEmbedding.inclusion (subset_closure (s := A))).isInducing.isOpen_iff.mp hU
  obtain ⟨z, hz⟩ := hu
  obtain ⟨w, h1, h2⟩ := (denseRange_inclusion_iff (subset_closure (s := A))).mpr
    (Subset.rfl) |>.exists_mem_open (hw.inter ho)
      (hd.inter_open_nonempty W hw ⟨_, hz⟩)
  exact ⟨w, h1, h2⟩

private abbrev q (G : Type u) [Group G] [MulAction G X] (x : X) : G → orbit G x :=
  rangeFactorization fun g : G => g • x

private abbrev p (G : Type u) [Group G] [MulAction G X] (x : X) :
    G → closure (orbit G x) := inclusion subset_closure ∘ q G x

omit [IsTopologicalGroup G] [PolishSpace G] [PolishSpace X] in
private theorem p_cont (x : X) : Continuous (p G x) :=
  (continuous_inclusion subset_closure).comp
    ((continuous_id.smul continuous_const).subtype_mk _)

omit [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] [TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X] in
private theorem q_mul (x : X) (a b : G) : q G x (a*b) = a • q G x b :=
  Subtype.ext (mul_smul a b x)

omit [IsTopologicalGroup G] [PolishSpace G] [PolishSpace X] in
private theorem orbit_cont (x : X) : ContinuousConstSMul G (orbit G x) :=
  ⟨fun g => (continuous_const_smul g).comp continuous_subtype_val |>.subtype_mk _⟩

/-- Each dense open set in the orbit closure pulls back to a dense open set.
A point of the orbit can be chosen with every translate by a fixed dense
sequence in the trace, since the orbit is nonmeagre in itself. -/
private theorem residual_pull (x : X)
    (hm : ¬ IsMeagre (univ : Set (orbit G x))) :
    Tendsto (p G x) (residual G) (residual (closure (orbit G x))) := by
  have := orbit_cont (G := G) x
  apply le_countableGenerate_iff_of_countableInterFilter.mpr
  rintro D ⟨ho, hd⟩
  refine residual_of_dense_open (ho.preimage (p_cont x)) (dense_iff_inter_open.mpr ?_)
  intro U hu hne
  let T := inclusion (subset_closure (s := orbit G x)) ⁻¹' D
  have ht : IsOpen T := ho.preimage (continuous_inclusion _)
  have hres : ∀ᶠ y in residual (orbit G x), ∀ n, denseSeq G n • y ∈ T := by
    apply eventually_countable_forall.mpr
    intro n
    exact residual_of_dense_open (ht.preimage (continuous_const_smul _))
      ((denseTrace ho hd).preimage (isOpenMap_smul _))
  have hex : ∃ y : orbit G x, ∀ n, denseSeq G n • y ∈ T := by
    by_contra h
    exact hm (hres.mono fun y hy => (h ⟨y, hy⟩).elim)
  obtain ⟨y, hy⟩ := hex
  obtain ⟨b, rfl⟩ := (show Function.Surjective (q G x) from rangeFactorization_surjective) y
  obtain ⟨a, ha⟩ := hne
  obtain ⟨n, hn⟩ := (denseRange_denseSeq G).exists_mem_open
    (hu.preimage (continuous_id.mul (continuous_const (y := b))))
    ⟨a * b⁻¹, by simpa using ha⟩
  refine ⟨denseSeq G n * b, hn, ?_⟩
  change q G x (denseSeq G n * b) ∈ T
  rw [q_mul]
  exact hy n

private theorem translated (x : X) (hm : ¬ IsMeagre (univ : Set (orbit G x)))
    {P : closure (orbit G x) → Prop} (hp : ∀ᶠ z in residual _, P z)
    (y : orbit G x) :
    ∀ᶠ g in residual G, P (inclusion subset_closure (g • y)) := by
  obtain ⟨b, rfl⟩ := (show Function.Surjective (q G x) from rangeFactorization_surjective) y
  have ht := tendsto_residual_of_isOpenMap (continuous_id.mul continuous_const)
    (isOpenMap_mul_right b)
  refine (ht.eventually ((residual_pull x hm).eventually hp)).mono ?_
  intro g hg
  rw [← q_mul]
  exact hg

private theorem basic_approx (x : X) (V : countableBasis G) :
    ∃ W : Set (closure (orbit G x)), IsOpen W ∧
      ∀ᶠ z in residual _, z ∈ p G x '' V.val ↔ z ∈ W := by
  have : PolishSpace (closure (orbit G x)) := isClosed_closure.polishSpace
  borelize G
  borelize ↥(closure (orbit G x))
  have hb := Regularity.analytic_baire (C02_01.analytic_image (p_cont (G := G) x).measurable
    (C02_01.analytic_of_borel (isOpen_of_mem_countableBasis V.property).measurableSet))
  obtain ⟨W, hw, he⟩ := hb.residualEq_isOpen
  exact ⟨W, hw, he.mem_iff⟩

private theorem open_of_nonmeagre (x : X) (hm : ¬ IsMeagre (univ : Set (orbit G x))) :
    IsOpenMap (q G x) := by
  have := orbit_cont (G := G) x
  have : Countable (countableBasis G) := (countable_countableBasis G).to_subtype
  choose W hW happrox using basic_approx (G := G) x
  let P (z : closure (orbit G x)) := ∀ V : countableBasis G, z ∈ p G x '' V.val ↔ z ∈ W V
  have hp : ∀ᶠ z in residual _, P z := eventually_countable_forall.mpr happrox
  intro U hu
  apply isClosed_compl_iff.mp
  apply closure_subset_iff_isClosed.mp
  intro y hy
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hy
  rintro ⟨b, hb, rfl⟩
  have hall : ∀ᶠ g in residual G, ∀ n, P (inclusion subset_closure (g • s n)) :=
    eventually_countable_forall.mpr fun n => translated x hm hp (s n)
  obtain ⟨g, hg, hgs⟩ := (dense_of_mem_residual ((translated x hm hp (q G x b)).and hall)).nonempty
  -- Refine the translated open set at the translated representative.
  obtain ⟨B, hB, hgb, hsub⟩ := (isBasis_countableBasis G).exists_subset_of_mem_open
    (show g * b ∈ (fun a => g * a) '' U from ⟨b, hb, rfl⟩) (isOpenMap_mul_left g U hu)
  let V : countableBasis G := ⟨B, hB⟩
  have hw : inclusion subset_closure (g • q G x b) ∈ W V := by
    apply (hg V).mp
    refine ⟨g * b, hgb, ?_⟩
    exact congrArg (inclusion subset_closure) (q_mul x g b)
  have hc := (continuous_inclusion (subset_closure (s := orbit G x))).comp
    (continuous_const_smul g)
  obtain ⟨n, hn⟩ := ((hc.continuousAt.tendsto.comp hlim).eventually
    ((hW V).eventually_mem hw)).exists
  obtain ⟨a, ha, he⟩ := (hgs n V).mpr hn
  obtain ⟨c, hc', rfl⟩ := hsub ha
  have eq : q G x (g * c) = g • s n :=
    (IsEmbedding.inclusion subset_closure).injective he
  rw [q_mul] at eq
  exact hs n ⟨c, hc', MulAction.injective g eq⟩

theorem openness (x : X) :
    (IsGδ (orbit G x) ↔ ¬ IsMeagre (univ : Set (orbit G x))) ∧
    (¬ IsMeagre (univ : Set (orbit G x)) ↔
      IsOpenMap (rangeFactorization fun g : G => g • x)) := by
  have h₁ : IsGδ (orbit G x) → ¬ IsMeagre (univ : Set (orbit G x)) := by
    intro h
    have := (C01_01.polish_subspace_iff _).mpr h
    exact not_isMeagre_of_isOpen isOpen_univ ⟨q G x 1, trivial⟩
  have h₂ := open_of_nonmeagre (G := G) x
  have h₃ : IsOpenMap (q G x) → IsGδ (orbit G x) := by
    intro h
    apply (C01_01.polish_subspace_iff _).mp
    exact OpenImage.polishOpenImage (q G x)
      ((continuous_id.smul continuous_const).subtype_mk _) h rangeFactorization_surjective
  exact ⟨⟨h₁, h₃ ∘ h₂⟩, ⟨h₂, h₁ ∘ h₃⟩⟩

end PC2D1.FND06.Effros
