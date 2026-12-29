import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FormCounting
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

noncomputable section
open ContinuousLinearMap Module Module.End
open scoped InnerProductSpace ComplexConjugate
namespace JointExpansions.AN19.Spectral
variable {n : ℕ} {p : FormData n} {c : ℝ}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : H →L[ℂ] Space p}

omit [CompleteSpace H] in
lemma ClosedForm.jet (h : ClosedForm p c J) (x : H) : ∃ g, formJet p (J x) g := by
  change J x ∈ formDomain p
  rw [← h.domain]
  exact Set.mem_range_self x

lemma ClosedForm.graph (h : ClosedForm p c J) (u f : Space p) :
    operatorGraph p u f ↔ J (J.adjoint (f + (c : ℂ) • u)) = u := by
  constructor
  · rintro ⟨g,hg,hf⟩
    obtain ⟨x,rfl⟩ := (show u ∈ Set.range J by rw [h.domain]; exact ⟨g,hg⟩)
    apply congrArg J
    apply ext_inner_left ℂ
    intro y
    obtain ⟨r,hr⟩ := h.jet y
    rw [adjoint_inner_right, inner_add_right, inner_smul_right]
    have e := h.metric x y g r hg hr
    rw [hf _ _ hr] at e
    exact e
  · intro he
    let x := J.adjoint (f + (c : ℂ) • u)
    obtain ⟨g,hg⟩ := h.jet x
    have hx : J x = u := he
    refine ⟨g,hx ▸ hg,?_⟩
    intro v r hr
    obtain ⟨y,rfl⟩ := (show v ∈ Set.range J by rw [h.domain]; exact ⟨r,hr⟩)
    have e := h.metric x y g r hg hr
    rw [hx] at e
    unfold hermitian at *
    dsimp only [x] at e
    rw [adjoint_inner_right, inner_add_right, inner_smul_right] at e
    exact add_right_cancel e

lemma ClosedForm.inverse (h : ClosedForm p c J) : Resolvent p c := by
  refine ⟨J.comp J.adjoint, h.compact.comp_clm _, ?_, ?_, ?_, h.graph⟩
  · intro u v he
    have e : J.adjoint u = J.adjoint v := h.inj he
    apply ext_inner_left ℂ
    suffices (fun x => ⟪x,u⟫_ℂ) = (fun x => ⟪x,v⟫_ℂ) from congrFun this
    apply h.dense.equalizer (by fun_prop) (by fun_prop)
    funext x
    simp only [Function.comp_apply, ← adjoint_inner_right J, e]
  · intro u v
    change ⟪J (J.adjoint u),v⟫_ℂ = ⟪u,J (J.adjoint v)⟫_ℂ
    rw [← adjoint_inner_right J, adjoint_inner_left]
  · intro f
    change 0 ≤ (⟪f,J (J.adjoint f)⟫_ℂ).re
    rw [← adjoint_inner_left J]
    rw [inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]

lemma compactBasis (A : H →L[ℂ] H) (hc : IsCompactOperator A) (hs : A.IsSymmetric)
    (hi : Function.Injective A) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ H), ∀ i, ∃ z : ℂ, A (b i) = z • b i := by
  classical
  let V := fun z => eigenspace A.toLinearMap z
  have fd : ∀ z, FiniteDimensional ℂ (V z) := by
    intro z
    by_cases hz : z = 0
    · have hv : V z = ⊥ := by
        apply eq_bot_iff.mpr
        intro x hx
        apply hi
        simpa [hz] using (mem_eigenspace_iff.mp hx)
      rw [hv]
      infer_instance
    exact A.finite_dimensional_eigenspace hc z hz
  let B := fun z => stdOrthonormalBasis ℂ (V z)
  let I := Σ z, Fin (finrank ℂ (V z))
  let v : I → H := fun i => B i.1 i.2
  have ho : Orthonormal ℂ v := by
    constructor
    · exact fun i => (B i.1).orthonormal.1 i.2
    rintro ⟨z,i⟩ ⟨w,j⟩ h
    by_cases he : z = w
    · subst w
      exact (B z).orthonormal.2 (show i ≠ j by rintro rfl; contradiction)
    exact hs.orthogonalFamily_eigenspaces he (B z i) (B w j)
  have hsp : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff, ← A.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs]
    apply Submodule.orthogonal_le
    apply iSup_le
    intro z x hx
    let y : V z := ⟨x,hx⟩
    change (y : H) ∈ _
    rw [← (B z).sum_repr y, Submodule.coe_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
      (show v ⟨z,i⟩ ∈ Set.range v from Set.mem_range_self _))
  refine ⟨I,HilbertBasis.mkOfOrthogonalEqBot ho hsp, fun i => ⟨i.1,?_⟩⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact mem_eigenspace_iff.mp (B i.1 i.2).property

variable {ι : Type}
omit [CompleteSpace H] in
lemma parseval (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖⟪b i,x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
  convert h using 1
  · funext i
    change _ = (⟪x,b i⟫_ℂ * ⟪b i,x⟫_ℂ).re
    rw [← inner_conj_symm x (b i), Complex.conj_mul']
    simp [← Complex.ofReal_pow]
  · simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

lemma ClosedForm.diagonal (h : ClosedForm p c J) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (Space p)) (t : ι → ℝ),
    (∀ i, 0 < t i + c ∧ operatorGraph p (b i) ((t i : ℂ) • b i)) ∧
    ∀ u g, formJet p u g →
      HasSum (fun i => (t i + c) * ‖hermitian u (b i)‖ ^ 2)
        (energy p u g + c * ‖u‖ ^ 2) := by
  let T := J.comp J.adjoint
  have hi : Function.Injective T := by
    intro u v he
    have e : J.adjoint u = J.adjoint v := h.inj he
    apply ext_inner_left ℂ
    suffices (fun x => ⟪x,u⟫_ℂ) = (fun x => ⟪x,v⟫_ℂ) from congrFun this
    apply h.dense.equalizer (by fun_prop) (by fun_prop)
    funext x
    simp only [Function.comp_apply, ← adjoint_inner_right J, e]
  have hs : T.IsSymmetric := by
    intro u v
    change ⟪J (J.adjoint u),v⟫_ℂ = ⟪u,J (J.adjoint v)⟫_ℂ
    rw [← adjoint_inner_right J, adjoint_inner_left]
  obtain ⟨I,b,hb⟩ := compactBasis T (h.compact.comp_clm _) hs hi
  let d := fun i => ‖J.adjoint (b i)‖
  have hd : ∀ i, 0 < d i := by
    intro i
    apply norm_pos_iff.mpr
    intro e
    exact b.orthonormal.ne_zero i (hi (by simp [T,e]))
  have ev : ∀ i, J (J.adjoint (b i)) = ((d i : ℂ)^2) • b i := by
    intro i
    obtain ⟨z,hz⟩ := hb i
    have he := congrArg (fun y => ⟪b i,y⟫_ℂ) hz
    change ⟪b i,J (J.adjoint (b i))⟫_ℂ = ⟪b i,z • b i⟫_ℂ at he
    rw [← adjoint_inner_left J, inner_smul_right, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, b.orthonormal.1] at he
    simp at he
    exact hz.trans (by rw [← he])
  let v := fun i => (d i : ℂ)⁻¹ • J.adjoint (b i)
  have ho : Orthonormal ℂ v := by
    constructor
    · intro i
      simp [v,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hd i),
        show ‖J.adjoint (b i)‖ = d i from rfl, (hd i).ne']
    intro i j hij
    unfold v
    rw [inner_smul_left, inner_smul_right, adjoint_inner_left, ev, inner_smul_right,
      b.orthonormal.2 hij, mul_zero, mul_zero, mul_zero]
  have hsp : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    apply h.inj
    rw [map_zero]
    apply b.repr.injective
    ext i
    rw [map_zero, HilbertBasis.repr_apply_apply]
    have e := (Submodule.mem_orthogonal _ _).mp hx (v i)
      (Submodule.subset_span (Set.mem_range_self i))
    unfold v at e
    rw [inner_smul_left, adjoint_inner_left] at e
    exact (mul_eq_zero.mp e).resolve_left (by simp [(hd i).ne'])
  refine ⟨I,b,fun i => (d i ^ 2)⁻¹ - c, ?_, ?_⟩
  · intro i
    rw [sub_add_cancel, h.graph, ← add_smul, ← Complex.ofReal_add, sub_add_cancel,
      map_smul, map_smul, ev, smul_smul, Complex.ofReal_inv, Complex.ofReal_pow,
      inv_mul_cancel₀ (by simp [(hd i).ne']), one_smul]
    exact ⟨by have := hd i; positivity, rfl⟩
  intro u g hg
  obtain ⟨x,rfl⟩ := (show u ∈ Set.range J by rw [h.domain]; exact ⟨g,hg⟩)
  have e := congrArg Complex.re (h.metric x x g g hg hg)
  simp [hermitian,inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] at e
  unfold energy
  rw [e]
  have hp := parseval (HilbertBasis.mkOfOrthogonalEqBot ho hsp) x
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot] at hp
  convert hp using 1
  funext i
  simp [hermitian,v,inner_smul_left,adjoint_inner_left,Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (hd i), mul_pow]

variable {b : HilbertBasis ι ℂ (Space p)} {t : ι → ℝ}
omit [CompleteSpace H] in
lemma ClosedForm.finiteLow (h : ClosedForm p c J)
    (he : ∀ i, 0 < t i + c ∧ operatorGraph p (b i) ((t i : ℂ) • b i))
    (a : ℝ) : Set.Finite {i | t i ≤ a} := by
  obtain ⟨K,hK,hsub⟩ := h.compact.image_closedBall_subset_compact (Real.sqrt (a+c))
  obtain ⟨s,hs,hcov⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (1/2) (by norm_num)
  have hf : ∀ y ∈ s, Set.Finite {i | dist (b i) y < 1/2} := by
    intro y _
    apply Set.Subsingleton.finite
    intro i hi j hj
    by_contra hne
    have e := @norm_sub_sq ℂ _ _ _ _ (b i) (b j)
    rw [b.orthonormal.1, b.orthonormal.1, b.orthonormal.2 hne, map_zero] at e
    change dist (b i) y < 1/2 at hi
    change dist (b j) y < 1/2 at hj
    have hl : dist (b i) (b j) < 1 := by linarith [dist_triangle_right (b i) (b j) y]
    rw [dist_eq_norm] at hl
    nlinarith [norm_nonneg (b i - b j)]
  apply (hs.biUnion hf).subset
  intro i hi
  have hm : b i ∈ K := by
    obtain ⟨g,hg,hv⟩ := (he i).2
    obtain ⟨x,hx⟩ := (show b i ∈ Set.range J by rw [h.domain]; exact ⟨g,hg⟩)
    apply hsub
    refine ⟨x,Metric.mem_closedBall.mpr ?_,hx⟩
    rw [dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    have eq := h.metric x x g g (hx.symm ▸ hg) (hx.symm ▸ hg)
    rw [hx,hv _ _ hg] at eq
    unfold hermitian at eq
    rw [inner_smul_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
      b.orthonormal.1] at eq
    have er := congrArg Complex.re eq
    simp [← Complex.ofReal_pow] at er
    exact er.ge.trans (add_le_add_left hi c)
  obtain ⟨y,hy,hd⟩ := Set.mem_iUnion₂.mp (hcov hm)
  exact Set.mem_iUnion₂.mpr ⟨y,hy,hd⟩


def modes (b : HilbertBasis ι ℂ H) (s : Finset ι) :=
  Submodule.span ℂ (Set.range fun i : s => b i)

omit [CompleteSpace H] in
lemma modes_dim (B : HilbertBasis ι ℂ H) (s : Finset ι) :
    finrank ℂ (modes B s) = s.card := by
  unfold modes
  exact (finrank_span_eq_card (B.orthonormal.linearIndependent.comp (fun i : s => i.val) Subtype.val_injective)).trans (Fintype.card_coe s)

omit [CompleteSpace H] in
lemma modes_mem (B : HilbertBasis ι ℂ H) (s : Finset ι) (x : H) :
    x ∈ modes B s ↔ ∀ i, i ∉ s → ⟪B i,x⟫_ℂ = 0 := by
  constructor
  · intro hx i hi
    obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
    rw [inner_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [inner_smul_right, B.orthonormal.2 (show i ≠ j.val by rintro rfl; exact hi j.property),
        mul_zero]
  intro hz
  have e := (B.hasSum_repr x).unique (hasSum_sum_of_ne_finset_zero (s := s) (by
    intro i hi
    rw [HilbertBasis.repr_apply_apply,hz i hi,zero_smul]))
  rw [e]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)

lemma multiplicity_eq (hr : Resolvent p c)
    (he : ∀ i, 0 < t i + c ∧ operatorGraph p (b i) ((t i : ℂ) • b i))
    (z : ℝ) (s : Finset ι) (hs : ∀ i, i ∈ s ↔ t i = z) :
    multiplicity p z = s.card := by
  obtain ⟨T,_,_,symm,_,graph⟩ := hr
  suffices eigenSpace p z = modes b s by rw [multiplicity,this,modes_dim]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    have ex := (graph x ((z : ℂ) • x)).mp hx
    rw [← add_smul,map_smul] at ex
    apply (modes_mem b s x).mpr
    intro i hi
    have ei := (graph _ _).mp (he i).2
    rw [← add_smul,map_smul] at ei
    have hn : (t i : ℂ) ≠ z := by exact_mod_cast mt (hs i).mpr hi
    have e : ((t i : ℂ) + c) * ⟪b i,x⟫_ℂ = ((z : ℂ) + c) * ⟪b i,x⟫_ℂ := by
      calc
        _ = ((t i : ℂ) + c) * (((z : ℂ) + c) * ⟪b i,T x⟫_ℂ) := by
          congr 1; rw [← inner_smul_right,ex]
        _ = ((z : ℂ) + c) * (((t i : ℂ) + c) * ⟪T (b i),x⟫_ℂ) := by
          rw [show ⟪T (b i),x⟫_ℂ = _ from symm (b i) x, mul_left_comm]; rfl
        _ = _ := by
          have ee := congrArg (fun y => ⟪y,x⟫_ℂ) ei
          simp only [inner_smul_left,map_add,Complex.conj_ofReal] at ee
          rw [ee]
    exact (mul_eq_zero.mp (by rw [sub_mul, e, sub_self] :
      ((t i : ℂ) + c - (z + (c : ℂ))) * ⟪b i,x⟫_ℂ = 0)).resolve_left
      (sub_ne_zero.mpr (by simpa using hn))
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply Submodule.subset_span
  change operatorGraph p (b i) ((z : ℂ) • b i)
  rw [← (hs i).mp i.property]
  exact (he i).2

lemma count_eq (hr : Resolvent p c)
    (he : ∀ i, 0 < t i + c ∧ operatorGraph p (b i) ((t i : ℂ) • b i))
    (P : ℝ → Prop) [DecidablePred P] (s : Finset ι) (hs : ∀ i, i ∈ s ↔ P (t i)) :
    (∑ᶠ z, if P z then multiplicity p z else 0) = s.card := by
  classical
  have eq : ∀ z, (if P z then multiplicity p z else 0) =
      (s.filter fun i => t i = z).card := by
    intro z
    split_ifs with hz
    · apply multiplicity_eq hr he
      intro i
      simp only [Finset.mem_filter,hs]
      exact and_iff_right_of_imp (fun h => h.symm ▸ hz)
    · symm
      rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
      intro i hi h
      exact hz (h ▸ (hs i).mp hi)
  simp_rw [eq]
  rw [finsum_eq_finsetSum_of_support_subset _ (s := s.image t) ?_,
    Finset.sum_card_fiberwise_eq_card_filter,Finset.filter_true_of_mem (fun i hi =>
      Finset.mem_image_of_mem t hi)]
  intro z hz
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
  obtain ⟨hi,rfl⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hi).1

omit [CompleteSpace H] in
lemma compareEnergy (B : HilbertBasis ι ℂ H) (x : H) (hx : x ≠ 0)
    (f g : ι → ℝ) {u v : ℝ}
    (hf : HasSum (fun i => f i * ‖⟪B i,x⟫_ℂ‖ ^ 2) u)
    (hg : HasSum (fun i => g i * ‖⟪B i,x⟫_ℂ‖ ^ 2) v) :
    ((∀ i, ⟪B i,x⟫_ℂ ≠ 0 → f i ≤ g i) → u ≤ v) ∧
    ((∀ i, ⟪B i,x⟫_ℂ ≠ 0 → f i < g i) → u < v) := by
  have le : (∀ i, ⟪B i,x⟫_ℂ ≠ 0 → f i ≤ g i) →
      ∀ i, f i * ‖⟪B i,x⟫_ℂ‖ ^ 2 ≤ g i * ‖⟪B i,x⟫_ℂ‖ ^ 2 := by
    intro h i
    by_cases e : ⟪B i,x⟫_ℂ = 0
    · simp [e]
    exact mul_le_mul_of_nonneg_right (h i e) (sq_nonneg _)
  refine ⟨fun h => hasSum_le (le h) hf hg, ?_⟩
  intro h
  obtain ⟨i,hi⟩ : ∃ i, ⟪B i,x⟫_ℂ ≠ 0 := by
    by_contra! hz
    apply hx
    apply B.repr.injective
    ext i
    rw [map_zero,HilbertBasis.repr_apply_apply,hz]
    rfl
  exact hasSum_lt (i := i) (le fun j hj => (h j hj).le)
    (mul_lt_mul_of_pos_right (h i hi) (pow_pos (norm_pos_iff.mpr hi) _)) hf hg

omit [CompleteSpace H] in
lemma ClosedForm.maximum (h : ClosedForm p c J)
    (he : ∀ i, 0 < t i + c ∧ operatorGraph p (b i) ((t i : ℂ) • b i))
    (hp : ∀ u g, formJet p u g →
      HasSum (fun i => (t i + c) * ‖hermitian u (b i)‖ ^ 2)
        (energy p u g + c * ‖u‖ ^ 2))
    (a : ℝ) (R : ℝ → ℝ → Prop) (hR : R = (· < ·) ∨ R = (· ≤ ·))
    (s : Finset ι) (hs : ∀ i, i ∈ s ↔ R (t i) a) :
    RayleighMax p R a s.card := by
  classical
  constructor
  · refine ⟨modes b s, ⟨?_,?_⟩, ?_, modes_dim b s⟩
    · rw [← h.domain]
      change modes b s ≤ LinearMap.range J.toLinearMap
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      obtain ⟨g,hg,_⟩ := (he i).2
      change b i ∈ Set.range J
      rw [h.domain]
      exact ⟨g,hg⟩
    · intro u hu hn g hg
      have hl : ∀ i, ⟪b i,u⟫_ℂ ≠ 0 → R (t i) a := by
        intro i hi
        exact (hs i).mp (by_contra fun hz => hi ((modes_mem b s u).mp hu i hz))
      have hcomp := compareEnergy b u hn (fun i => t i + c) (fun _ => a+c)
        (hp u g hg) ((parseval b u).mul_left (a+c))
      rcases hR with rfl|rfl
      · have hw := hcomp.2 fun i hi => add_lt_add_left (hl i hi) c
        dsimp at *
        linarith
      · have hw := hcomp.1 fun i hi => add_le_add_left (hl i hi) c
        dsimp at *
        linarith
    · unfold modes
      exact Module.Finite.span_of_finite ℂ (Set.finite_range _)
  intro S hS
  let L : S →ₗ[ℂ] (s → ℂ) :=
    { toFun := fun u i => ⟪b i,u.val⟫_ℂ
      map_add' := by intros; ext; simp [inner_add_right]
      map_smul' := by intros; ext; simp [inner_smul_right] }
  have hin : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    by_contra hn
    have hn' : u.val ≠ 0 := by simpa using hn
    obtain ⟨g,hg⟩ := hS.1 u.property
    have hq := hS.2 u u.property hn' g hg
    have hl : ∀ i, ⟪b i,u.val⟫_ℂ ≠ 0 → ¬ R (t i) a := by
      intro i hi hr
      exact hi (congrFun hu ⟨i,(hs i).mpr hr⟩)
    have hcomp := compareEnergy b u.val hn' (fun _ => a+c) (fun i => t i + c)
      ((parseval b u.val).mul_left (a+c)) (hp u g hg)
    rcases hR with rfl|rfl
    · have hw := hcomp.1 fun i hi => add_le_add_left (le_of_not_gt (hl i hi)) c
      dsimp at *
      linarith
    · have hw := hcomp.2 fun i hi => add_lt_add_left (lt_of_not_ge (hl i hi)) c
      dsimp at *
      linarith
  refine ⟨FiniteDimensional.of_injective L hin,?_⟩
  simpa only [finrank_pi,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hin

theorem formCounting : Expected.formCounting := by
  intro n p c H _ _ _ J h
  obtain ⟨I,B,t,he,hp⟩ := h.diagonal
  have hf := h.finiteLow he
  refine ⟨h.inverse,⟨I,B,t,he,hf,hp⟩,fun a => ⟨?_,?_⟩⟩
  · have fin : Set.Finite {i | t i < a} :=
      (hf a).subset fun i hi => (show t i < a from hi).le
    have hs : ∀ i, i ∈ fin.toFinset ↔ t i < a := fun i => fin.mem_toFinset
    rw [countBelow,count_eq h.inverse he (fun z => z < a) _ hs]
    exact h.maximum he hp a _ (Or.inl rfl) _ hs
  · have hs : ∀ i, i ∈ (hf a).toFinset ↔ t i ≤ a := fun i => (hf a).mem_toFinset
    rw [countThrough,count_eq h.inverse he (fun z => z ≤ a) _ hs]
    exact h.maximum he hp a _ (Or.inr rfl) _ hs

end JointExpansions.AN19.Spectral
