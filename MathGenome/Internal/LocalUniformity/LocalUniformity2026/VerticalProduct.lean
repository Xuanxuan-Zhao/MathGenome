import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.VerticalProduct
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Net
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ResultV
import Mathlib.LinearAlgebra.Basis.Prod
import Batteries.Tactic.OpenPrivate

open scoped BigOperators Manifold ContDiff
open Manifold

namespace LocalUniformity.VerticalProduct

open VerticalProductSpec FiniteModelsSpec
noncomputable section

universe u v u' v'

set_option backward.isDefEq.respectTransparency false

open private exp_one_of_zero upper_set_tail leftTag rightTag left_sorted right_sorted from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Net
open private mem_tail_iff_coords from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis
open private quotientDistance_nonneg quotientDistance_le chainDistance_nonneg
  chainDistance_le_stepCost chainDistance_triangle from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private local instance productCharts (G : NilpotentLieGroup.{u,v})
    (H : NilpotentLieGroup.{u',v'}) : ChartedSpace (G.Model × H.Model) (G.G × H.G) :=
  prodChartedSpace G.Model G.G H.Model H.G

theorem exponential : exponentialStatement.{u,v,u',v'} := by
  intro G H X
  let P := productGroup G H
  let e (V : P.Algebra) : P.G := (G.exp V.1, H.exp V.2)
  suffices he : P.IsExponential e from congrFun ((ExpDerivative.exponential P).2 e he).symm X
  have hG := (ExpDerivative.exponential G).1
  have hH := (ExpDerivative.exponential H).1
  constructor
  · exact Prod.ext hG.1 hH.1
  intro V
  change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, G.Model × H.Model) 1
    (fun t : ℝ => (G.exp (t • V.1), H.exp (t • V.2))) ∧ _
  refine ⟨by rw [modelWithCornersSelf_prod]; exact (hG.2 V.1).1.prodMk (hH.2 V.2).1, ?_⟩
  intro t
  let g := G.exp (t • V.1)
  let h := H.exp (t • V.2)
  let I := 𝓘(ℝ, G.Model)
  let J := 𝓘(ℝ, H.Model)
  let W := (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1
  have dg : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s : ℝ => G.exp (s • V.1)) t :=
    (hG.2 V.1).1.contMDiffAt.mdifferentiableAt (by simp)
  have dh : MDifferentiableAt 𝓘(ℝ, ℝ) J (fun s : ℝ => H.exp (s • V.2)) t :=
    (hH.2 V.2).1.contMDiffAt.mdifferentiableAt (by simp)
  have dl : MDifferentiableAt I I (fun x : G.G => g * x) 1 :=
    (contMDiff_mul_left (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have dr : MDifferentiableAt J J (fun y : H.G => h * y) 1 :=
    (contMDiff_mul_left (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, G.Model × H.Model)
    (fun s : ℝ => (G.exp (s • V.1), H.exp (s • V.2))) t) W =
    (mfderiv 𝓘(ℝ, G.Model × H.Model) 𝓘(ℝ, G.Model × H.Model)
      (Prod.map (fun x : G.G => g * x) (fun y : H.G => h * y)) (1, 1)) V
  rw [modelWithCornersSelf_prod, mfderiv_prodMk dg dh, mfderiv_prodMap dl dr]
  exact Prod.ext ((hG.2 V.1).2 t) ((hH.2 V.2).2 t)

private theorem product_adjoint (G : NilpotentLieGroup.{u,v}) (H : NilpotentLieGroup.{u',v'}) (g : G.G) (h : H.G)
    (Y : (productGroup G H).Algebra) :
    ExpDerivative.adjoint (productGroup G H) (g,h) Y =
      (ExpDerivative.adjoint G g Y.1, ExpDerivative.adjoint H h Y.2) := by
  let I := 𝓘(ℝ, G.Model)
  let J := 𝓘(ℝ, H.Model)
  have dg : MDifferentiableAt I I (fun z : G.G => g * z * g⁻¹) 1 :=
    ((contMDiff_const.mul contMDiff_id).mul contMDiff_const : ContMDiff I I ∞ _)
      |>.contMDiffAt.mdifferentiableAt (by simp)
  have dh : MDifferentiableAt J J (fun z : H.G => h * z * h⁻¹) 1 :=
    ((contMDiff_const.mul contMDiff_id).mul contMDiff_const : ContMDiff J J ∞ _)
      |>.contMDiffAt.mdifferentiableAt (by simp)
  change (mfderiv 𝓘(ℝ, G.Model × H.Model) 𝓘(ℝ, G.Model × H.Model)
    (Prod.map (fun z : G.G => g * z * g⁻¹) (fun z : H.G => h * z * h⁻¹)) (1, 1)) Y = _
  rw [modelWithCornersSelf_prod, mfderiv_prodMap dg dh]
  rfl

theorem bracket : bracketStatement.{u,v,u',v'} := by
  intro G H X Y
  let P := productGroup G H
  have hp := ExpDerivative.hasDerivAt_adjoint_exp_zero P X Y
  have hg := ExpDerivative.hasDerivAt_adjoint_exp_zero G X.1 Y.1
  have hh := ExpDerivative.hasDerivAt_adjoint_exp_zero H X.2 Y.2
  have hfun : (fun t : ℝ => (show P.Model from ExpDerivative.adjoint P (P.exp (t • X)) Y)) =
      fun t : ℝ => (ExpDerivative.adjoint G (G.exp (t • X.1)) Y.1,
        ExpDerivative.adjoint H (H.exp (t • X.2)) Y.2) := by
    funext t
    change ExpDerivative.adjoint P ((productGroup G H).exp (t • X)) Y = _
    rw [exponential G H, product_adjoint]
    rfl
  rw [hfun] at hp
  have hj : HasDerivAt (fun t : ℝ =>
      ((show G.Model from ExpDerivative.adjoint G (G.exp (t • X.1)) Y.1),
        (show H.Model from ExpDerivative.adjoint H (H.exp (t • X.2)) Y.2)))
      ((show G.Model from LieAlgebra.ad ℝ G.Algebra X.1 Y.1),
        (show H.Model from LieAlgebra.ad ℝ H.Algebra X.2 Y.2)) 0 :=
    HasDerivAt.prodMk (F := G.Model) (G := H.Model) hg hh
  exact hp.unique hj

private noncomputable def filtrationRank {k d : ℕ} (A : Model.{u,v} k d) (j : Fin d) : ℕ :=
  letI := Classical.decPred (fun i => A.basis.basis j ∈ A.space.lieLayer i)
  Nat.findGreatest (fun i => A.basis.basis j ∈ A.space.lieLayer i) k

private theorem rank_iff {k d : ℕ} (A : Model.{u,v} k d) (j : Fin d) {i : ℕ}
    (hi : i ≤ k) : i ≤ filtrationRank A j ↔ A.basis.basis j ∈ A.space.lieLayer i := by
  classical
  constructor
  · intro h
    by_cases h0 : filtrationRank A j = 0
    · obtain rfl : i = 0 := by omega
      change A.group.exp (A.basis.basis j) ∈ A.space.layer 0
      simp [A.space.layer_zero]
    · exact A.space.decreasing h (Nat.findGreatest_of_ne_zero (P := fun n => A.basis.basis j ∈ A.space.lieLayer n) rfl h0)
  · exact Nat.le_findGreatest (P := fun n => A.basis.basis j ∈ A.space.lieLayer n) hi

private theorem rank_mono {k d : ℕ} (A : Model.{u,v} k d) : Monotone (filtrationRank A) := by
  classical
  intro a b hab
  have hka : filtrationRank A a ≤ k := Nat.findGreatest_le (P := fun n => A.basis.basis a ∈ A.space.lieLayer n) k
  apply (rank_iff A b hka).mpr
  have ha := (rank_iff A a hka).mp le_rfl
  obtain ⟨q, _, hq⟩ := A.basis.adapted_tail (filtrationRank A a)
  rw [hq] at ha ⊢
  have ha' : q ≤ a.val := by
    by_contra h'
    have := (mem_tail_iff_coords A.basis.basis q _).mp ha a (by omega)
    simp at this
  exact Submodule.subset_span ⟨b, ha'.trans hab, rfl⟩

private theorem merge_ranks {j k d e : ℕ} (A : Model.{u,v} j d) (B : Model.{u',v'} k e) :
    ∃ σ : Fin (d + e) ≃ (Fin d ⊕ Fin e),
      Monotone (Sum.elim (filtrationRank A) (filtrationRank B) ∘ σ) ∧
      StrictMono (fun i => σ.symm (Sum.inl i)) ∧
      StrictMono (fun i => σ.symm (Sum.inr i)) := by
  let w := Sum.elim (filtrationRank A) (filtrationRank B)
  let ix : Fin d ⊕ Fin e ≃ Fin (d + e) := finSumFinEquiv
  let key (i : Fin d ⊕ Fin e) := toLex (w i, ix i)
  have hkey : Function.Injective key := fun i j h =>
    ix.injective (congrArg (fun z => (ofLex z).2) h)
  let T := Set.range key
  let e' : (Fin d ⊕ Fin e) ≃ T := Equiv.ofInjective key hkey
  let : Fintype T := Fintype.ofEquiv (Fin d ⊕ Fin e) e'
  have hcard : Fintype.card T = d + e := (Fintype.card_congr e').symm.trans (by simp)
  let o := Fintype.orderIsoFinOfCardEq T hcard
  let σ := o.toEquiv.trans e'.symm
  have hval (i : Fin (d + e)) : (o i : ℕ ×ₗ Fin (d + e)) = key (σ i) := by
    have h := e'.apply_symm_apply (o i)
    exact (congrArg Subtype.val h).symm
  have hkeyord (i j : Fin (d + e)) : key (σ i) < key (σ j) ↔ i < j := by
    rw [← hval, ← hval]
    exact o.lt_iff_lt
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro i j hij
    rcases hij.lt_or_eq with hlt | rfl
    · exact (Prod.Lex.toLex_lt_toLex'.mp ((hkeyord i j).mpr hlt)).1
    · exact le_rfl
  · intro i j hij
    rw [← hkeyord, σ.apply_symm_apply, σ.apply_symm_apply]
    apply Prod.Lex.toLex_lt_toLex'.mpr
    exact ⟨rank_mono A hij.le, fun _ => hij⟩
  · intro i j hij
    rw [← hkeyord, σ.apply_symm_apply, σ.apply_symm_apply]
    apply Prod.Lex.toLex_lt_toLex'.mpr
    refine ⟨rank_mono B hij.le, fun _ => ?_⟩
    change d + i.val < d + j.val
    omega

private theorem layer_mem_support {k d : ℕ} (A : Model.{u,v} k d) (i : ℕ) (x : A.group.Algebra) :
    x ∈ A.space.lieLayer i ↔
      ∀ j : Fin d, ¬ i ≤ filtrationRank A j → A.basis.basis.repr x j = 0 := by
  classical
  obtain ⟨q, hq, h⟩ := A.basis.adapted_tail i
  have H (j : Fin d) : q ≤ j.val ↔ A.basis.basis j ∈ A.space.lieLayer i := by
    rw [h]
    change q ≤ j.val ↔ A.basis.basis j ∈ basisTail (fun l => A.basis.basis l) q
    rw [mem_tail_iff_coords A.basis.basis]
    constructor
    · intro hj l hl
      have hne : j ≠ l := fun he => by subst l; omega
      simp [hne]
    · intro hj
      by_contra hn
      have hh := hj j (by omega)
      simp at hh
  have H' (j : Fin d) : i ≤ filtrationRank A j ↔ A.basis.basis j ∈ A.space.lieLayer i := by
    by_cases hi : i ≤ k
    · exact rank_iff A j hi
    · have hr : filtrationRank A j ≤ k := Nat.findGreatest_le (P := fun n => A.basis.basis j ∈ A.space.lieLayer n) k
      have hn : ¬ i ≤ filtrationRank A j := by omega
      simp only [hn, false_iff]
      intro hj
      change A.group.exp (A.basis.basis j) ∈ A.space.layer i at hj
      rw [A.space.trivial i (by omega), Subgroup.mem_bot, ← exp_one_of_zero A.group] at hj
      exact A.basis.basis.ne_zero j ((Bch.diffeomorphism A.group).1.injective hj)
  rw [h]
  change x ∈ basisTail (fun l => A.basis.basis l) q ↔ _
  rw [mem_tail_iff_coords A.basis.basis]
  exact forall_congr' fun j => by rw [H', ← H, not_le]

private theorem left_prod {α β : Type} {G : Type v} [Monoid G]
    (l : List (α ⊕ β)) (a : α → G) :
    (l.map (Sum.elim a (fun _ => 1))).prod = ((l.filterMap leftTag).map a).prod := by
  induction l with
  | nil => rfl
  | cons t l ih => cases t <;> simp [leftTag, ih]

private theorem right_prod {α β : Type} {G : Type v} [Monoid G]
    (l : List (α ⊕ β)) (b : β → G) :
    (l.map (Sum.elim (fun _ => 1) b)).prod = ((l.filterMap rightTag).map b).prod := by
  induction l with
  | nil => rfl
  | cons t l ih => cases t <;> simp [rightTag, ih]

/-- Merge by layer depth while keeping the original order inside each factor. -/
private theorem product_basis {j k l d e : ℕ} (A : Model.{u,v} j d) (B : Model.{u',v'} k e)
    (hj : j ≤ l) (hk : k ≤ l)
    (M : ℝ) (hM : 1 ≤ M) (hA : A.basis.structureConstantsHeightAtMost M)
    (hB : B.basis.structureConstantsHeightAtMost M) :
    ∃ V : AdaptedIntegralBasis (productSpace A.space B.space hj hk) (d + e),
      ∃ σ : Fin (d + e) ≃ (Fin d ⊕ Fin e),
      V.structureConstantsHeightAtMost M ∧
      (∀ X : (productGroup A.group B.group).Algebra, ∀ i,
        V.basis.repr X (σ.symm i) =
          Sum.elim (fun s => A.basis.basis.repr X.1 s) (fun s => B.basis.basis.repr X.2 s) i) ∧
      ∀ g : (productGroup A.group B.group).G,
        ‖A.basis.orderedChart g.1‖ ≤ ‖V.orderedChart g‖ ∧
        ‖B.basis.orderedChart g.2‖ ≤ ‖V.orderedChart g‖ := by
  classical
  let P := productGroup A.group B.group
  let a := A.basis.basis
  let b := B.basis.basis
  obtain ⟨σ, hσ, hleft, hright⟩ := merge_ranks A B
  let w := Sum.elim (filtrationRank A) (filtrationRank B) ∘ σ
  let V : Module.Basis (Fin (d + e)) ℝ P.Algebra := (a.prod b).reindex σ.symm
  have hrepr (x : P.Algebra) (j : Fin d ⊕ Fin e) :
      V.repr x (σ.symm j) = Sum.elim (fun i => a.repr x.1 i) (fun i => b.repr x.2 i) j := by
    have hh := (a.prod b).repr_reindex_apply (x : A.group.Algebra × B.group.Algebra) σ.symm (σ.symm j)
    change V.repr x (σ.symm j) = (a.prod b).repr x (σ (σ.symm j)) at hh
    rw [σ.apply_symm_apply] at hh
    exact hh.trans (by cases j <;> rfl)
  have hv (j : Fin d ⊕ Fin e) :
      V (σ.symm j) = Sum.elim (fun i => (a i, 0)) (fun i => (0, b i)) j := by
    have hh := (a.prod b).reindex_apply σ.symm (σ.symm j)
    change V (σ.symm j) = (a.prod b) (σ (σ.symm j)) at hh
    rw [σ.apply_symm_apply] at hh
    refine hh.trans ?_
    cases j <;> apply Prod.ext <;> simp
  let E := orderedExponential (N := P) (fun i => V i)
  let EA := orderedExponential (fun i => a i)
  let EB := orderedExponential (fun i => b i)
  have hE (x : Fin (d + e) → ℝ) :
      E x = (EA (fun i => x (σ.symm (Sum.inl i))), EB (fun i => x (σ.symm (Sum.inr i)))) := by
    have hsplit (j : Fin d ⊕ Fin e) :
        P.exp (x (σ.symm j) • V (σ.symm j)) =
          Sum.elim (fun i => (A.group.exp (x (σ.symm (Sum.inl i)) • a i), 1))
            (fun i => (1, B.group.exp (x (σ.symm (Sum.inr i)) • b i))) j := by
      change (productGroup A.group B.group).exp _ = _
      rw [exponential A.group B.group, hv]
      cases j with
      | inl i =>
        change (A.group.exp (x (σ.symm (.inl i)) • a i), B.group.exp (x (σ.symm (.inl i)) • 0)) = _
        simp [exp_one_of_zero]
      | inr i =>
        change (A.group.exp (x (σ.symm (.inr i)) • 0), B.group.exp (x (σ.symm (.inr i)) • b i)) = _
        simp [exp_one_of_zero]
    let f (j : Fin d ⊕ Fin e) := P.exp (x (σ.symm j) • V (σ.symm j))
    have hh : E x = ((List.ofFn σ).map f).prod := by
      unfold E orderedExponential
      rw [List.map_ofFn]
      congr 1
      apply congrArg List.ofFn
      funext i
      simp [f]
    apply Prod.ext
    · change (MonoidHom.fst A.group.G B.group.G) (E x) = _
      rw [hh, ← List.prod_map_hom]
      have hf : (fun j => (MonoidHom.fst A.group.G B.group.G) (f j)) =
          Sum.elim (fun i => A.group.exp (x (σ.symm (Sum.inl i)) • a i)) (fun _ => 1) := by
        funext j
        change (P.exp (x (σ.symm j) • V (σ.symm j))).1 = _
        rw [hsplit]
        cases j <;> rfl
      change ((List.ofFn σ).map (fun j => (MonoidHom.fst A.group.G B.group.G) (f j))).prod = _
      rw [hf, left_prod, left_sorted σ hleft, List.map_ofFn]
      rfl
    · change (MonoidHom.snd A.group.G B.group.G) (E x) = _
      rw [hh, ← List.prod_map_hom]
      have hf : (fun j => (MonoidHom.snd A.group.G B.group.G) (f j)) =
          Sum.elim (fun _ => 1) (fun i => B.group.exp (x (σ.symm (Sum.inr i)) • b i)) := by
        funext j
        change (P.exp (x (σ.symm j) • V (σ.symm j))).2 = _
        rw [hsplit]
        cases j <;> rfl
      change ((List.ofFn σ).map (fun j => (MonoidHom.snd A.group.G B.group.G) (f j))).prod = _
      rw [hf, right_prod, right_sorted σ hright, List.map_ofFn]
      rfl
  have hBij : Function.Bijective E := by
    constructor
    · intro x y h
      rw [hE, hE, Prod.mk.injEq] at h
      have h₁ := A.basis.bijective.injective h.1
      have h₂ := B.basis.bijective.injective h.2
      funext j
      obtain ⟨i, rfl⟩ := σ.symm.surjective j
      cases i
      · exact congrFun h₁ _
      · exact congrFun h₂ _
    · rintro ⟨g,h⟩
      obtain ⟨x, hx⟩ := A.basis.bijective.surjective g
      obtain ⟨y, hy⟩ := B.basis.bijective.surjective h
      refine ⟨Sum.elim x y ∘ σ, ?_⟩
      rw [hE]
      simp [show EA x = g from hx, show EB y = h from hy]
  have hInt : Set.range (fun z : Fin (d + e) → ℤ => E (fun j => (z j : ℝ))) =
      ((productSpace A.space B.space hj hk).lattice : Set P.G) := by
    ext g
    constructor
    · rintro ⟨z, rfl⟩
      change E (fun j => (z j : ℝ)) ∈ _
      rw [hE]
      have h₁ : EA (fun i => (z (σ.symm (.inl i)) : ℝ)) ∈ A.space.lattice :=
        SetLike.mem_coe.mp (A.basis.integral ▸ ⟨fun i => z (σ.symm (.inl i)), rfl⟩)
      have h₂ : EB (fun i => (z (σ.symm (.inr i)) : ℝ)) ∈ B.space.lattice :=
        SetLike.mem_coe.mp (B.basis.integral ▸ ⟨fun i => z (σ.symm (.inr i)), rfl⟩)
      exact ⟨h₁, h₂⟩
    · intro hg
      change g.1 ∈ A.space.lattice ∧ g.2 ∈ B.space.lattice at hg
      obtain ⟨x, hx⟩ : g.1 ∈ Set.range (fun z : Fin d → ℤ => EA (fun j => (z j : ℝ))) := by
        rw [A.basis.integral]; exact hg.1
      obtain ⟨y, hy⟩ : g.2 ∈ Set.range (fun z : Fin e → ℤ => EB (fun j => (z j : ℝ))) := by
        rw [B.basis.integral]; exact hg.2
      refine ⟨Sum.elim x y ∘ σ, ?_⟩
      change E (fun j => ((Sum.elim x y (σ j) : ℤ) : ℝ)) = g
      rw [hE]
      exact Prod.ext (by simpa using hx) (by simpa using hy)
  have htail (n : ℕ) : ∃ l ≤ d, ∃ r ≤ e, ∀ x : P.Algebra,
      x ∈ basisTail (fun j => V j) n ↔
        x.1 ∈ basisTail (fun j => a j) l ∧ x.2 ∈ basisTail (fun j => b j) r := by
    obtain ⟨l, hl, hleft'⟩ := upper_set_tail (fun i => n ≤ (σ.symm (Sum.inl i)).val)
      (fun i j h hij => hij.trans (hleft.monotone h))
    obtain ⟨r, hr, hright'⟩ := upper_set_tail (fun i => n ≤ (σ.symm (Sum.inr i)).val)
      (fun i j h hij => hij.trans (hright.monotone h))
    refine ⟨l, hl, r, hr, fun x => ?_⟩
    erw [mem_tail_iff_coords V n x, mem_tail_iff_coords a l x.1, mem_tail_iff_coords b r x.2]
    constructor
    · intro h
      exact ⟨fun i hi => by
        have hh := h (σ.symm (Sum.inl i)) (by simpa only [← not_le, hleft'] using hi)
        simpa only [hrepr, Sum.elim_inl] using hh,
        fun i hi => by
          have hh := h (σ.symm (Sum.inr i)) (by simpa only [← not_le, hright'] using hi)
          simpa only [hrepr, Sum.elim_inr] using hh⟩
    · rintro ⟨ha,hb⟩ i hi
      obtain ⟨j,rfl⟩ := σ.symm.surjective i
      rw [hrepr]
      cases j with
      | inl j => exact ha j (by simpa only [← not_le, hleft'] using hi)
      | inr j => exact hb j (by simpa only [← not_le, hright'] using hi)
  let W : AdaptedIntegralBasis (productSpace A.space B.space hj hk) (d + e) :=
    { basis := V
      bijective := hBij
      integral := hInt
      ideal_tail := fun n x z hz => by
        obtain ⟨l,_,r,_,h⟩ := htail n
        obtain ⟨h₁,h₂⟩ := (h z).mp hz
        apply (h _).mpr
        rw [bracket A.group B.group]
        exact ⟨A.basis.ideal_tail l _ _ h₁, B.basis.ideal_tail r _ _ h₂⟩
      adapted_tail := fun i => by
        obtain ⟨n,hn,h⟩ := upper_set_tail (fun j => i ≤ w j)
          (fun a b hab ha => ha.trans (hσ hab))
        refine ⟨n, hn, ?_⟩
        ext x
        change (productGroup A.group B.group).exp x ∈ (A.space.layer i).prod (B.space.layer i) ↔ _
        rw [exponential A.group B.group]
        change (x.1 ∈ A.space.lieLayer i ∧ x.2 ∈ B.space.lieLayer i) ↔ _
        erw [layer_mem_support A i x.1, layer_mem_support B i x.2]
        change _ ↔ x ∈ basisTail (fun j => V j) n
        rw [mem_tail_iff_coords V]
        constructor
        · rintro ⟨ha,hb⟩ j hj
          have hn' : ¬ i ≤ w j := fun h' => hj.not_ge ((h j).mp h')
          obtain ⟨l,rfl⟩ := σ.symm.surjective j
          rw [hrepr]
          have h' : ¬ i ≤ Sum.elim (filtrationRank A) (filtrationRank B) l := by
            simpa [w, Function.comp_def] using hn'
          cases l with
          | inl l => exact ha l h'
          | inr l => exact hb l h'
        · intro hz
          constructor
          · intro j hj
            simpa only [hrepr, Sum.elim_inl] using hz (σ.symm (Sum.inl j)) (by
              rw [← not_le, ← h]; simpa [w, Function.comp_def] using hj)
          · intro j hj
            simpa only [hrepr, Sum.elim_inr] using hz (σ.symm (Sum.inr j)) (by
              rw [← not_le, ← h]; simpa [w, Function.comp_def] using hj) }
  refine ⟨W, σ, ?_, hrepr, fun g => ?_⟩
  · have h0 : RationalEntryHeightAtMost 0 M := ⟨0, by simp, by simpa [rationalHeight] using hM⟩
    intro i j l
    obtain ⟨i, rfl⟩ := σ.symm.surjective i
    obtain ⟨j, rfl⟩ := σ.symm.surjective j
    obtain ⟨l, rfl⟩ := σ.symm.surjective l
    change RationalEntryHeightAtMost (V.repr ⁅V (σ.symm i), V (σ.symm j)⁆ (σ.symm l)) M
    rw [hrepr, bracket A.group B.group, hv, hv]
    have hA1 (v : A.group.Algebra) : LieAlgebra.ad ℝ A.group.Algebra v 0 = 0 := by simp only [map_zero]
    have hB1 (v : B.group.Algebra) : LieAlgebra.ad ℝ B.group.Algebra v 0 = 0 := by simp only [map_zero]
    cases i <;> cases j <;> cases l <;>
      simp only [Sum.elim_inl, Sum.elim_inr, hA1, hB1, map_zero, LinearMap.zero_apply, Finsupp.zero_apply] <;>
      first | exact h0 | exact hA _ _ _ | exact hB _ _ _
  · have hg : E (W.orderedChart g) = g := W.orderedChart.symm_apply_apply g
    rw [hE] at hg
    have hg₁ := A.basis.bijective.injective ((congrArg Prod.fst hg).trans
      (A.basis.orderedChart.symm_apply_apply g.1).symm)
    have hg₂ := B.basis.bijective.injective ((congrArg Prod.snd hg).trans
      (B.basis.orderedChart.symm_apply_apply g.2).symm)
    rw [← hg₁, ← hg₂]
    exact ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun i => norm_le_pi_norm (W.orderedChart g) (σ.symm (Sum.inl i))),
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun i => norm_le_pi_norm (W.orderedChart g) (σ.symm (Sum.inr i)))⟩


private theorem projection_distance
    {G : NilpotentLieGroup.{u,v}} {H : NilpotentLieGroup.{u',v'}} {k l d e : ℕ} {A : FilteredNilmanifold G k}
    {B : FilteredNilmanifold H l} (V : AdaptedIntegralBasis A d)
    (W : AdaptedIntegralBasis B e) (f : G.G →* H.G) (hf : ∀ x ∈ A.lattice, f x ∈ B.lattice)
    (h : ∀ x, ‖W.orderedChart (f x)‖ ≤ ‖V.orderedChart x‖)
    (π : A.Quotient → B.Quotient)
    (hπ : ∀ x, π (QuotientGroup.mk x) = QuotientGroup.mk (f x))
    (x y : A.Quotient) :
    W.quotientDistance (π x) (π y) ≤
      V.quotientDistance x y := by
  have hstep (x y : G.G) : W.chainDistance (f x) (f y) ≤ V.stepCost x y := by
    refine (chainDistance_le_stepCost W _ _).trans ?_
    simpa only [AdaptedIntegralBasis.stepCost, map_mul, map_inv] using
      min_le_min (h (x * y⁻¹)) (h (y * x⁻¹))
  have hcost (s : List G.G) (x y : G.G) :
      W.chainDistance (f x) (f y) ≤ V.chainCost x s y := by
    induction s generalizing x with
    | nil => exact hstep x y
    | cons z s ih =>
      exact (chainDistance_triangle W (f x) (f z) (f y)).trans
        (add_le_add (hstep x z) (ih z))
  have hchain (x y : G.G) :
      W.chainDistance (f x) (f y) ≤ V.chainDistance x y :=
    le_ciInf (fun s => hcost s x y)
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective y
  let costs := {r : ℝ | ∃ s t : G.G,
    (QuotientGroup.mk s : A.Quotient) = x ∧
    (QuotientGroup.mk t : A.Quotient) = y ∧ r = V.chainDistance s t}
  have hne : costs.Nonempty := ⟨V.chainDistance a b, a, b, ha, hb, rfl⟩
  change _ ≤ sInf costs
  apply le_csInf hne
  rintro _ ⟨a', b', rfl, rfl, rfl⟩
  rw [hπ, hπ]
  exact (quotientDistance_le W _ _).trans (hchain _ _)


theorem basis : basisStatement.{u,v,u',v'} := by
  intro j k l d e A B hj hk M hM hA hB
  obtain ⟨V, σ, hV, hc, hf⟩ := product_basis A B hj hk M hM hA hB
  refine ⟨V, σ, hV, hc, fun x y => ⟨?_, ?_⟩⟩
  · exact projection_distance V A.basis (MonoidHom.fst A.group.G B.group.G)
      (fun _ h => h.1) (fun z => (hf z).1) (firstCoset hj hk) (fun _ => rfl) x y
  · exact projection_distance V B.basis (MonoidHom.snd A.group.G B.group.G)
      (fun _ h => h.2) (fun z => (hf z).2) (secondCoset hj hk) (fun _ => rfl) x y

private def padCoefficients {G : NilpotentLieGroup.{u,v}} {j l : ℕ}
    {A : FilteredNilmanifold G j} (p : A.AdaptedPolynomial) (i : Fin (l + 1)) :
    G.Algebra := if hi : i.val < j + 1 then p.coefficient ⟨i.val, hi⟩ else 0

private theorem pad_mem {G : NilpotentLieGroup.{u,v}} {j l : ℕ}
    {A : FilteredNilmanifold G j} (p : A.AdaptedPolynomial) (i : Fin (l + 1)) :
    padCoefficients p i ∈ A.lieLayer i := by
  unfold padCoefficients
  split
  · rename_i hi
    exact p.mem_layer ⟨i.val, hi⟩
  · change G.exp 0 ∈ A.layer i
    rw [exp_one_of_zero]
    exact Subgroup.one_mem _

private theorem pad_sum {G : NilpotentLieGroup.{u,v}} {j l : ℕ}
    {A : FilteredNilmanifold G j} (p : A.AdaptedPolynomial) (hj : j ≤ l) (t : ℝ) :
    (∑ i : Fin (l + 1), t ^ i.val • padCoefficients p i) =
      ∑ i : Fin (j + 1), t ^ i.val • p.coefficient i := by
  let c (i : ℕ) : G.Algebra := t ^ i •
    (if hi : i < j + 1 then p.coefficient ⟨i, hi⟩ else 0)
  have hc (i : Fin (j + 1)) : c i = t ^ i.val • p.coefficient i := by
    simp only [c, dite_eq_left i.isLt, Fin.eta]
  change (∑ i : Fin (l + 1), c i) = _
  simp_rw [← hc]
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hj))
  intro i _ hi
  simp only [c, dite_eq_right (fun h => hi (Finset.mem_range.mpr h)), smul_zero]

private theorem adapted_product {G : NilpotentLieGroup.{u,v}} {H : NilpotentLieGroup.{u',v'}}
    {j k l : ℕ} {A : FilteredNilmanifold G j} {B : FilteredNilmanifold H k}
    (hj : j ≤ l) (hk : k ≤ l) (f : A.AdaptedPolynomial) (g : B.AdaptedPolynomial) :
    (productSpace A B hj hk).IsAdapted
      (fun t => (FilteredLieGroup.AdaptedPolynomial.eval f t,
        FilteredLieGroup.AdaptedPolynomial.eval g t)) := by
  let p : (productSpace A B hj hk).AdaptedPolynomial :=
    ⟨fun i => (padCoefficients f i, padCoefficients g i), fun i => by
      change (productGroup G H).exp (padCoefficients f i, padCoefficients g i) ∈ (A.layer i).prod (B.layer i)
      rw [exponential G H]
      exact ⟨pad_mem f i, pad_mem g i⟩⟩
  refine ⟨p, ?_⟩
  funext t
  simp only [FilteredLieGroup.AdaptedPolynomial.eval, exponential G H]
  apply Prod.ext
  · apply congrArg G.exp
    change (LinearMap.fst ℝ G.Algebra H.Algebra) (∑ i : Fin (l + 1),
      t ^ i.val • (padCoefficients f i, padCoefficients g i)) = _
    rw [map_sum]
    exact pad_sum f hj t
  · apply congrArg H.exp
    change (LinearMap.snd ℝ G.Algebra H.Algebra) (∑ i : Fin (l + 1),
      t ^ i.val • (padCoefficients f i, padCoefficients g i)) = _
    rw [map_sum]
    exact pad_sum g hk t

universe a b

private def lipConstants {G : NilpotentLieGroup.{u,v}} {k d : ℕ} {A : FilteredNilmanifold G k}
    (V : AdaptedIntegralBasis A d) (F : A.Quotient → ℂ) : Set ℝ :=
  {c | 0 ≤ c ∧ ∀ x y, ‖F x - F y‖ ≤ c * V.quotientDistance x y}

private theorem leastLip {G : NilpotentLieGroup.{u,v}} {k d : ℕ} {A : FilteredNilmanifold G k}
    (V : AdaptedIntegralBasis A d) (F : A.Quotient → ℂ) (h : V.LipschitzObservable F) :
    sInf (lipConstants V F) ∈ lipConstants V F := by
  have he : (lipConstants V F).Nonempty := h
  refine ⟨le_csInf he (fun _ hz => hz.1), fun x y => ?_⟩
  rcases (quotientDistance_nonneg V x y).eq_or_lt with hd | hd
  · obtain ⟨c, hc⟩ := he
    simpa [← hd] using hc.2 x y
  · apply (div_le_iff₀ hd).mp
    exact le_csInf he (fun z hz => (div_le_iff₀ hd).mpr (hz.2 x y))

private theorem observable_product
    {G : NilpotentLieGroup.{u,v}} {H : NilpotentLieGroup.{u',v'}}
    {P : NilpotentLieGroup.{a,b}} {j k l d e m : ℕ}
    {A : FilteredNilmanifold G j} {B : FilteredNilmanifold H k} {X : FilteredNilmanifold P l}
    (U : AdaptedIntegralBasis X m) (V : AdaptedIntegralBasis A d) (W : AdaptedIntegralBasis B e)
    {p : X.Quotient → A.Quotient} {q : X.Quotient → B.Quotient}
    (hp : ∀ x y, V.quotientDistance (p x) (p y) ≤ U.quotientDistance x y)
    (hq : ∀ x y, W.quotientDistance (q x) (q y) ≤ U.quotientDistance x y)
    (F : A.Quotient → ℂ) (J : B.Quotient → ℂ)
    (hF : V.LipschitzObservable F) (hJ : W.LipschitzObservable J)
    (hF₁ : ∀ x, ‖F x‖ ≤ 1) (hJ₁ : ∀ x, ‖J x‖ ≤ 1) :
    let H := fun x => F (p x) * J (q x)
    U.LipschitzObservable H ∧ (∀ x, ‖H x‖ ≤ 1) ∧
      U.lipschitzNorm H ≤ V.lipschitzNorm F + W.lipschitzNorm J := by
  intro H
  let c := sInf (lipConstants V F)
  let e := sInf (lipConstants W J)
  have hc := leastLip V F hF
  have he := leastLip W J hJ
  have hce : c + e ∈ lipConstants U H := by
    refine ⟨add_nonneg hc.1 he.1, fun x y => ?_⟩
    have ha : H x - H y = (F (p x) - F (p y)) * J (q x) +
        F (p y) * (J (q x) - J (q y)) := by dsimp [H]; ring
    rw [ha]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    rw [add_mul]
    apply add_le_add
    · exact (mul_le_of_le_one_right (norm_nonneg _) (hJ₁ _)).trans
        ((hc.2 _ _).trans (mul_le_mul_of_nonneg_left (hp x y) hc.1))
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hF₁ _)).trans
        ((he.2 _ _).trans (mul_le_mul_of_nonneg_left (hq x y) he.1))
  have hunit (x : X.Quotient) : ‖H x‖ ≤ 1 := by
    rw [show H x = F (p x) * J (q x) from rfl, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hJ₁ _)).trans (hF₁ _)
  refine ⟨⟨c + e, hce⟩, hunit, ?_⟩
  have hLip : sInf (lipConstants U H) ≤ c + e :=
    csInf_le ⟨0, fun _ hz => hz.1⟩ hce
  have hsup : (⨆ x, ‖H x‖) ≤ ⨆ x, ‖F x‖ := by
    apply ciSup_le
    intro x
    refine (show ‖H x‖ ≤ ‖F (p x)‖ by
      rw [show H x = F (p x) * J (q x) from rfl, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hJ₁ _)).trans ?_
    exact le_ciSup ⟨1, Set.forall_mem_range.mpr hF₁⟩ (p x)
  have hJ0 : 0 ≤ ⨆ x, ‖J x‖ :=
    (norm_nonneg (J (QuotientGroup.mk 1))).trans
      (le_ciSup ⟨1, Set.forall_mem_range.mpr hJ₁⟩ (QuotientGroup.mk 1))
  change (⨆ x, ‖H x‖) + sInf (lipConstants U H) ≤
    ((⨆ x, ‖F x‖) + c) + ((⨆ x, ‖J x‖) + e)
  linarith

private theorem conjugate_observable {j d : ℕ}
    (A : Model.{u,v} j d) (M : ℝ) (F : A.space.Quotient → ℂ) (hF : Observable A M F) :
    Observable A M (fun x => conjugate (F x)) := by
  have he (x y : A.space.Quotient) :
      ‖conjugate (F x) - conjugate (F y)‖ = ‖F x - F y‖ := by
    rw [conjugate, conjugate, ← star_sub, norm_star]
  have hu (x : A.space.Quotient) : ‖conjugate (F x)‖ = ‖F x‖ := norm_star _
  exact ⟨fun x => (hu x).trans_le (hF.1 x),
    by simpa only [AdaptedIntegralBasis.LipschitzObservable, he] using hF.2.1,
    by simpa only [AdaptedIntegralBasis.lipschitzNorm, he, hu] using hF.2.2⟩

private theorem product_line {G : NilpotentLieGroup.{u,v}} {H : NilpotentLieGroup.{u',v'}}
    {j k l : ℕ} {A : FilteredNilmanifold G j} {B : FilteredNilmanifold H k}
    (hj : j ≤ l) (hk : k ≤ l) (Z : G.Algebra) (m : ℤ)
    (F : A.Quotient → ℂ) (J : B.Quotient → ℂ) (hZ : HasCentralFrequency A Z m F) :
    HasCentralFrequency (productSpace A B hj hk) (Z, 0) m (productObservable hj hk F J) := by
  refine ⟨⟨fun h => hZ.1.1 (congrArg Prod.fst h), ?_, ?_⟩, ?_⟩
  · intro Y
    rw [bracket G H]
    exact Prod.ext (hZ.1.2.1 Y.1) (by simp)
  · intro t
    change (productGroup G H).exp (t • (Z, 0)) ∈ (A.lattice.prod B.lattice) ↔ _
    rw [exponential G H]
    change (G.exp (t • Z), H.exp (t • (0 : H.Algebra))) ∈ (A.lattice.prod B.lattice) ↔ _
    rw [smul_zero, exp_one_of_zero]
    exact ⟨fun h => (hZ.1.2.2 t).mp h.1, fun h => ⟨(hZ.1.2.2 t).mpr h, B.lattice.one_mem⟩⟩
  · intro t x
    obtain ⟨⟨x,y⟩, rfl⟩ := QuotientGroup.mk_surjective x
    rw [exponential G H]
    have e : H.exp (t • (0 : H.Algebra)) = 1 := by rw [smul_zero, exp_one_of_zero]
    change F (QuotientGroup.mk (G.exp (t • Z) * x)) *
      conjugate (J (QuotientGroup.mk (H.exp (t • (0 : H.Algebra)) * y))) =
        additivePhase ((m : ℝ) * t) * (F (QuotientGroup.mk x) * conjugate (J (QuotientGroup.mk y)))
    rw [e, one_mul, ← mul_assoc]
    exact congrArg (fun z => z * conjugate (J (QuotientGroup.mk y)))
      (hZ.2 t (QuotientGroup.mk x))

theorem factorization : factorizationStatement.{u,v,u',v'} := by
  intro l
  obtain ⟨C, hV⟩ := ResultV.progression.{max u u', max v v'} l
  refine ⟨C, ?_⟩
  intro j k d e A B hj hk T a Z m F J f g M δ r q n I R L W h D Q
  intro hM hδ hδ' hq hn hA hB hF hJ hLine hlen hmean hI hR hlength hoffset
  let P := productGroup A.group B.group
  obtain ⟨V, σ, hs, hc, hdist⟩ := basis (l := l) A B hj hk M (by linarith) hA hB
  let U := productObservable hj hk F J
  have hJ' := conjugate_observable B M J hJ
  obtain ⟨hLip, _, hNorm⟩ :=
    observable_product V A.basis B.basis (fun x y => (hdist x y).1)
      (fun x y => (hdist x y).2) F (fun x => conjugate (J x))
      hF.2.1 hJ'.2.1 hF.1 hJ'.1
  have hnrm : V.lipschitzNorm U ≤ 2 * M := hNorm.trans (by linarith [hF.2.2, hJ'.2.2])
  let i : T →ₗ[ℝ] P.Algebra := (LinearMap.inl ℝ A.group.Algebra B.group.Algebra).comp T.subtype
  have hi : Function.Injective i :=
    fun x y e => Subtype.ext (congrArg Prod.fst e)
  let i' := LinearEquiv.ofInjective i hi
  let T' := LinearMap.range i
  let a' : Module.Basis (Fin 1) ℝ T' := a.map i'
  obtain ⟨hfreq, hm, hmM, ha⟩ := hLine
  have hLine' : ResultVSpec.LineData V T' a' (i' Z) m U (2 * M) := by
    refine ⟨product_line hj hk (Z : A.group.Algebra) m F J hfreq, hm,
      hmM.trans (by linarith), ?_⟩
    intro s
    obtain ⟨s, rfl⟩ := σ.symm.surjective s
    rw [hc]
    cases s with
    | inl s =>
      obtain ⟨c, hc, hcM⟩ := ha s
      exact ⟨c, hc, hcM.trans (by linarith)⟩
    | inr s =>
      change RationalEntryHeightAtMost (B.basis.basis.repr (0 : B.group.Algebra) s) (2 * M)
      rw [map_zero, Finsupp.zero_apply]
      exact ⟨0, by simp, by simp [rationalHeight]; linarith⟩
  obtain ⟨p, hp⟩ : W.IsAdapted h := adapted_product hj hk f g
  change FilteredNilmanifold.AdaptedPolynomial.eval W p = h at hp
  have hmean' : δ ≤ ‖ResultVSpec.progressionMean U
      (FilteredNilmanifold.AdaptedPolynomial.eval W p) r q n‖ := by
    rw [hp]
    exact hmean
  obtain ⟨S, ε, w, γ, hS, he, hw, hγ, hfac, hwS, hmiss, _⟩ :=
    hV P (d + e) n W V T' a' (i' Z) m U p (2 * M) δ r q
      (by linarith) hδ hδ' hq (fun a b c => by
        obtain ⟨x, hx, hh⟩ := hs a b c
        exact ⟨x, hx, hh.trans (by linarith)⟩) hLip hnrm hLine' hlen hmean'
  have hQ : 0 ≤ Q := (Real.exp_pos _).le
  -- Only the normalized variables change when moving to the full grid.
  have hL : 0 < L := mul_pos (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hn)
  have heI : V.smoothOn ε I (SubstituteSpec.smoothBound l Q R) := by
    simpa only [one_mul, add_zero] using
      (Substitute.smooth_affine V ε ⟨r, L⟩ I Q R 1 0 he hQ hR hI
        (by simpa only [one_mul, abs_of_pos (div_pos hI hL)] using hlength)
        (by simpa only [one_mul, add_zero] using hoffset))
  refine ⟨V, σ, S, ε, w, γ, hs, hc, hS, he, heI, hw, hγ, ?_, hwS, ?_⟩
  · rw [← hp]
    exact hfac
  · intro X hX
    have hX' : P.exp (i' X : T') ∈ S := by
      change P.exp ((X : A.group.Algebra), 0) ∈ S
      simpa only [P, exponential A.group B.group, exp_one_of_zero] using hX
    have h0 := hmiss (i' X) hX'
    change P.exp ((X : A.group.Algebra), 0) = 1 at h0
    rw [exponential A.group B.group] at h0
    exact congrArg Prod.fst h0

end

end LocalUniformity.VerticalProduct
