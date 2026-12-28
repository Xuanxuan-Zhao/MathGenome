import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.EndHomogeneous
import Mathlib.SetTheory.Cardinal.Arithmetic

open Cardinal Order Set
universe u
noncomputable section
namespace JointFoundations.FND03

section
variable {I X C : Type u} [LinearOrder I] [WellFoundedLT I]
  [LinearOrder X] [WellFoundedLT X] (g : Finset X → C)

/- For each prospective endpoint b, recursively take the least point above
the preceding ones that gives the same colors as b. Until the path reaches b,
b itself is a witness. The fallback in step only makes the recursion total. -/
private def choices (b : X) (i : I) (p : Iio i → X) : Set X :=
  {x | (∀ j, p j < x) ∧ ∀ t : Finset (Iio i),
    g (insert x (t.image p)) = g (insert b (t.image p))}

private def step (b : X) (i : I) (p : Iio i → X) : X := by
  classical
  exact if h : (choices g b i p).Nonempty then wellFounded_lt.min _ h else b

private def path (b : X) : I → X :=
  wellFounded_lt.fix (C := fun _ : I => X)
    (fun i ih => step g b i (fun j => ih j.val j.property))

private def prior (b : X) (i : I) : Iio i → X := fun j => path g b j.val

private theorem path_eq (b : X) (i : I) :
    path g b i = step g b i (prior g b i) := by
  unfold path
  rw [WellFounded.fix_eq]
  rfl

private theorem path_first (b : X) (i : I)
    (h : ∀ j < i, path g b j < b) :
    path g b i ∈ choices g b i (prior g b i) ∧ path g b i ≤ b := by
  have hb : b ∈ choices g b i (prior g b i) :=
    ⟨fun j => h j j.property, fun _ => rfl⟩
  rw [path_eq, step, dite_eq_left (show (choices g b i (prior g b i)).Nonempty from ⟨b,hb⟩)]
  exact ⟨wellFounded_lt.min_mem _ _, le_of_not_gt (wellFounded_lt.not_lt_min _ hb)⟩

private def profile (b : X) (i : I) (t : Finset (Iio i)) :=
  g (insert b (t.image (prior g b i)))

-- The profile at i determines all choices through i, including the choice at i.
private theorem agree {b c : X} {i : I} (hb : ∀ k < i, path g b k < b) (h : profile g b i = profile g c i) :
    ∀ j ≤ i, path g b j = path g c j := by
  intro j
  induction j using (wellFounded_lt (α := I)).induction with
  | h j ih =>
    intro hji
    have hp : prior g b j = prior g c j := by
      funext k
      have hk : k.val < j := k.property
      exact ih k.val hk (hk.le.trans hji)
    have hc : choices g b j (prior g b j) = choices g c j (prior g b j) := by
      have he (t : Finset (Iio j)) :
          g (insert b (t.image (prior g b j))) = g (insert c (t.image (prior g b j))) := by
        let e : Iio j → Iio i := fun k => ⟨k, lt_of_lt_of_le k.property hji⟩
        have ht := congrFun h (t.image e)
        unfold profile at ht
        rw [Finset.image_image, Finset.image_image] at ht
        change g (insert b (t.image (prior g b j))) = g (insert c (t.image (prior g c j))) at ht
        rwa [← hp] at ht
      ext x
      simp only [choices, mem_ofPred_eq, he]
    have hn : (choices g b j (prior g b j)).Nonempty :=
      ⟨b, fun k => hb k (lt_of_lt_of_le k.property hji), fun _ => rfl⟩
    rw [path_eq, path_eq g c, ← hp, step, step, dite_eq_left hn,
      dite_eq_left (hc ▸ hn : (choices g c j (prior g b j)).Nonempty)]
    congr 1

end

private theorem countProfiles {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν)
    {C : Type u} (hC : #C ≤ ν) :
    #(Σ i : points ν, Finset (Iio i) → C) ≤ 2 ^ ν := by
  have hμ := hν.trans (cantor ν).le
  rw [mk_sigma]
  refine (sum_le_sum _ (fun _ => 2 ^ ν) ?_).trans ?_
  · intro i
    have hi : #(Finset (Iio i)) ≤ ν := by
      cases finite_or_infinite (Iio i) with
      | inl h =>
        let _ := Fintype.ofFinite (Iio i)
        exact mk_lt_aleph0.le.trans hν
      | inr h =>
        rw [mk_finset_of_infinite]
        apply lt_succ_iff.mp
        simpa only [points, mk_ord_toType] using mk_Iio_lt i (by simp [points])
    rw [mk_arrow, lift_id, lift_id]
    refine (power_le_power_right (hC.trans (cantor ν).le)).trans ?_
    refine (power_le_power_left (ne_of_gt ((aleph0_pos.trans_le hμ))) hi).trans ?_
    rw [← power_mul, mul_eq_self hν]
  · rw [sum_const, lift_id, lift_id, points, mk_ord_toType]
    exact (mul_le_mul_left (succ_le_iff.mpr (cantor ν)) _).trans (mul_eq_self hμ).le

/- If every path reached its endpoint, the first such index and its profile
would encode that endpoint injectively. There are at most 2 ^ ν codes. -/
private theorem goodPath {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν)
    {C : Type u} (hC : #C ≤ ν) (g : Finset (points (2 ^ ν)) → C) :
    ∃ b, ∀ i : points ν, path g b i < b := by
  classical
  by_contra hn
  have fail (b : points (2 ^ ν)) : ∃ i : points ν,
      (∀ j < i, path g b j < b) ∧ path g b i = b := by
    let S := {i : points ν | ¬ path g b i < b}
    have hs : S.Nonempty := by
      by_contra he
      exact hn ⟨b, fun i => by_contra fun hi => he ⟨i,hi⟩⟩
    let i := wellFounded_lt.min S hs
    have hi : ∀ j < i, path g b j < b := by
      intro j hj
      by_contra h
      exact wellFounded_lt.not_lt_min S (show j ∈ S from h) hj
    exact ⟨i, hi, le_antisymm (path_first g b i hi).2
      (le_of_not_gt (wellFounded_lt.min_mem S hs))⟩
  choose k hk using fail
  let code : points (2 ^ ν) → Σ i : points ν, Finset (Iio i) → C :=
    fun b => ⟨k b, profile g b (k b)⟩
  have inj : Function.Injective code := by
    intro b c h
    have he : k b = k c := congrArg Sigma.fst h
    have ht : profile g b (k b) = profile g c (k b) := by
      dsimp only [code] at h
      rw [← he] at h
      exact eq_of_heq (Sigma.mk.inj h).2
    exact (hk b).2.symm.trans ((agree g (hk b).1 ht _ le_rfl).trans (by rw [he, (hk c).2]))
  have h := (mk_le_of_injective inj).trans (countProfiles hν hC)
  rw [points, mk_ord_toType] at h
  exact (lt_succ _).not_ge h

private theorem finiteBeth_ge (κ : Cardinal.{u}) (n : ℕ) : κ ≤ finiteBeth κ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [finiteBeth, Function.iterate_succ_apply']
    exact ih.trans (cantor _).le

theorem endHomogeneous : EndHomogeneousSpec.{u} := by
  classical
  intro κ hκ r hr C hC ν X f
  have hk : κ ≤ ν := finiteBeth_ge _ _
  have hν := hκ.trans hk
  -- Use none off the prescribed arity, even when no default color is given.
  let g (s : Finset X) : Option C := if h : s.card = r then some (f ⟨s,h⟩) else none
  have ho : #(Option C) ≤ ν := by
    rw [mk_option]
    exact (add_le_add_left (hC.trans hk) 1).trans (add_one_eq hν).le
  obtain ⟨b, hb⟩ := goodPath hν ho g
  have hs : StrictMono (path (I := points ν) g b) := by
    intro i j hij
    exact (path_first g b j (fun k _ => hb k)).1.1 ⟨i,hij⟩
  refine ⟨b, path g b, hs, hb, ?_⟩
  intro i s hcard hsub
  have ha : path g b i ∉ s := by
    intro h
    obtain ⟨j,hji,hj⟩ := hsub _ h
    exact (hs hji).ne hj
  have hn : b ∉ s := by
    intro h
    obtain ⟨j,_,hj⟩ := hsub _ h
    exact (hb j).ne hj
  have ca : (insert (path g b i) s).card = r := by
    rw [Finset.card_insert_of_notMem ha, hcard, Nat.sub_add_cancel (Nat.le_of_lt hr)]
  have cb : (insert b s).card = r := by
    rw [Finset.card_insert_of_notMem hn, hcard, Nat.sub_add_cancel (Nat.le_of_lt hr)]
  refine ⟨ca, cb, ?_⟩
  have pre (x : s) : ∃ j : Iio i, prior g b i j = x.val := by
    obtain ⟨j,hj,he⟩ := hsub _ x.property
    exact ⟨⟨j,hj⟩, he⟩
  choose e he using pre
  have him : (s.attach.image e).image (prior g b i) = s := by
    rw [Finset.image_image]
    ext x
    simp only [Finset.mem_image, Function.comp_apply, he, Finset.mem_attach, true_and]
    exact ⟨fun ⟨y,hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x,hx⟩, rfl⟩⟩
  have eqn := (path_first g b i (fun k _ => hb k)).1.2 (s.attach.image e)
  rw [him] at eqn
  simpa only [g, dite_eq_left ca, dite_eq_left cb, Option.some.injEq] using eqn

end JointFoundations.FND03
