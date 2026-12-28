import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BReindex
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BDisjoint

noncomputable section
namespace JointTopology.Bundles
namespace DisjointSlots
open Reindex TopologicalSpace
universe u v w
variable {G : Type u} {X : Type w} {H : Type v}

def weights (t : unitInterval) (x y : EG G) :=
  (1 - t.val) • x.weight + t.val • y.weight

lemma total (t : unitInterval) (x y : EG G) :
    (weights t x y).sum (fun _ a => a) = 1 := by
  unfold weights
  rw [Finsupp.sum_add_index' (by intros; rfl) (by intros; rfl),
    Finsupp.sum_smul_index (by intros; rfl), Finsupp.sum_smul_index (by intros; rfl)]
  simp only [Finsupp.sum, ← Finset.mul_sum, x.total, y.total, mul_one, sub_add_cancel]

lemma active (t : unitInterval) (x y : EG G) (i : ℕ+) (h : 0 < weights t x y i) :
    0 < x.weight i ∨ 0 < y.weight i := by
  by_contra! a
  simp [weights, a.1.antisymm (x.nonneg i), a.2.antisymm (y.nonneg i)] at h

def mix (t : unitInterval) (x y : EG G) : EG G where
  weight := weights t x y
  nonneg i := add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (x.nonneg i))
    (mul_nonneg t.property.1 (y.nonneg i))
  total := total t x y
  label i h := if a : 0 < x.weight i then x.label i a
    else y.label i ((active t x y i h).resolve_left a)

def apart (x y : EG G) := ∀ i, 0 < x.weight i → ¬ 0 < y.weight i

lemma left (t : unitInterval) (x y : EG G) (i : ℕ+) (h : 0 < (mix t x y).weight i)
    (a : 0 < x.weight i) : (mix t x y).label i h = x.label i a := by
  simp [mix, a]

lemma right (t : unitInterval) (x y : EG G) (d : apart x y) (i : ℕ+)
    (h : 0 < (mix t x y).weight i) (a : 0 < y.weight i) :
    (mix t x y).label i h = y.label i a := by
  have n : ¬ 0 < x.weight i := fun b => d i b a
  simp [mix, n]

lemma startMix (x y : EG G) : mix 0 x y = x := by
  apply equal
  · simp [mix, weights]
  · exact left 0 x y

lemma endMix (x y : EG G) (d : apart x y) : mix 1 x y = y := by
  apply equal
  · simp [mix, weights]
  · exact right 1 x y d

variable [TopologicalSpace X] [TopologicalSpace G]

lemma contMix (f g : C(X, EG G)) (d : ∀ x, apart (f x) (g x)) :
    Continuous (fun z : unitInterval × X => mix z.1 (f z.2) (g z.2)) := by
  have cw (i : ℕ+) :
      Continuous (fun z : unitInterval × X => (mix z.1 (f z.2) (g z.2)).weight i) := by
    have ct : Continuous (fun z : unitInterval × X => z.1.val) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ct).mul ((contWeight i).comp
      (f.continuous.comp continuous_snd))).add
        (ct.mul ((contWeight i).comp (g.continuous.comp continuous_snd)))
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨i, (⟨U,hU,rfl⟩ | ⟨V,hV,rfl⟩)⟩
  · exact hU.preimage (cw i)
  have ho : IsOpen {y : EG G | ∃ a, y.label i a ∈ V} :=
    isOpen_generateFrom_of_mem (g := EG.subbasis G) ⟨i,.inr ⟨V,hV,rfl⟩⟩
  have transfer {s r : Set (unitInterval × X)} (o : IsOpen s) (e : s = r) : IsOpen r := e ▸ o
  refine transfer ((isOpen_lt (continuous_const (y := 0)) (cw i)).inter
    ((ho.preimage (f.continuous.comp continuous_snd)).union
      (ho.preimage (g.continuous.comp continuous_snd)))) ?_
  ext ⟨t,x⟩
  constructor
  · rintro ⟨h, (⟨a,b⟩ | ⟨a,b⟩)⟩
    · exact ⟨h, (left t (f x) (g x) i h a).symm ▸ b⟩
    · exact ⟨h, (right t (f x) (g x) (d x) i h a).symm ▸ b⟩
  · rintro ⟨h,b⟩
    refine ⟨h, ?_⟩
    rcases active t (f x) (g x) i h with a|a
    · exact .inl ⟨a, (left t (f x) (g x) i h a) ▸ b⟩
    · exact .inr ⟨a, (right t (f x) (g x) (d x) i h a) ▸ b⟩

variable [Group G]

omit [TopologicalSpace G] in
lemma actMix (t : unitInterval) (x y : EG G) (k : G) :
    mix t ((EG.action G).act x k) ((EG.action G).act y k) =
      (EG.action G).act (mix t x y) k := by
  apply equal
  · rfl
  intro i a b
  by_cases e : 0 < x.weight i <;> simp [mix, EG.action, EG.relabel, e]

variable (φ : H → G) (A : X → H → X)

def eqv (f : C(X, EG G)) := ∀ x h, f (A x h) = (EG.action G).act (f x) (φ h)

lemma bridge (f g : C(X, EG G)) (hf : eqv φ A f) (hg : eqv φ A g)
    (d : ∀ x, apart (f x) (g x)) : f.HomotopicWith g (eqv φ A) := by
  refine ⟨⟨⟨⟨_, contMix f g d⟩, fun x => startMix _ _, fun x => endMix _ _ (d x)⟩, ?_⟩⟩
  intro t x h
  change mix t (f (A x h)) (g (A x h)) = _
  rw [hf x h, hg x h]
  exact actMix _ _ _ _

lemma shift (f : C(X, EG G)) (hf : eqv φ A f) (e : ℕ+ → ℕ+)
    (m : StrictMono e) (p : ∀ i, i ≤ e i) :
    ∃ g : C(X, EG G), f.HomotopicWith g (eqv φ A) ∧ eqv φ A g ∧
      ∀ x i, 0 < (g x).weight i → i ∈ Set.range e := by
  obtain ⟨F,h0,_,hz,_,he⟩ := API.reindexHomotopy G e m p
  have q (t : unitInterval) (x : X) (h : H) :
      F (t, f (A x h)) = (EG.action G).act (F (t, f x)) (φ h) := by
    rw [hf x h, he]
  let g : C(X, EG G) := ⟨fun x => F (1, f x),
    F.continuous.comp (continuous_const.prodMk f.continuous)⟩
  have c : Continuous (fun z : unitInterval × X => F (z.1, f z.2)) :=
    F.continuous.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))
  refine ⟨g, ⟨⟨⟨⟨_, c⟩, fun x => h0 _, fun x => rfl⟩, fun t => q t⟩⟩, q 1, ?_⟩
  intro x i hi
  by_contra hn
  exact hi.ne' (hz (f x) i hn)

def ev (i : ℕ+) : ℕ+ := ⟨2 * i.val, by have hi : 0 < i.val := i.property; omega⟩
def od (i : ℕ+) : ℕ+ := ⟨2 * i.val - 1, by have hi : 0 < i.val := i.property; omega⟩

lemma evMono : StrictMono ev := by
  intro i j h
  change i.val < j.val at h
  change 2 * i.val < 2 * j.val
  omega

lemma evGe (i : ℕ+) : i ≤ ev i := by
  change i.val ≤ 2 * i.val
  omega

lemma odMono : StrictMono od := by
  intro i j h
  change i.val < j.val at h
  change 2 * i.val - 1 < 2 * j.val - 1
  have hi : 0 < i.val := i.property
  omega

lemma odGe (i : ℕ+) : i ≤ od i := by
  change i.val ≤ 2 * i.val - 1
  have hi : 0 < i.val := i.property
  omega

def vertex (G : Type u) [Group G] : EG G where
  weight := Finsupp.single 1 1
  nonneg i := by simp [Finsupp.single_apply]; split <;> simp
  total := Finsupp.sum_single_index (h := fun _ a => a) (by rfl)
  label _ _ := 1

end DisjointSlots

open DisjointSlots

theorem API.equivariantJoinHomotopy : Expected.equivariantJoinHomotopy := by
  intro G _ _ H φ X _ A f g hf hg
  obtain ⟨a,fa,ha,sa⟩ := shift φ A f hf ev evMono evGe
  obtain ⟨b,gb,hb,sb⟩ := shift φ A g hg od odMono odGe
  refine fa.trans ((bridge φ A a b ha hb ?_).trans gb.symm)
  intro x i hi hj
  obtain ⟨j,rfl⟩ := sa x i hi
  obtain ⟨k,e⟩ := sb x _ hj
  have eq : 2 * k.val - 1 = 2 * j.val := congrArg Subtype.val e
  have hk : 0 < k.val := k.property
  omega

theorem API.contractibleJoin : Expected.contractibleJoin := by
  intro G _ _
  apply (contractible_iff_id_nullhomotopic _).mpr
  let φ : Empty → G := Empty.elim
  let A : EG G → Empty → EG G := fun _ => Empty.elim
  have vac (f : C(EG G, EG G)) : eqv φ A f := fun _ h => h.elim
  obtain ⟨a,fa,ha,sa⟩ := shift φ A (ContinuousMap.id _) (vac _) ev evMono evGe
  let b := ContinuousMap.const (EG G) (vertex G)
  have d (x : EG G) : apart (a x) (b x) := by
    intro i hi
    obtain ⟨j,rfl⟩ := sa x i hi
    have ne : (1 : ℕ+) ≠ ev j := by
      intro e
      have eq : 1 = 2 * j.val := congrArg Subtype.val e
      omega
    change ¬ 0 < (Finsupp.single (1 : ℕ+) (1 : ℝ)) (ev j)
    simp [ne]
  obtain ⟨F⟩ := fa.trans (bridge φ A a b ha (vac _) d)
  exact ⟨vertex G, ⟨F.toHomotopy⟩⟩

end JointTopology.Bundles
