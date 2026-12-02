import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.HomomorphismImages
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CyclicObstruction
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Absorption

/-! The cyclic obstruction used in the proof of CS15 and its projected subalgebras. -/

namespace TopicsUA.CSP

open UniversalAlgebra

universe s u

variable {S : Signature.{s}} {A : Type u} {p m n k : ℕ}
  {M : Algebra S A} {R : Set (Fin p → A)}

/-- The finite idempotent obstruction considered in the smallest-counterexample proof. -/
abbrev IsCyclicObstruction (M : Algebra S A) [Finite A] (R : Set (Fin p → A)) : Prop :=
  CyclicObstructionSpec.Obstruction M R

/-- Read a consecutive block, wrapping around the end of the word. -/
def cyclicBlock (k : Fin p) (h : n ≤ p) (a : Fin p → A) : Fin n → A :=
  fun i => a (finCycle k (Fin.castLE h i))

/-- The tuples that occur as length-`n` prefixes of words in `R`. -/
def cyclicPrefix (R : Set (Fin p → A)) (h : n ≤ p) : Set (Fin n → A) :=
  {b | ∃ a ∈ R, ∀ i, b i = a (Fin.castLE h i)}

theorem cyclicPrefix_isSubuniverse
    (hR : IsSubuniverse (Algebra.pi (fun _ : Fin p => M)) R) (h : n ≤ p) :
    IsSubuniverse (Algebra.pi (fun _ : Fin n => M)) (cyclicPrefix R h) := by
  classical
  intro σ b hb
  change ∀ j, ∃ a ∈ R, ∀ i, b j i = a (Fin.castLE h i) at hb
  choose a ha hba using hb
  exact ⟨_, hR σ a ha, fun i => congrArg (M.op σ) (funext fun j => hba j i)⟩

/-- The coordinatewise operations restricted to the actual prefix projection. -/
def cyclicPrefixAlgebra (hR : IsSubuniverse (Algebra.pi (fun _ : Fin p => M)) R)
    (h : n ≤ p) : Algebra S (cyclicPrefix R h) :=
  (cyclicPrefix_isSubuniverse hR h).algebra

theorem cyclicShift_mem
    (hR : ∀ ⦃a : Fin p → A⦄, a ∈ R → (a ∘ finRotate p) ∈ R)
    (k : Fin p) {a : Fin p → A} (ha : a ∈ R) : a ∘ finCycle k ∈ R := by
  rw [finCycle_eq_finRotate_iterate]
  induction k.val with
  | zero => exact ha
  | succ j ih => simpa only [Function.iterate_succ, Function.comp_assoc] using hR ih

theorem cyclicBlock_image_eq_prefix
    (hR : ∀ ⦃a : Fin p → A⦄, a ∈ R → (a ∘ finRotate p) ∈ R)
    (h : n ≤ p) (k : Fin p) :
    cyclicBlock k h '' R = cyclicPrefix R h := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a ∘ finCycle k, cyclicShift_mem hR k ha, fun _ => rfl⟩
  · rintro ⟨a, ha, hba⟩
    have := k.neZero
    refine ⟨a ∘ finCycle (-k), cyclicShift_mem hR (-k) ha, funext fun i => ?_⟩
    simpa [cyclicBlock, add_assoc] using (hba i).symm

theorem cyclicPrefix_nonempty (hR : R.Nonempty) (h : n ≤ p) :
    (cyclicPrefix R h).Nonempty := by
  obtain ⟨a, ha⟩ := hR
  exact ⟨_, a, ha, fun _ => rfl⟩

@[simp]
theorem cyclicPrefix_full (R : Set (Fin p → A)) :
    cyclicPrefix R (le_refl p) = R := by
  ext b
  constructor
  · rintro ⟨a, ha, hba⟩
    have : b = a := funext hba
    rwa [this]
  · intro hb
    exact ⟨b, hb, fun _ => rfl⟩

/-- Taking an internal consecutive block of prefixes gives the full shorter prefix set. -/
theorem cyclicPrefix_subblock
    (hR : ∀ ⦃a : Fin p → A⦄, a ∈ R → (a ∘ finRotate p) ∈ R)
    (hm : m ≤ p) (hkn : k + n ≤ m) (hn : 0 < n) :
    (fun (a : Fin m → A) (i : Fin n) => a (Fin.castLE hkn (Fin.natAdd k i))) ''
      cyclicPrefix R hm = cyclicPrefix R (by omega : n ≤ p) := by
  let start : Fin p := ⟨k, by omega⟩
  have hindex (i : Fin n) :
      Fin.castLE hm (Fin.castLE hkn (Fin.natAdd k i)) =
        finCycle start (Fin.castLE (by omega : n ≤ p) i) := by
    apply Fin.ext
    change k + i.val = (i.val + k) % p
    rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  rw [← cyclicBlock_image_eq_prefix hR (show n ≤ p by omega) start]
  ext b
  constructor
  · rintro ⟨c, ⟨a, ha, hca⟩, rfl⟩
    refine ⟨a, ha, funext fun i => ?_⟩
    exact (congrArg a (hindex i)).symm.trans (hca _).symm
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun j => a (Fin.castLE hm j), ⟨a, ha, fun _ => rfl⟩,
      funext fun i => congrArg a (hindex i)⟩

theorem IsCyclicObstruction.nonempty_carrier [Finite A] (hR : IsCyclicObstruction M R) :
    Nonempty A := by
  obtain ⟨a, _⟩ := hR.nonempty
  exact ⟨a ⟨0, hR.prime.pos⟩⟩

theorem IsCyclicObstruction.coordinate_surjective [Finite A] (hR : IsCyclicObstruction M R)
    (i : Fin p) : Function.Surjective (fun a : R => a.val i) := by
  let f := Hom.piProj (fun _ : Fin p => M) i
  have hclosed := f.isSubuniverse_image hR.subuniverse
  have hfull : f '' R = Set.univ := by
    by_contra hproper
    obtain ⟨a, ha⟩ := hR.nonempty
    exact hR.no_proper_subalgebra hclosed hproper ha (fun j => by
      have := i.neZero
      exact ⟨_, cyclicShift_mem hR.rotate_mem (j - i) ha, by simp [f]⟩)
  intro b
  have hb : b ∈ f '' R := hfull ▸ Set.mem_univ b
  obtain ⟨a, ha, hab⟩ := hb
  exact ⟨⟨a, ha⟩, hab⟩

theorem IsCyclicObstruction.prefix_coordinate_surjective [Finite A] (hR : IsCyclicObstruction M R)
    (h : n ≤ p) (i : Fin n) : Function.Surjective (fun a : cyclicPrefix R h => a.val i) := by
  intro b
  obtain ⟨a, hab⟩ := hR.coordinate_surjective (Fin.castLE h i) b
  exact ⟨⟨_, a.val, a.property, fun _ => rfl⟩, hab⟩

theorem IsCyclicObstruction.prefix_one [Finite A] (hR : IsCyclicObstruction M R)
    (h : 1 ≤ p) : cyclicPrefix R h = Set.univ := by
  apply Set.eq_univ_of_forall
  intro a
  obtain ⟨b, hb⟩ := hR.prefix_coordinate_surjective h 0 (a 0)
  have hba : b.val = a := funext fun i => Subsingleton.elim i 0 ▸ hb
  exact hba ▸ b.property

/-- Evaluation identifies the one-coordinate prefix algebra with the original algebra. -/
theorem IsCyclicObstruction.prefix_one_iso [Finite A] (hR : IsCyclicObstruction M R)
    (h : 1 ≤ p) :
    ∃ e : AlgIso (cyclicPrefixAlgebra hR.subuniverse h) M, ∀ a, e a = a.val 0 := by
  let f : Hom (cyclicPrefixAlgebra hR.subuniverse h) M :=
    (Hom.piProj (fun _ : Fin 1 => M) 0).comp (cyclicPrefix_isSubuniverse hR.subuniverse h).inclusion
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hab
  exact ⟨f.toAlgIso ⟨hinj, hR.prefix_coordinate_surjective h 0⟩, fun _ => rfl⟩

/-- A rectangle that is contained in the prefix and is minimal absorbing in its algebra. -/
def IsCyclicPrefixRectangle (hR : IsSubuniverse (Algebra.pi (fun _ : Fin p => M)) R)
    (h : n ≤ p) (I : Fin n → Set A) : Prop :=
  (∀ a : Fin n → A, (∀ i, a i ∈ I i) → a ∈ cyclicPrefix R h) ∧
    IsMinimalAbsorber (cyclicPrefixAlgebra hR h) {a | ∀ i, a.val i ∈ I i}

/-- The first induction invariant in CS15, for the power of a single minimal absorber. -/
def CyclicPrefixDiagonalInvariant (hR : IsSubuniverse (Algebra.pi (fun _ : Fin p => M)) R)
    (h : n ≤ p) : Prop :=
  ∃ I : Set A, IsMinimalAbsorber M I ∧ IsCyclicPrefixRectangle hR h (fun _ => I)

/-- The second induction invariant in CS15, for arbitrary products that meet the prefix. -/
def CyclicPrefixRectangleInvariant (hR : IsSubuniverse (Algebra.pi (fun _ : Fin p => M)) R)
    (h : n ≤ p) : Prop :=
  ∀ I : Fin n → Set A, (∀ i, IsMinimalAbsorber M (I i)) →
    (∃ a ∈ cyclicPrefix R h, ∀ i, a i ∈ I i) → IsCyclicPrefixRectangle hR h I

/-- Split the next longer prefix into its initial prefix and its last entry. -/
def cyclicPrefixExtension (R : Set (Fin p → A)) (h : n + 1 ≤ p) :
    Set (cyclicPrefix R (Nat.le_trans (Nat.le_succ n) h) × A) :=
  {z | ∃ a ∈ cyclicPrefix R h, (∀ i : Fin n, a i.castSucc = z.1.val i) ∧
    a (Fin.last n) = z.2}

theorem cyclicPrefixExtension_mem_iff (R : Set (Fin p → A)) (h : n + 1 ≤ p)
    (z : cyclicPrefix R (Nat.le_trans (Nat.le_succ n) h) × A) :
    z ∈ cyclicPrefixExtension R h ↔ Fin.snoc z.1.val z.2 ∈ cyclicPrefix R h := by
  constructor
  · rintro ⟨a, ha, hleft, hlast⟩
    have hinit : Fin.init a = z.1.val := funext hleft
    rwa [← hinit, ← hlast, Fin.snoc_init_self]
  · intro hz
    exact ⟨_, hz, Fin.snoc_castSucc _ _, Fin.snoc_last _ _⟩

theorem cyclicPrefixExtension_compatible
    (hR : IsSubuniverse (Algebra.pi (fun _ : Fin p => M)) R) (h : n + 1 ≤ p) :
    IsCompatibleRelation (cyclicPrefixAlgebra hR (Nat.le_trans (Nat.le_succ n) h)) M
      (cyclicPrefixExtension R h) := by
  classical
  intro σ z hz
  change ∀ j, ∃ a ∈ cyclicPrefix R h, (∀ i : Fin n, a i.castSucc = (z j).1.val i) ∧
    a (Fin.last n) = (z j).2 at hz
  choose a ha hleft hlast using hz
  exact ⟨_, cyclicPrefix_isSubuniverse hR h σ a ha,
    fun i => congrArg (M.op σ) (funext fun j => hleft j i),
    congrArg (M.op σ) (funext hlast)⟩

theorem IsCyclicObstruction.prefixExtension_subdirect [Finite A] (hR : IsCyclicObstruction M R)
    (h : n + 1 ≤ p) : IsSubdirect (cyclicPrefixExtension R h) := by
  apply (isSubdirect_iff _).2
  constructor
  · rintro ⟨a, b, hb, hab⟩
    let c (i : Fin (n + 1)) := b (Fin.castLE h i)
    exact ⟨c (Fin.last n), c, ⟨b, hb, fun _ => rfl⟩, fun i => (hab i).symm, rfl⟩
  · intro b
    obtain ⟨⟨a, c, hc, hac⟩, hab⟩ := hR.prefix_coordinate_surjective h (Fin.last n) b
    exact ⟨⟨Fin.init a, c, hc, fun i => hac i.castSucc⟩,
      a, ⟨c, hc, hac⟩, fun _ => rfl, hab⟩

/-- The endpoint pairs of length-`n+1` prefixes. -/
def cyclicEndpointPairs (R : Set (Fin p → A)) (h : n + 1 ≤ p) : Set (A × A) :=
  {z | ∃ a ∈ cyclicPrefix R h, a 0 = z.1 ∧ a (Fin.last n) = z.2}

/-- The endpoint pairs with one witnessing prefix whose interior lies in `I`. -/
def cyclicRestrictedEndpointPairs (R : Set (Fin p → A)) (h : n + 1 ≤ p)
    (I : Set A) : Set (A × A) :=
  {z | ∃ a ∈ cyclicPrefix R h, a 0 = z.1 ∧ a (Fin.last n) = z.2 ∧
    ∀ i : Fin (n + 1), 0 < i.val → i.val < n → a i ∈ I}

theorem cyclicRestrictedEndpointPairs_subset (R : Set (Fin p → A)) (h : n + 1 ≤ p)
    (I : Set A) : cyclicRestrictedEndpointPairs R h I ⊆ cyclicEndpointPairs R h := by
  rintro _ ⟨a, ha, hfirst, hlast, _⟩
  exact ⟨a, ha, hfirst, hlast⟩

@[simp]
theorem cyclicRestrictedEndpointPairs_univ (R : Set (Fin p → A)) (h : n + 1 ≤ p) :
    cyclicRestrictedEndpointPairs R h Set.univ = cyclicEndpointPairs R h := by
  apply Set.Subset.antisymm (cyclicRestrictedEndpointPairs_subset R h Set.univ)
  rintro _ ⟨a, ha, hfirst, hlast⟩
  exact ⟨a, ha, hfirst, hlast, fun _ _ _ => Set.mem_univ _⟩

theorem cyclicRestrictedEndpointPairs_compatible {I : Set A}
    (hR : IsSubuniverse (Algebra.pi (fun _ : Fin p => M)) R)
    (hI : IsSubuniverse M I) (h : n + 1 ≤ p) :
    IsCompatibleRelation M M (cyclicRestrictedEndpointPairs R h I) := by
  classical
  intro σ z hz
  change ∀ j, ∃ a ∈ cyclicPrefix R h, a 0 = (z j).1 ∧ a (Fin.last n) = (z j).2 ∧
    ∀ i : Fin (n + 1), 0 < i.val → i.val < n → a i ∈ I at hz
  choose a ha hfirst hlast hinside using hz
  exact ⟨_, cyclicPrefix_isSubuniverse hR h σ a ha, congrArg (M.op σ) (funext hfirst),
    congrArg (M.op σ) (funext hlast), fun i hi hn => hI σ _ fun j => hinside j i hi hn⟩

theorem cyclicEndpointPairs_compatible
    (hR : IsSubuniverse (Algebra.pi (fun _ : Fin p => M)) R) (h : n + 1 ≤ p) :
    IsCompatibleRelation M M (cyclicEndpointPairs R h) := by
  rw [← cyclicRestrictedEndpointPairs_univ]
  exact cyclicRestrictedEndpointPairs_compatible hR (fun _ _ _ => Set.mem_univ _) h

theorem IsCyclicObstruction.endpointPairs_subdirect [Finite A] (hR : IsCyclicObstruction M R)
    (h : n + 1 ≤ p) : IsSubdirect (cyclicEndpointPairs R h) := by
  apply (isSubdirect_iff _).2
  constructor
  · intro b
    obtain ⟨a, ha⟩ := hR.prefix_coordinate_surjective h 0 b
    exact ⟨a.val (Fin.last n), a.val, a.property, ha, rfl⟩
  · intro b
    obtain ⟨a, ha⟩ := hR.prefix_coordinate_surjective h (Fin.last n) b
    exact ⟨a.val 0, a.val, a.property, rfl, ha⟩

end TopicsUA.CSP
