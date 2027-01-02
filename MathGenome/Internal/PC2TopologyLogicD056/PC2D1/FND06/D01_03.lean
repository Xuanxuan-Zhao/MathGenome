import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.MinimizeScale
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C05_08

namespace PC2D1.FND06.D01_03
open PC2D1.FND05.SequenceTrees Projective ProjectiveScale Spaces D01_01 Set
universe u v w r
variable {X : Type u} [TopologicalSpace X] [PolishSpace X]
  {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] {n : ℕ+}

private theorem borelLevels [MeasurableSpace X] [BorelSpace X] (n : ℕ+) {A : Set X}
    (h : MeasurableSet A) : delta n A := by
  induction n with
  | one => exact ⟨C02_01.analytic_of_borel h, C02_01.analytic_of_borel h.compl⟩
  | succ n ih => exact promotion n (.inl ih.1)

omit [TopologicalSpace X] [PolishSpace X] in
private theorem intersect {Γ : Set X → Prop}
    (cl : ∀ {A : Bool → Set X}, (∀ i, Γ (A i)) → Γ (⋂ i, A i))
    {S T : Set X} (hs : Γ S) (ht : Γ T) : Γ (S ∩ T) := by
  have e : S ∩ T = ⋂ i : Bool, if i then S else T := by ext; simp [and_comm]
  rw [e]
  apply cl
  intro i
  cases i <;> assumption

/-- Decode on the Borel range. An empty source needs no choice of default value. -/
private theorem imagePi [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y}
    (hf : MeasurableEmbedding f) {A : Set X} (ha : pi n A) : pi n (f '' A) := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    have e : f '' A = ∅ := by ext y; simp
    rw [e]
    exact (borelLevels n MeasurableSet.empty).2
  | inr h =>
    have e : f '' A = range f ∩ hf.invFun ⁻¹' A := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x,rfl⟩, by rwa [mem_preimage, hf.leftInverse_invFun x]⟩
      · rintro ⟨⟨x,rfl⟩,hx⟩
        rw [mem_preimage, hf.leftInverse_invFun x] at hx
        exact mem_image_of_mem f hx
    rw [e]
    exact intersect (Γ := pi n) (fun h => pi_iInter n h)
      (borelLevels n hf.measurableSet_range).2 (pi_preimage n hf.measurable_invFun ha)

theorem uniformPi (hs : Scaled.{u,r} n X) (P : Set (X × Y)) (hp : pi n P) :
    ∃ G, pi n G ∧ IsUniformization P G := by
  borelize X Y
  obtain ⟨g,hg,hj,_⟩ := C05_08.coding Y
  let k : X × Y → X × Baire := fun p => (p.1,g p.2)
  have hk : Measurable k := measurable_fst.prodMk (hg.comp measurable_snd)
  have hi : Function.Injective k := fun _ _ e =>
    Prod.ext (congrArg (fun z : X × Baire => z.1) e) (hj (congrArg Prod.snd e))
  obtain ⟨φ,hφ⟩ := hs _ (imagePi (hk.measurableEmbedding hi) hp)
  obtain ⟨⟨sub,sel⟩,hgph,_⟩ := MinimizeScale.minimize n _ φ hφ
  refine ⟨_,pi_preimage n hk hgph,fun p h => (C05_08.memCode hi).mp (sub h),?_⟩
  rintro x ⟨y,hy⟩
  obtain ⟨b,hb,un⟩ := sel x ⟨g y,mem_image_of_mem k hy⟩
  obtain ⟨q,_,e⟩ := sub hb
  have eg : g q.2 = b := congrArg Prod.snd e
  refine ⟨q.2,?_,fun z hz => hj ((un (g z) hz).trans eg.symm)⟩
  change (x,g q.2) ∈ MinimizeScale.graph φ
  rwa [eg]

/-- Select the pair of output and projection witness before dropping the latter. -/
theorem uniformSigma (hs : Scaled.{u,r} n X) (P : Set (X × Y)) (hp : sigma (n+1) P) :
    ∃ G, sigma (n+1) G ∧ IsUniformization P G := by
  borelize X Y
  obtain ⟨F,hF,rfl⟩ := (sigma_succ n _).mp hp
  let a : X × Y × Baire → (X × Y) × Baire := fun p => ((p.1,p.2.1),p.2.2)
  let b : (X × Y) × Baire → X × Y × Baire := fun p => (p.1.1,p.1.2,p.2)
  have ha : Measurable a := (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  have hb : Measurable b := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  obtain ⟨H,hH,sub,sel⟩ := uniformPi hs _ (pi_preimage n ha hF)
  refine ⟨_,(sigma_succ n _).mpr ⟨b ⁻¹' H,pi_preimage n hb hH,rfl⟩,
    image_mono (fun p h => sub (show b p ∈ H from h)),?_⟩
  rintro x ⟨y,hy⟩
  change (x,y) ∈ Prod.fst '' F at hy
  obtain ⟨⟨p,z⟩,hz,ep⟩ := hy
  change p = (x,y) at ep
  subst p
  obtain ⟨⟨t,s⟩,ht,un⟩ := sel x ⟨(y,z),hz⟩
  refine ⟨t,⟨((x,t),s),ht,rfl⟩,?_⟩
  rintro w ⟨⟨p,d⟩,hd,e⟩
  change p = (x,w) at e
  subst p
  exact congrArg Prod.fst (un (w,d) hd)

/-- Tag the family injectively, so a selected integer determines a unique index. -/
theorem reduction (hs : Scaled.{u,r} n X) {ι : Type w} [Countable ι]
    (A : ι → Set X) (hA : ∀ i, sigma (n+1) (A i)) :
    ∃ D : ι → Set X, (∀ i, sigma (n+1) (D i) ∧ D i ⊆ A i) ∧
      Pairwise (fun i j => Disjoint (D i) (D j)) ∧ (⋃ i, D i) = ⋃ i, A i := by
  borelize X
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat ι
  let P : Set (X × ℕ) := ⋃ i, (Prod.fst ⁻¹' A i) ∩ (Prod.snd ⁻¹' {f i})
  have hp : sigma (n+1) P := by
    apply sigma_iUnion
    intro i
    exact intersect (Γ := sigma (n+1)) (fun h => sigma_iInter _ h)
      (sigma_preimage _ measurable_fst (hA i))
      (borelLevels _ ((measurableSet_singleton (f i)).preimage measurable_snd)).1
  have tag (x : X) (k : ℕ) : (x,k) ∈ P ↔ ∃ i, x ∈ A i ∧ k = f i := by
    simp [P]
  obtain ⟨G,hG,sub,sel⟩ := uniformSigma hs P hp
  let D := fun i => (fun x : X => (x,f i)) ⁻¹' G
  have inc (i : ι) : D i ⊆ A i := by
    intro x hx
    obtain ⟨j,hj,e⟩ := (tag x (f i)).mp (sub hx)
    rwa [hf e]
  refine ⟨D,fun i => ⟨sigma_preimage _ (measurable_id.prodMk measurable_const) hG,inc i⟩,
    ?_,Subset.antisymm (iUnion_mono inc) ?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    obtain ⟨k,_,un⟩ := sel x ⟨f i,sub hi⟩
    exact hij (hf ((un (f i) hi).trans (un (f j) hj).symm))
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨k,hk,_⟩ := sel x ⟨f i,(tag x _).mpr ⟨i,hi,rfl⟩⟩
    obtain ⟨j,_,rfl⟩ := (tag x k).mp (sub hk)
    exact mem_iUnion.mpr ⟨j,hk⟩

/-- Reduction of the complements partitions X. Each part's complement
is therefore a countable union of the other parts. -/
theorem deltaSeparation : Expected.deltaSeparation.{u,w,r} := by
  intro X _ _ n hs ι _ A hA he
  obtain ⟨D,hD,hd,hu⟩ := reduction hs (fun i => (A i)ᶜ) hA
  have cover : (⋃ i, D i) = univ := by
    rw [hu, ← compl_iInter, he, compl_empty]
  refine ⟨fun i => (D i)ᶜ,fun i => ⟨⟨?_,?_⟩,?_⟩,?_⟩
  · have eq : (D i)ᶜ = ⋃ j : {j : ι // j ≠ i}, D j.val := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj⟩ := mem_iUnion.mp (show x ∈ ⋃ j, D j by rw [cover]; exact mem_univ x)
        have ne : j ≠ i := by
          rintro rfl
          exact hx hj
        exact mem_iUnion.mpr ⟨⟨j,ne⟩,hj⟩
      · intro hx hi
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        exact disjoint_left.mp (hd j.property) hj hi
    change sigma (n+1) (D i)ᶜ
    rw [eq]
    exact sigma_iUnion _ (fun j => (hD j.val).1)
  · change sigma (n+1) (D i)ᶜᶜ
    rw [compl_compl]
    exact (hD i).1
  · exact fun x hx h => (hD i).2 h hx
  · rw [← compl_iUnion,cover,compl_univ]

theorem separation (hs : Scaled.{u,r} n X) {ι : Type w} [Countable ι]
    (A : ι → Set X) (hA : ∀ i, pi (n+1) (A i)) (he : (⋂ i, A i) = ∅) :
    ∃ D : ι → Set X, (∀ i, pi (n+1) (D i) ∧ A i ⊆ D i) ∧ (⋂ i, D i) = ∅ := by
  obtain ⟨D,hD,h⟩ := deltaSeparation n hs A hA he
  exact ⟨D,fun i => ⟨(hD i).1.2,(hD i).2⟩,h⟩

theorem projectedScale (hs : Scaled.{u,r} n X) (A : Set X) (ha : sigma (n+1) A) :
    ∃ φ : ℕ → A → Ordinal.{u}, IsGammaScale (sigma (n+1)) A φ := by
  obtain ⟨B,hB,e⟩ := (sigma_succ n _).mp ha
  have ed : A = dom B := by
    rw [e]
    ext x
    simp [dom,sectionAt,Set.Nonempty]
  obtain ⟨φ,hφ⟩ := hs B hB
  obtain ⟨_,_,s,_,h⟩ := MinimizeScale.minimize n B φ hφ
  rw [ed]
  exact ⟨_,h⟩

theorem projection : Expected.projection.{u,v,w,r} := by
  intro X _ _ n hs
  refine ⟨?_,fun P => ⟨uniformPi hs P,uniformSigma hs P⟩,reduction hs,separation hs⟩
  intro A ha
  obtain ⟨φ,hφ⟩ := projectedScale hs A ha
  borelize X
  have hm : Measurable (fun p : X × X => ((0 : ℕ),p)) := measurable_const.prodMk measurable_id
  exact ⟨⟨φ,hφ⟩,φ 0,sigma_preimage _ hm hφ.2.1,sigma_preimage _ hm hφ.2.2⟩

/-- The coanalytic comparison already has the outside-domain convention. -/
theorem scaledOne (X : Type u) [TopologicalSpace X] [PolishSpace X] :
    Scaled.{u,1} 1 X := by
  intro B hB
  obtain ⟨φ,lt,le,lim⟩ := C05_08.scale B hB
  have cmp (R : Ordinal.{1} → Ordinal.{1} → Prop) (h : C05_08.Comparison B φ R) :
      pi 1 (comparison B (fun i x => φ i x.val) R) := by
    have e : comparison B (fun i x => φ i x.val) R =
        {p : ℕ × (X × Baire) × X × Baire | p.2.1 ∈ B ∧
          (p.2.2 ∉ B ∨ R (φ p.1 p.2.1) (φ p.1 p.2.2))} := by
      ext p
      by_cases h₂ : p.2.2 ∈ B <;> simp [comparison,h₂]
    rw [e]
    exact h.2
  refine ⟨fun i x => φ i x.val,?_,cmp _ le,cmp _ lt⟩
  intro z x a hz he
  obtain ⟨y,hy,ht,hb⟩ := lim (fun j => (z j).val) a (fun j => (z j).property) he
  have e := tendsto_nhds_unique ht hz
  subst y
  exact ⟨hy,hb⟩

theorem secondLevel : Expected.secondLevel.{u,v,w} := by
  intro X _ _
  exact projection 1 (scaledOne X)

theorem secondLevelSeparation : Expected.secondLevelSeparation.{u,w} := by
  intro X _ _
  exact deltaSeparation 1 (scaledOne X)

end PC2D1.FND06.D01_03
