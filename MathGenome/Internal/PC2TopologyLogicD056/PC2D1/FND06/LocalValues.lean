import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Turbulent
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_03
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.LocalValues

namespace PC2D1.FND06
open Filter Set TopologicalSpace Turbulent
open scoped Topology

universe u v w z
variable {G : Type u} {X : Type v} {Y : Type w} {ι : Type z}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [TopologicalSpace X] [PolishSpace X] [Nonempty X]
    [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace Y] [PolishSpace Y] [Countable ι]

-- Relative closedness of all fibers on one residual set.
private theorem goodFibers (f : X → Y) (hf : @Measurable X Y (borel X) (borel Y) f) :
    ∃ D ∈ residual X, ∀ x ∈ D, ∀ y, x ∈ closure {a ∈ D | f a = y} → f x = y := by
  borelize X
  borelize Y
  have approx (B : countableBasis Y) :
      ∃ O : Set X, IsOpen O ∧ ∀ᶠ x in residual X, (f x ∈ B.val ↔ x ∈ O) := by
    obtain ⟨O, ho, he⟩ := (hf (isOpen_of_mem_countableBasis B.property).measurableSet).residualEq_isOpen
    exact ⟨O, ho, he.mono fun _ h => iff_of_eq h⟩
  choose O ho he using approx
  letI := (countable_countableBasis Y).to_subtype
  refine ⟨{x | ∀ B, f x ∈ B.val ↔ x ∈ O B}, eventually_countable_forall.mpr he, ?_⟩
  intro x hx y hc
  by_contra hn
  obtain ⟨B,hB,hxB,hs⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open
    (show f x ∈ ({y} : Set Y)ᶜ from hn) isOpen_compl_singleton
  let b : countableBasis Y := ⟨B,hB⟩
  obtain ⟨a,ha,hd,eq⟩ := mem_closure_iff.mp hc (O b) (ho b) ((hx b).mp hxB)
  exact hs ((hd b).mpr ha) eq

-- Keep all finite words over a countable dense alphabet inside D.
private theorem stableMoves (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] [MulAction G X] [ContinuousSMul G X]
    {D : Set X} (hD : D ∈ residual X) :
    ∃ E ∈ residual X, E ⊆ D ∧ ∀ x ∈ E, Dense {g : G | g • x ∈ E} := by
  obtain ⟨S,hS,dS⟩ := exists_countable_dense G
  letI := hS.to_subtype
  let word (l : List S) := (l.map Subtype.val).prod
  let E := {x : X | ∀ l : List S, word l • x ∈ D}
  have hE : E ∈ residual X := by
    refine eventually_countable_forall.mpr fun l => ?_
    let e : X ≃ₜ X := Homeomorph.smul (word l)
    exact tendsto_residual_of_isOpenMap e.continuous e.isOpenMap hD
  refine ⟨E,hE,fun x hx => by simpa [word] using hx [],fun x hx => dS.mono ?_⟩
  intro g hg l
  have he : word (l ++ [⟨g,hg⟩]) = word l * g := by
    unfold word
    rw [List.map_append, List.prod_append]
    simp
  have hh := hx (l ++ [⟨g,hg⟩])
  rw [he, mul_smul] at hh
  exact hh

private theorem orbitClosure {D U : Set X} {V : Set G} {f : X → Y}
    (oU : IsOpen U) (oV : IsOpen V)
    (hd : ∀ x ∈ D, Dense {g : G | g • x ∈ D})
    (step : ∀ a ∈ D, a ∈ U → ∀ g ∈ V, g • a ∈ D → g • a ∈ U → f a = f (g • a))
    {x : X} (hx : x ∈ D) :
    localOrbit x U V ⊆ closure {a ∈ D | a ∈ U ∧ f a = f x} := by
  rintro y ⟨hu,h⟩
  induction h with
  | refl => exact subset_closure ⟨hx,hu,rfl⟩
  | @tail a b _ last ih =>
    obtain ⟨hb,g,hg,rfl⟩ := last
    refine mem_closure_iff.mpr fun O ho hO => ?_
    obtain ⟨c,hc,dc,uc,eq⟩ := mem_closure_iff.mp ih _
      ((ho.inter oU).preimage (continuous_const_smul g)) ⟨hO,hb⟩
    have cont : Continuous (fun k : G => k • c) := continuous_id.smul continuous_const
    obtain ⟨k,⟨hk,h1,h2⟩,dk⟩ := (hd c dc).inter_open_nonempty _
      (oV.inter ((ho.inter oU).preimage cont)) ⟨g,hg,hc⟩
    exact ⟨k • c,h1,dk,h2,(step c dc uc k hk dk h2).symm.trans eq⟩

private theorem rectangle (t : ι → X → Y)
    (ht : ∀ i, @Measurable X Y (borel X) (borel Y) (t i)) (i : ι)
    (hp : ∀ᶠ p : X × G in residual (X × G), ∃ j, t i p.1 = t j (p.2 • p.1))
    {P : Set X} (op : IsOpen P) (np : P.Nonempty) :
    ∃ (U : Set X) (W : Set G) (j : ι), IsOpen U ∧ U.Nonempty ∧ U ⊆ P ∧
      IsOpen W ∧ W.Nonempty ∧ ∀ᶠ x in residual X, x ∈ U →
        ∀ᶠ g in residual G, g ∈ W → t i x = t j (g • x) := by
  borelize X
  borelize G
  borelize Y
  let A (j : ι) := {p : X × G | p.1 ∈ P ∧ t i p.1 = t j (p.2 • p.1)}
  have ex : ∃ j, ¬ IsMeagre (A j) := by
    by_contra! hn
    have hr : (⋃ j, A j)ᶜ ∈ residual (X × G) := isMeagre_iUnion hn
    obtain ⟨⟨x,g⟩,⟨hx,_⟩,ha,j,hj⟩ := (dense_of_mem_residual (inter_mem hr hp)).inter_open_nonempty
      _ (op.prod isOpen_univ) (np.prod (univ_nonempty (α := G)))
    exact ha (mem_iUnion.mpr ⟨j,hx,hj⟩)
  obtain ⟨j,hj⟩ := ex
  have cont : Continuous (fun p : X × G => p.2 • p.1) := continuous_snd.smul continuous_fst
  have hm : MeasurableSet (A j) := (op.preimage continuous_fst).measurableSet.inter
    (measurableSet_eq_fun ((ht i).comp measurable_fst) ((ht j).comp cont.measurable))
  obtain ⟨R,oR,_,bad,meet⟩ := localize_nonmeagre hm.baireMeasurableSet hj
  obtain ⟨⟨x,g⟩,⟨hr,hx,_⟩,_⟩ := meet univ univ_mem
  obtain ⟨U,W,ou,ow,hu,hw,sub⟩ := isOpen_prod_iff.mp oR x g hr
  refine ⟨U ∩ P,W,j,ou.inter op,⟨x,hu,hx⟩,inter_subset_right,ow,⟨g,hw⟩,?_⟩
  refine (meagre_sections bad).mono fun a ha hu' => ?_
  filter_upwards [show (Spaces.sectionAt (R \ A j) a)ᶜ ∈ residual G from ha] with b hb
  intro hw'
  by_contra h
  exact hb ⟨sub ⟨hu'.1,hw'⟩,fun h' => h h'.2⟩

private theorem compareMoves {W : Set G} (ow : IsOpen W) {b h : G}
    (hb : b ∈ W) (hh : b * h⁻¹ ∈ W) {f : X → Y} {x : X} {y z : Y}
    (h1 : ∀ᶠ g : G in residual G, g ∈ W → y = f (g • x))
    (h2 : ∀ᶠ g : G in residual G, g ∈ W → z = f (g • h • x)) : y = z := by
  let e := Homeomorph.mulRight h⁻¹
  have he : Tendsto e (residual G) (residual G) :=
    tendsto_residual_of_isOpenMap e.continuous e.isOpenMap
  obtain ⟨g,⟨hg,hg'⟩,hy,hz⟩ := (dense_of_mem_residual (inter_mem h1 (he h2))).inter_open_nonempty
    _ (ow.inter (ow.preimage e.continuous)) ⟨b,hb,hh⟩
  have eq : z = f ((g * h⁻¹) • h • x) := hz hg'
  rw [mul_smul, inv_smul_smul] at eq
  exact (hy hg).trans eq.symm

private theorem constantPatch (H : IsTurbulent G X) (t : ι → X → Y)
    (ht : ∀ i, @Measurable X Y (borel X) (borel Y) (t i)) (i : ι)
    (hp : ∀ᶠ p : X × G in residual (X × G), ∃ j, t i p.1 = t j (p.2 • p.1))
    {D : Set X} (hd : D ∈ residual X)
    (hf : ∀ x ∈ D, ∀ y, x ∈ closure {a ∈ D | t i a = y} → t i x = y)
    (P : Set X) (op : IsOpen P) (np : P.Nonempty) :
    ∃ (O : Set X) (y : Y), IsOpen O ∧ (P ∩ O).Nonempty ∧ ∀ a ∈ D, a ∈ O → t i a = y := by
  obtain ⟨U,W,j,ou,nu,sub,ow,⟨b,hb⟩,gen⟩ := rectangle t ht i hp op np
  let V := {g : G | b * g⁻¹ ∈ W ∧ b * g ∈ W}
  have ov : IsOpen V := (ow.preimage (continuous_const.mul continuous_inv)).inter
    (ow.preimage (continuous_const.mul continuous_id))
  have v1 : (1 : G) ∈ V := by simp [V,hb]
  have vs : ∀ g ∈ V, g⁻¹ ∈ V := fun g hg => ⟨by rw [inv_inv]; exact hg.2,hg.1⟩
  obtain ⟨E,he,es,de⟩ := stableMoves G (inter_mem hd gen)
  obtain ⟨x,ux,ex⟩ := (dense_of_mem_residual he).inter_open_nonempty U ou nu
  have inc : localOrbit x U V ⊆ closure {a ∈ D | t i a = t i x} := by
    refine (orbitClosure (f := t i) ou ov de ?_ ex).trans (closure_mono ?_)
    · intro a ea ua g hg eg ug
      exact compareMoves (f := t j) (x := a) (h := g) ow hb hg.1 ((es ea).2 ua) ((es eg).2 ug)
    · exact fun a ha => ⟨(es ha.1).1, ha.2.2⟩
  let O := interior (closure (localOrbit x U V))
  obtain ⟨a,ha⟩ := H.2 x U ou ux V ov v1 vs
  obtain ⟨c,hc,lc⟩ := mem_closure_iff.mp (interior_subset ha) O isOpen_interior ha
  refine ⟨O,t i x,isOpen_interior,⟨c,sub (localOrbit_subset lc),hc⟩,?_⟩
  exact fun a da oa => hf a da _ (closure_minimal inc isClosed_closure (interior_subset oa))

theorem localValues (H : IsTurbulent G X) (t : ι → X → Y)
    (ht : ∀ i, @Measurable X Y (borel X) (borel Y) (t i))
    (hp : ∀ i, ∀ᶠ p : X × G in residual (X × G), ∃ j, t i p.1 = t j (p.2 • p.1)) :
    ∃ D ∈ residual X, ∀ i, (t i '' D).Countable := by
  classical
  have each (i : ι) : ∃ S ∈ residual X, (t i '' S).Countable := by
    obtain ⟨D,hd,hf⟩ := goodFibers (t i) (ht i)
    have patch (B : countableBasis X) := constantPatch H t ht i (hp i) hd hf B
      (isOpen_of_mem_countableBasis B.property) (nonempty_of_mem_countableBasis B.property)
    choose O y ho meet eq using patch
    letI := (countable_countableBasis X).to_subtype
    have dense : Dense (⋃ B, O B) := by
      refine (isBasis_countableBasis X).dense_iff.mpr fun B hB _ => ?_
      obtain ⟨a,ha,oa⟩ := meet ⟨B,hB⟩
      exact ⟨a,ha,mem_iUnion.mpr ⟨⟨B,hB⟩,oa⟩⟩
    refine ⟨D ∩ ⋃ B, O B, inter_mem hd (residual_of_dense_open (isOpen_iUnion ho) dense),
      (countable_range y).mono ?_⟩
    rintro _ ⟨a,⟨da,oa⟩,rfl⟩
    obtain ⟨B,hB⟩ := mem_iUnion.mp oa
    exact ⟨B,(eq B a da hB).symm⟩
  choose S hs hc using each
  exact ⟨⋂ i, S i, countable_iInter_mem.mpr hs, fun i =>
    (hc i).mono (image_mono (iInter_subset S i))⟩

end PC2D1.FND06
