import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result4_4

noncomputable section
open scoped OnePoint
namespace IndexGeometry.TOP05.PTTransitionsSpec
open BordismSpec StructuredZeroSpec Result44Spec

def inc_exists : Prop :=
  ∀ {G : StructureGroup} {r q d l : ℕ} {K : Labels}
    (a : Admissible G r q) (hl : G = .U → Even l) (f : Map G r q d K.K), ∃ g : Map G r (q+l) d K.K, Include f g

def inc_hom : Prop :=
  ∀ {G : StructureGroup} {r q d l : ℕ} {K : Labels}
    (a : Admissible G r q) (hl : G = .U → Even l)
    {f f' : Map G r q d K.K} {g g' : Map G r (q+l) d K.K},
    Include f g → Include f' g' → f.f.HomotopicRel f'.f {∞} → g.f.HomotopicRel g'.f {∞}

def inc_entry : Prop :=
  ∀ {G : StructureGroup} {r q d l : ℕ} {K : Labels}
    {n : ℕ} {X : TopCat.{0}} (i : C(K.K,X)) (h : d = n+r) (a : Admissible G r q) (b : Admissible G r (q+l)) 
    (hl : G = .U → Even l) {f : Map G r q d K.K} {g : Map G r (q+l) d K.K}, Include f g →
    entry (n := n) (X := X) ⟨K,i,r,q,d,h,a,f⟩ = entry ⟨K,i,r,q+l,d,h,b,g⟩

def label_exists : Prop :=
  ∀ {G : StructureGroup} {r q d : ℕ} {K L : Labels}
    (a : Admissible G r q) (u : C(K.K,L.K)) (f : Map G r q d K.K), ∃ g : Map G r q d L.K, LabelsMap u f g

def label_hom : Prop :=
  ∀ {G : StructureGroup} {r q d : ℕ} {K L : Labels}
    (a : Admissible G r q) (u : C(K.K,L.K))
    {f f' : Map G r q d K.K} {g g' : Map G r q d L.K},
    LabelsMap u f g → LabelsMap u f' g' → f.f.HomotopicRel f'.f {∞} → g.f.HomotopicRel g'.f {∞}

def label_entry : Prop :=
  ∀ {G : StructureGroup} {r q d : ℕ} {K L : Labels}
    {n : ℕ} {X : TopCat.{0}} (i : C(L.K,X)) (h : d = n+r) (a : Admissible G r q) 
    (u : C(K.K,L.K)) {f : Map G r q d K.K} {g : Map G r q d L.K}, LabelsMap u f g →
    entry (n := n) (X := X) ⟨K,i.comp u,r,q,d,h,a,f⟩ = entry ⟨L,i,r,q,d,h,a,g⟩

def susp_exists : Prop :=
  ∀ {G : StructureGroup} {r q d l : ℕ} {K : Labels}
    (a : Admissible G r q) (hl : G = .U → Even l) (f : Map G r q d K.K), ∃ g : Map G (r+l) (q+l) (d+l) K.K, Susp f g

def susp_hom : Prop :=
  ∀ {G : StructureGroup} {r q d l : ℕ} {K : Labels}
    (a : Admissible G r q) (hl : G = .U → Even l)
    {f f' : Map G r q d K.K} {g g' : Map G (r+l) (q+l) (d+l) K.K},
    Susp f g → Susp f' g' → f.f.HomotopicRel f'.f {∞} → g.f.HomotopicRel g'.f {∞}

def susp_entry : Prop :=
  ∀ {G : StructureGroup} {r q d l : ℕ} {K : Labels}
    {n : ℕ} {X : TopCat.{0}} (i : C(K.K,X)) (h : d = n+r) (a : Admissible G r q) (b : Admissible G (r+l) (q+l)) 
    (hl : G = .U → Even l) {f : Map G r q d K.K} {g : Map G (r+l) (q+l) (d+l) K.K}, Susp f g →
    entry (n := n) (X := X) ⟨K,i,r,q,d,h,a,f⟩ = entry ⟨K,i,r+l,q+l,d+l,by omega,b,g⟩

end IndexGeometry.TOP05.PTTransitionsSpec
