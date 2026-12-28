import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SmallUnions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Trees
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Inaccessible

universe w
namespace JointFoundations.FND02.Core.Inf
variable {α : Type}

def short (k a : α) : Form α :=
  exist ((cardinalOf (some a) none ⊓
     mem none (some k)))

def tuple (v d a : α) : Form α :=
  (functionGraph a v ⊓
    univ (univ ((eval (some (some a)) (some none) none).imp (mem none (some (some d))))))

def assignments (v d b : α) : Form α :=
  univ ((mem none (some b)).iff (tuple (some v) (some d) none))

def rectangle (b d w : α) : Form α :=
  univ ((mem none (some w)).iff (productEntry (some b) (some d) none))

def wf (a r : α) : Form α :=
  univ (((subset none (some a) ⊓
      exist (mem none (some none)))).imp (exist ((mem none (some none) ⊓
       univ ((mem none (some (some none))).imp ((eval (some (some (some r))) none (some none)).not))))))

def kids (a r x s : α) : Form α :=
  univ ((mem none (some s)).iff ((mem none (some a) ⊓
      eval (some r) none (some x))))

def joinFamily (i f u : α) : Form α :=
  (functionGraph f i ⊓
    univ ((mem none (some u)).iff (exist (exist ((eval (some (some (some f))) (some none) none ⊓
         mem (some (some none)) none))))))

def tier (k a r i u : α) : Form α :=
  exist ((joinFamily (some i) none (some u) ⊓
     univ (univ ((eval (some (some none)) (some none) none).imp ((kids (some (some (some a))) (some (some (some r))) (some none) none ⊓
         short (some (some (some k))) none))))))

/-- An occurrence tree displayed by depth. Only individual sibling sets are required small. -/
def layered (k a r t o h : α) : Form α :=
  (functionGraph h o ⊓
    univ ((empty none).imp (exist ((eval (some (some h)) (some none) none ⊓
        univ ((mem none (some none)).iff (eq none (some (some (some t))))))))) ⊓
    univ (univ (univ (univ (((mem (some (some (some none))) (some (some (some (some o)))) ⊓
          successor (some (some (some none))) (some (some none)) ⊓
          eval (some (some (some (some h)))) (some (some (some none))) (some none) ⊓
          eval (some (some (some (some h)))) (some (some none)) none)).imp (tier (some (some (some (some k)))) (some (some (some (some a)))) (some (some (some (some r)))) (some none) none))))) ⊓
    joinFamily o h a)

def arityMap (k f : α) : Form α :=
  exist ((functionGraph (some f) none ⊓
     univ (univ ((eval (some (some (some f))) (some none) none).imp (mem none (some (some (some k))))))))

/-- Separate namespaces for operation and predicate names. -/
def signature (k f p : α) : Form α :=
  (arityMap k f ⊓
    arityMap k p)

def part (f i : α) : Form α :=
  exist ((functionGraph (some i) none ⊓
     univ ((mem none (some none)).imp (domainEntry (some (some f)) none))))

/-- Sparse structures. Omitted operations are constant c and omitted predicates empty. -/
def structureOn (f p d c i j : α) : Form α :=
  (mem c d ⊓
    part f i ⊓
    part p j ⊓
    univ (univ (univ (((eval (some (some (some f))) (some (some none)) (some none) ⊓
         eval (some (some (some i))) (some (some none)) none)).imp (exist ((assignments (some (some none)) (some (some (some (some d)))) none ⊓
          tuple none (some (some (some (some d)))) (some none))))))) ⊓
    univ (univ (univ (((eval (some (some (some p))) (some (some none)) (some none) ⊓
         eval (some (some (some j))) (some (some none)) none)).imp (univ ((mem none (some none)).imp (tuple (some (some none)) (some (some (some (some d)))) none)))))))

def operation (i c s u y : α) : Form α :=
  (exist ((eval (some i) (some s) none ⊓
      eval none (some u) (some y))) ⊔
    ((domainEntry i s).not ⊓
     eq y c))

def predicate (j s u : α) : Form α :=
  exist ((eval (some j) (some s) none ⊓
     mem (some u) none))

def extendsMap (f q : α) : Form α :=
  univ (univ ((eval (some (some f)) (some none) none).imp (eval (some (some q)) (some none) none)))

def tag (o x n : α) : Form α :=
  eval o x n

def op0 (o x : α) : Form α :=
  exist ((numeral 0 none ⊓
     tag (some o) (some x) none))

def op1 (o x : α) : Form α :=
  exist ((numeral 1 none ⊓
     tag (some o) (some x) none))

def op2 (o x : α) : Form α :=
  exist ((numeral 2 none ⊓
     tag (some o) (some x) none))

def op3 (o x : α) : Form α :=
  exist ((numeral 3 none ⊓
     tag (some o) (some x) none))

def op4 (o x : α) : Form α :=
  exist ((numeral 4 none ⊓
     tag (some o) (some x) none))

def op5 (o x : α) : Form α :=
  exist ((numeral 5 none ⊓
     tag (some o) (some x) none))

def op6 (o x : α) : Form α :=
  exist ((numeral 6 none ⊓
     tag (some o) (some x) none))

def op7 (o x : α) : Form α :=
  exist ((numeral 7 none ⊓
     tag (some o) (some x) none))

def op8 (o x : α) : Form α :=
  exist ((numeral 8 none ⊓
     tag (some o) (some x) none))

def args (l x h q : α) : Form α :=
  exist ((eval (some l) (some x) none ⊓
     pair (some h) (some q) none))

def atomicNode (f n l x s b : α) : Form α :=
  exist (exist (exist ((eval (some (some (some n))) (some (some (some x))) (some (some none)) ⊓
       eval (some (some (some f))) (some (some none)) (some none) ⊓
       args (some (some (some l))) (some (some (some x))) (some none) none ⊓
       bijectionOn none (some none) (some (some (some s))) ⊓
       subset (some (some (some s))) (some (some (some b)))))))

def oneChild (s : α) : Form α :=
  exist (unordered none none (some s))

/-- b marks term occurrences. Tags 0 through 8 denote variable, application, relation, equality, negation, conjunction, disjunction, existential and universal blocks. -/
def node (f p v o l n b x s : α) : Form α :=
  ((op0 o x ⊓
     mem x b ⊓
     empty s ⊓
     exist ((eval (some n) (some x) none ⊓
       mem none (some v)))) ⊔
    (op1 o x ⊓
     mem x b ⊓
     atomicNode f n l x s b) ⊔
    ((mem x b).not ⊓
     ((op2 o x ⊓
       atomicNode p n l x s b) ⊔
      (op3 o x ⊓
       subset s b ⊓
       exist (exist ((args (some (some l)) (some (some x)) (some none) none ⊓
          (eq (some none) none).not ⊓
          unordered (some none) none (some (some s)))))) ⊔
      (univ ((mem none (some s)).imp ((mem none (some b)).not)) ⊓
       ((op4 o x ⊓
         oneChild s) ⊔
        op5 o x ⊔
        op6 o x ⊔
        ((op7 o x ⊔
          op8 o x) ⊓
         oneChild s ⊓
         exist ((eval (some n) (some x) none ⊓
           subset none (some v)))))))))

def scopeAt (r o n x u e : α) : Form α :=
  ((op0 o x).imp (univ ((eval (some n) (some x) none).imp (mem none (some u)))) ⊓
    univ (univ (((eval (some (some r)) (some none) (some (some x)) ⊓
        eval (some (some e)) (some none) none)).imp (univ ((mem none (some none)).imp ((mem none (some (some (some u))) ⊔
          ((op7 (some (some (some o))) (some (some (some x))) ⊔
            op8 (some (some (some o))) (some (some (some x)))) ⊓
           exist ((eval (some (some (some (some n)))) (some (some (some (some x)))) none ⊓
            mem (some none) none))))))))))

/-- a nodes, r child-to-parent, t root, v local variable alphabet, o tags, l argument data, n names or binding sets, b term nodes, e displayed contexts. Unused fields can be empty. -/
def expression (k f p a r t v o l n b e : α) : Form α :=
  (signature k f p ⊓
    short k v ⊓
    mem t a ⊓
    relationOn a r ⊓
    wf a r ⊓
    univ (univ (univ (((eval (some (some (some r))) (some (some none)) (some none) ⊓
         eval (some (some (some r))) (some (some none)) none)).imp (eq (some none) none)))) ⊓
    exist (exist ((omegaSet (some none) ⊓
       layered (some (some k)) (some (some a)) (some (some r)) (some (some t)) (some none) none))) ⊓
    functionGraph o a ⊓
    functionGraph l a ⊓
    functionGraph n a ⊓
    functionGraph e a ⊓
    subset b a ⊓
    univ ((mem none (some a)).imp (exist (exist ((kids (some (some (some a))) (some (some (some r))) (some (some none)) (some none) ⊓
         node (some (some (some f))) (some (some (some p))) (some (some (some v))) (some (some (some o))) (some (some (some l))) (some (some (some n))) (some (some (some b))) (some (some none)) (some none) ⊓
         eval (some (some (some e))) (some (some none)) none ⊓
         subset none (some (some (some v))) ⊓
         scopeAt (some (some (some r))) (some (some (some o))) (some (some (some n))) (some (some none)) none (some (some (some e)))))))))

def readAt (g x a y : α) : Form α :=
  exist ((eval (some g) (some x) none ⊓
     eval none (some a) (some y)))

def holdsAt (g x a : α) : Form α :=
  exist (readAt (some g) (some x) (some a) none)

def inputs (g a h q d u : α) : Form α :=
  (tuple h d u ⊓
    univ (univ (univ (((eval (some (some (some q))) (some (some none)) (some none) ⊓
         eval (some (some (some u))) (some (some none)) none)).imp (readAt (some (some (some g))) (some none) (some (some (some a))) none)))))

def agreeOff (a b u : α) : Form α :=
  univ (univ ((((mem (some none) (some (some u))).not ⊓
       eval (some (some a)) (some none) none)).imp (eval (some (some b)) (some none) none)))

def variant (n x a b : α) : Form α :=
  exist ((eval (some n) (some x) none ⊓
     agreeOff (some a) (some b) none))

def appCase (l n d i c g x a y : α) : Form α :=
  exist (exist (exist (exist ((args (some (some (some (some l)))) (some (some (some (some x)))) (some (some (some none))) (some (some none)) ⊓
        inputs (some (some (some (some g)))) (some (some (some (some a)))) (some (some (some none))) (some (some none)) (some (some (some (some d)))) (some none) ⊓
        eval (some (some (some (some n)))) (some (some (some (some x)))) none ⊓
        operation (some (some (some (some i)))) (some (some (some (some c)))) none (some none) (some (some (some (some y)))))))))

def relCase (l n d j g x a : α) : Form α :=
  exist (exist (exist (exist ((args (some (some (some (some l)))) (some (some (some (some x)))) (some (some (some none))) (some (some none)) ⊓
        inputs (some (some (some (some g)))) (some (some (some (some a)))) (some (some (some none))) (some (some none)) (some (some (some (some d)))) (some none) ⊓
        eval (some (some (some (some n)))) (some (some (some (some x)))) none ⊓
        predicate (some (some (some (some j)))) none (some none))))))

/-- g is restricted to children. Formula truth gives every domain element as output, falsity none. Term outputs are their values. -/
def clause (o l n d c i j b x g a y : α) : Form α :=
  ((op0 o x ⊓
     exist ((eval (some n) (some x) none ⊓
       eval (some a) none (some y)))) ⊔
    (op1 o x ⊓
     appCase l n d i c g x a y) ⊔
    (op2 o x ⊓
     relCase l n d j g x a) ⊔
    (op3 o x ⊓
     exist (exist (exist ((args (some (some (some l))) (some (some (some x))) (some (some none)) (some none) ⊓
         readAt (some (some (some g))) (some (some none)) (some (some (some a))) none ⊓
         readAt (some (some (some g))) (some none) (some (some (some a))) none))))) ⊔
    (op4 o x ⊓
     (exist (holdsAt (some g) none (some a))).not) ⊔
    (op5 o x ⊓
     univ ((domainEntry (some g) none).imp (holdsAt (some g) none (some a)))) ⊔
    (op6 o x ⊓
     exist (holdsAt (some g) none (some a))) ⊔
    (op7 o x ⊓
     exist ((mem none (some b) ⊓
       variant (some n) (some x) (some a) none ⊓
       exist (holdsAt (some (some g)) none (some none))))) ⊔
    (op8 o x ⊓
     univ (((mem none (some b) ⊓
        variant (some n) (some x) (some a) none)).imp (exist (holdsAt (some (some g)) none (some none))))))

def entry (o l n d c i j b x g z : α) : Form α :=
  exist (exist ((pair (some none) none (some (some z)) ⊓
      clause (some (some o)) (some (some l)) (some (some n)) (some (some d)) (some (some c)) (some (some i)) (some (some j)) (some (some b)) (some (some x)) (some (some g)) (some none) none)))

def step (o l n d c i j b w x g u : α) : Form α :=
  univ ((mem none (some u)).iff ((mem none (some w) ⊓
      entry (some o) (some l) (some n) (some d) (some c) (some i) (some j) (some b) (some x) (some g) none)))

def table (a r o l n d c i j b w f : α) : Form α :=
  (functionGraph f a ⊓
    univ ((mem none (some a)).imp (exist (exist (exist ((kids (some (some (some (some a)))) (some (some (some (some r)))) (some (some (some none))) (some (some none)) ⊓
          restriction (some (some (some (some f)))) (some (some none)) (some none) ⊓
          eval (some (some (some (some f)))) (some (some (some none))) none ⊓
          step (some (some (some (some o)))) (some (some (some (some l)))) (some (some (some (some n)))) (some (some (some (some d)))) (some (some (some (some c)))) (some (some (some (some i)))) (some (some (some (some j)))) (some (some (some (some b)))) (some (some (some (some w)))) (some (some (some none))) (some none) none)))))))

def evaluation (a r o l n v d c i j f : α) : Form α :=
  exist (exist ((assignments (some (some v)) (some (some d)) (some none) ⊓
      rectangle (some none) (some (some d)) none ⊓
      table (some (some a)) (some (some r)) (some (some o)) (some (some l)) (some (some n)) (some (some d)) (some (some c)) (some (some i)) (some (some j)) (some none) none (some (some f)))))

def codeTree (a r t v o l n b e z : α) : Form α :=
  exist ((pair (some a) none (some z) ⊓
     exist ((pair (some (some r)) none (some none) ⊓
       exist ((pair (some (some (some t))) none (some none) ⊓
         exist ((pair (some (some (some (some v)))) none (some none) ⊓
           exist ((pair (some (some (some (some (some o))))) none (some none) ⊓
            exist ((pair (some (some (some (some (some (some l)))))) none (some none) ⊓
            exist ((pair (some (some (some (some (some (some (some n))))))) none (some none) ⊓
            pair (some (some (some (some (some (some (some b))))))) (some (some (some (some (some (some (some e))))))) none))))))))))))))

def sentence (k f p z : α) : Form α :=
  exist (exist (exist (exist (exist (exist (exist (exist (exist (exist ((codeTree (some (some (some (some (some (some (some (some (some none))))))))) (some (some (some (some (some (some (some (some none)))))))) (some (some (some (some (some (some (some none))))))) (some (some (some (some (some (some none)))))) (some (some (some (some (some none))))) (some (some (some (some none)))) (some (some (some none))) (some (some none)) (some none) (some (some (some (some (some (some (some (some (some (some z)))))))))) ⊓
            expression (some (some (some (some (some (some (some (some (some (some k)))))))))) (some (some (some (some (some (some (some (some (some (some f)))))))))) (some (some (some (some (some (some (some (some (some (some p)))))))))) (some (some (some (some (some (some (some (some (some none))))))))) (some (some (some (some (some (some (some (some none)))))))) (some (some (some (some (some (some (some none))))))) (some (some (some (some (some (some none)))))) (some (some (some (some (some none))))) (some (some (some (some none)))) (some (some (some none))) (some (some none)) (some none) ⊓
            (mem (some (some (some (some (some (some (some none))))))) (some (some none))).not ⊓
            eval (some none) (some (some (some (some (some (some (some none))))))) none ⊓
            empty none)))))))))))

def trueIn (z d c i j : α) : Form α :=
  exist (exist (exist (exist (exist (exist (exist (exist (exist (exist ((codeTree (some (some (some (some (some (some (some (some (some none))))))))) (some (some (some (some (some (some (some (some none)))))))) (some (some (some (some (some (some (some none))))))) (some (some (some (some (some (some none)))))) (some (some (some (some (some none))))) (some (some (some (some none)))) (some (some (some none))) (some (some none)) (some none) (some (some (some (some (some (some (some (some (some (some z)))))))))) ⊓
            evaluation (some (some (some (some (some (some (some (some (some none))))))))) (some (some (some (some (some (some (some (some none)))))))) (some (some (some (some (some none))))) (some (some (some (some none)))) (some (some (some none))) (some (some (some (some (some (some none)))))) (some (some (some (some (some (some (some (some (some (some d)))))))))) (some (some (some (some (some (some (some (some (some (some c)))))))))) (some (some (some (some (some (some (some (some (some (some i)))))))))) (some (some (some (some (some (some (some (some (some (some j)))))))))) none ⊓
            exist (holdsAt (some none) (some (some (some (some (some (some (some (some none)))))))) none))))))))))))

def satisfiable (f p h : α) : Form α :=
  exist (exist (exist (exist ((structureOn (some (some (some (some f)))) (some (some (some (some p)))) (some (some (some none))) (some (some none)) (some none) none ⊓
        univ ((mem none (some (some (some (some (some h)))))).imp (trueIn none (some (some (some (some none)))) (some (some (some none))) (some (some none)) (some none))))))))

def theory (k f p h : α) : Form α :=
  (signature k f p ⊓
    univ ((mem none (some h)).imp (sentence (some k) (some f) (some p) none)))

def localModels (k f p h : α) : Form α :=
  univ (((subset none (some h) ⊓
      short (some k) none)).imp (satisfiable (some f) (some p) none))

def weaklyCompact (k : α) : Form α :=
  (stronglyInaccessible k ⊓
    univ (univ (univ (((theory (some (some (some k))) (some (some none)) (some none) none ⊓
         (short (some (some (some k))) none ⊔
          equipotent none (some (some (some k)))) ⊓
         localModels (some (some (some k))) (some (some none)) (some none) none)).imp (satisfiable (some (some none)) (some none) none)))))

def matched (m a b : α) : Form α :=
  univ (univ ((eval (some (some a)) (some none) none).imp (exist ((eval (some (some (some b))) (some (some none)) none ⊓
        eval (some (some (some m))) (some none) none)))))

def aligned (p m a b : α) : Form α :=
  univ (univ (univ (((eval (some (some (some p))) (some (some none)) (some none) ⊓
        eval (some (some (some a))) (some (some none)) none)).imp (exist ((eval (some (some (some (some b)))) (some (some none)) none ⊓
         eval (some (some (some (some m)))) (some none) none))))))

def compatible (b B p m f F x : α) : Form α :=
  univ (univ (univ (univ (((mem (some (some (some none))) (some (some (some (some b)))) ⊓
         mem (some (some none)) (some (some (some (some B)))) ⊓
         aligned (some (some (some (some p)))) (some (some (some (some m)))) (some (some (some none))) (some (some none)) ⊓
         eval (some (some (some (some m)))) (some none) none)).imp ((readAt (some (some (some (some f)))) (some (some (some (some x)))) (some (some (some none))) (some none)).iff (readAt (some (some (some (some F)))) (some (some (some (some x)))) (some (some none)) none))))))

def isoMap (p v V : α) : Form α :=
  (functionGraph p v ⊓
    univ ((mem none (some V)).iff (exist (eval (some (some p)) none (some none)))) ⊓
    univ (univ (univ (((eval (some (some (some p))) (some (some none)) none ⊓
         eval (some (some (some p))) (some none) none)).imp (eq (some (some none)) (some none))))))

def varMatch (p n N x : α) : Form α :=
  exist (exist ((eval (some (some n)) (some (some x)) (some none) ⊓
      eval (some (some N)) (some (some x)) none ⊓
      eval (some (some p)) (some none) none)))

def blockMatch (p n N x : α) : Form α :=
  exist (exist ((eval (some (some n)) (some (some x)) (some none) ⊓
      eval (some (some N)) (some (some x)) none ⊓
      univ (univ ((eval (some (some (some (some p)))) (some none) none).imp ((mem (some none) (some (some (some none)))).iff (mem none (some (some none)))))))))

def funMatch (m d D i I c C s S h : α) : Form α :=
  univ (univ (univ (univ (((tuple (some (some (some (some h)))) (some (some (some (some d)))) (some (some (some none))) ⊓
         tuple (some (some (some (some h)))) (some (some (some (some D)))) (some (some none)) ⊓
         matched (some (some (some (some m)))) (some (some (some none))) (some (some none)) ⊓
         eval (some (some (some (some m)))) (some none) none)).imp ((operation (some (some (some (some i)))) (some (some (some (some c)))) (some (some (some (some s)))) (some (some (some none))) (some none)).iff (operation (some (some (some (some I)))) (some (some (some (some C)))) (some (some (some (some S)))) (some (some none)) none))))))

def relMatch (m d D j J s S h : α) : Form α :=
  univ (univ (((tuple (some (some h)) (some (some d)) (some none) ⊓
       tuple (some (some h)) (some (some D)) none ⊓
       matched (some (some m)) (some none) none)).imp ((predicate (some (some j)) (some (some s)) (some none)).iff (predicate (some (some J)) (some (some S)) none))))

/-- Local version of renameData, requiring interpretation transport only at occurrences. Symbol names may change arbitrarily if their interpretations correspond. -/
def renameAt (o l n N p m d D c C i I j J x : α) : Form α :=
  ((op0 o x).imp (varMatch p n N x) ⊓
    ((op7 o x ⊔
      op8 o x)).imp (blockMatch p n N x) ⊓
    univ (univ (univ (univ (((args (some (some (some (some l)))) (some (some (some (some x)))) (some (some (some none))) (some (some none)) ⊓
          eval (some (some (some (some n)))) (some (some (some (some x)))) (some none) ⊓
          eval (some (some (some (some N)))) (some (some (some (some x)))) none)).imp (((op1 (some (some (some (some o)))) (some (some (some (some x))))).imp (funMatch (some (some (some (some m)))) (some (some (some (some d)))) (some (some (some (some D)))) (some (some (some (some i)))) (some (some (some (some I)))) (some (some (some (some c)))) (some (some (some (some C)))) (some none) none (some (some (some none)))) ⊓
          (op2 (some (some (some (some o)))) (some (some (some (some x))))).imp (relMatch (some (some (some (some m)))) (some (some (some (some d)))) (some (some (some (some D)))) (some (some (some (some j)))) (some (some (some (some J)))) (some none) none (some (some (some none)))))))))))

def renameData (a o l n N v V p m d D c C i I j J : α) : Form α :=
  (isoMap p v V ⊓
    isoMap m d D ⊓
    functionGraph n a ⊓
    functionGraph N a ⊓
    univ ((mem none (some a)).imp (renameAt (some o) (some l) (some n) (some N) (some p) (some m) (some d) (some D) (some c) (some C) (some i) (some I) (some j) (some J) none)))

end JointFoundations.FND02.Core.Inf

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02
open Inf

def inf_short_type := ∀ {α : Type}, α → α → Form α
def inf_tuple_type := ∀ {α : Type}, α → α → α → Form α
def inf_assignments_type := ∀ {α : Type}, α → α → α → Form α
def inf_rectangle_type := ∀ {α : Type}, α → α → α → Form α
def inf_wf_type := ∀ {α : Type}, α → α → Form α
def inf_kids_type := ∀ {α : Type}, α → α → α → α → Form α
def inf_joinFamily_type := ∀ {α : Type}, α → α → α → Form α
def inf_tier_type := ∀ {α : Type}, α → α → α → α → α → Form α
def inf_layered_type := ∀ {α : Type}, α → α → α → α → α → α → Form α
def inf_arityMap_type := ∀ {α : Type}, α → α → Form α
def inf_signature_type := ∀ {α : Type}, α → α → α → Form α
def inf_part_type := ∀ {α : Type}, α → α → Form α
def inf_structureOn_type := ∀ {α : Type}, α → α → α → α → α → α → Form α
def inf_operation_type := ∀ {α : Type}, α → α → α → α → α → Form α
def inf_predicate_type := ∀ {α : Type}, α → α → α → Form α
def inf_extendsMap_type := ∀ {α : Type}, α → α → Form α
def inf_tag_type := ∀ {α : Type}, α → α → α → Form α
def inf_op0_type := ∀ {α : Type}, α → α → Form α
def inf_op1_type := ∀ {α : Type}, α → α → Form α
def inf_op2_type := ∀ {α : Type}, α → α → Form α
def inf_op3_type := ∀ {α : Type}, α → α → Form α
def inf_op4_type := ∀ {α : Type}, α → α → Form α
def inf_op5_type := ∀ {α : Type}, α → α → Form α
def inf_op6_type := ∀ {α : Type}, α → α → Form α
def inf_op7_type := ∀ {α : Type}, α → α → Form α
def inf_op8_type := ∀ {α : Type}, α → α → Form α
def inf_args_type := ∀ {α : Type}, α → α → α → α → Form α
def inf_atomicNode_type := ∀ {α : Type}, α → α → α → α → α → α → Form α
def inf_oneChild_type := ∀ {α : Type}, α → Form α
def inf_node_type := ∀ {α : Type}, α → α → α → α → α → α → α → α → α → Form α
def inf_scopeAt_type := ∀ {α : Type}, α → α → α → α → α → α → Form α
def inf_expression_type := ∀ {α : Type}, α → α → α → α → α → α → α → α → α → α → α → α → Form α
def inf_readAt_type := ∀ {α : Type}, α → α → α → α → Form α
def inf_holdsAt_type := ∀ {α : Type}, α → α → α → Form α
def inf_inputs_type := ∀ {α : Type}, α → α → α → α → α → α → Form α
def inf_agreeOff_type := ∀ {α : Type}, α → α → α → Form α
def inf_variant_type := ∀ {α : Type}, α → α → α → α → Form α
def inf_appCase_type := ∀ {α : Type}, α → α → α → α → α → α → α → α → α → Form α
def inf_relCase_type := ∀ {α : Type}, α → α → α → α → α → α → α → Form α
def inf_clause_type := ∀ {α : Type}, α → α → α → α → α → α → α → α → α → α → α → α → Form α
def inf_entry_type := ∀ {α : Type}, α → α → α → α → α → α → α → α → α → α → α → Form α
def inf_step_type := ∀ {α : Type}, α → α → α → α → α → α → α → α → α → α → α → α → Form α
def inf_table_type := ∀ {α : Type}, α → α → α → α → α → α → α → α → α → α → α → α → Form α
def inf_evaluation_type := ∀ {α : Type}, α → α → α → α → α → α → α → α → α → α → α → Form α
def inf_codeTree_type := ∀ {α : Type}, α → α → α → α → α → α → α → α → α → α → Form α
def inf_sentence_type := ∀ {α : Type}, α → α → α → α → Form α
def inf_trueIn_type := ∀ {α : Type}, α → α → α → α → α → Form α
def inf_satisfiable_type := ∀ {α : Type}, α → α → α → Form α
def inf_theory_type := ∀ {α : Type}, α → α → α → α → Form α
def inf_localModels_type := ∀ {α : Type}, α → α → α → α → Form α
def inf_weaklyCompact_type := ∀ {α : Type}, α → Form α
def inf_matched_type := ∀ {α : Type}, α → α → α → Form α
def inf_aligned_type := ∀ {α : Type}, α → α → α → α → Form α
def inf_compatible_type := ∀ {α : Type}, α → α → α → α → α → α → α → Form α
def inf_isoMap_type := ∀ {α : Type}, α → α → α → Form α
def inf_varMatch_type := ∀ {α : Type}, α → α → α → α → Form α
def inf_blockMatch_type := ∀ {α : Type}, α → α → α → α → Form α
def inf_funMatch_type := ∀ {α : Type}, α → α → α → α → α → α → α → α → α → α → Form α
def inf_relMatch_type := ∀ {α : Type}, α → α → α → α → α → α → α → α → Form α
def inf_renameAt_type := ∀ {α : Type}, α → α → α → α → α → α → α → α → α → α → α → α → α → α → α → Form α
def inf_renameData_type := ∀ {α : Type}, α → α → α → α → α → α → α → α → α → α → α → α → α → α → α → α → α → Form α

def infinitaryRecursion_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ {α : Type} (s : α → M) (a r o l n v d c i j : α),
  satisfies E (wf a r) s →
  ∃! f, satisfies E (evaluation (some a) (some r) (some o) (some l) (some n)
    (some v) (some d) (some c) (some i) (some j) none) (fun u => u.elim f s)

def infinitarySize_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ {α : Type} (s : α → M)
  (k f p a r t v o l n b e : α), satisfies E (uncountableRegular k) s →
  satisfies E (expression k f p a r t v o l n b e) s → satisfies E (short k a) s

def infinitaryExpansion_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ {α : Type} (s : α → M) (k f p q u d c i j : α),
  satisfies E (signature k q u) s →
  satisfies E (extendsMap f q) s → satisfies E (extendsMap p u) s →
  satisfies E (structureOn f p d c i j) s →
  satisfies E (structureOn q u d c i j) s ∧
  (∀ x, (¬ ∃ h, graphValue E (s f) x h) → ∀ a y,
    satisfies E (operation (some (some (some i))) (some (some (some c)))
      (some (some none)) (some none) none) (fun z => z.elim y (fun w => w.elim a
        (fun t => t.elim x s))) ↔ y = s c) ∧
  (∀ x, (¬ ∃ h, graphValue E (s p) x h) → ∀ a,
    ¬ satisfies E (predicate (some (some j)) (some none) none)
      (fun z => z.elim a (fun w => w.elim x s)))

end Specs.JointFoundations.FND02

namespace Specs.JointFoundations.FND02
open Inf

/-- With occurrence indices, tags, arities and ordered child lists held fixed,
rename the variables, symbol labels and carrier. Compare all term and formula
outputs under corresponding assignments, at every node. -/
def infinitaryRenaming_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ {α : Type} (s : α → M)
  (a r o l n N v V p m d D c C i I j J f F b B : α),
  satisfies E (wf a r) s →
  satisfies E (renameData a o l n N v V p m d D c C i I j J) s →
  satisfies E (assignments v d b) s → satisfies E (assignments V D B) s →
  satisfies E (evaluation a r o l n v d c i j f) s →
  satisfies E (evaluation a r o l N V D C I J F) s →
  ∀ x, E x (s a) →
    satisfies E (compatible (some b) (some B) (some p) (some m) (some f) (some F) none)
      (fun z => z.elim x s)

end Specs.JointFoundations.FND02
